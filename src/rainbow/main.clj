(ns rainbow.main
  "Command-line front door of the open core.

      lein verify rainbow.math.finite.rational-argmax [more namespaces ...]
      lein verify --checkpoint artifacts/<dir>/checkpoint.edn.gz <namespace> ...
      lein verify --bundle [--reductions N] proof-bundle.edn ...
      lein share-bundle in.edn out.edn      (--binary: the compact file format; --plain: back to trees)
      lein show optimization/some-theorem [module namespace ...]
      lein reproduce rainbow.milestones.ahof-bisection [more ...]
      lein reproduce --all

  verify:
  For each namespace: replay the base checkpoint (every declaration in it is
  re-checked by the kernel on load), install the module through its own
  extend-environment, then re-check every theorem the module names against the
  kernel and print the axioms each one depends on. The exit code is non-zero if
  the checkpoint does not replay, a module fails to install, or any theorem is
  not :checked -- so the command is usable as a gate.

  A proof bundle is checked in either encoding: the plain one (schema 1 or 2, every
  term written as a tree) or the shared one (schema 3, every distinct subterm
  written once; see rainbow.bundle.shared). Both decode to the same declarations.

  show: print a theorem's statement for humans (see rainbow.render). It is a view;
  the kernel term is what is checked.

  reproduce: rebuild a milestone's checkpoint from source (its own `run`, from its
  recorded input checkpoint), write nothing, and compare the rebuilt checkpoint's
  content id with the recorded one's. A milestone whose input file is missing (the
  Mathlib catalog) is listed as NEEDS and not rebuilt; the run exits 0 when every
  rebuilt checkpoint matches and at least one was rebuilt, and 1 when nothing was.

  Exit codes, the same for every command: 0 when everything checked; 1 when a check
  failed or an input was refused (a FAIL line says what to check); 2 on a usage error
  (a missing argument, an option without its value, an unknown command), which prints
  the usage line and checks nothing."
  (:require [clojure.edn :as edn]
            [clojure.string :as string]
            [clojure.walk :as walk]
            [rainbow.bundle.binary :as binary]
            [rainbow.bundle.shared :as shared]
            [rainbow.render :as render]
            [rainbow.canonical :as canonical]
            [rainbow.checkpoint :as checkpoint]
            [rainbow.edn-text :as edn-text]
            [rainbow.environment :as environment]
            [rainbow.kernel :as kernel]
            [rainbow.persistence :as persistence]))

(defn- fmt
  "format in Locale/ROOT: the same digits and separators (1,234,567 bytes and 10.8 s) whatever the
  JVM's default locale is, as the documentation shows them."
  [pattern & args]
  (String/format java.util.Locale/ROOT pattern (to-array args)))

(defn- usage!
  "Prints a usage error (what is wrong, when known, then the usage line) and returns :usage, which
  run turns into exit code 2."
  [problem usage-line]
  (when problem (println problem))
  (println usage-line)
  :usage)

(def default-checkpoint
  "A late checkpoint of the open corpus; every module in the public tree installs on it."
  "artifacts/ahof/d63-eligibility-traces/checkpoint.edn.gz")

(defn- recheck [env id]
  (let [declaration (environment/declaration env id)]
    (:status (kernel/check env
                           (:rainbow/value declaration)
                           (:rainbow/type declaration)
                           (set (:rainbow/universes declaration))))))

(defn- quantifies-over-data?
  "True when a statement quantifies over data: one of its leading Pi binders ranges
  over a type outside Prop (numbers, vectors, a type variable), not merely over a
  hypothesis. A negation or implication between closed propositions is a Pi too,
  but it says something about specific values only, so it does not count."
  [env type universes]
  (loop [t type]
    (if (= :pi (first t))
      (let [binder (second t)
            closed? (not-any? #(and (vector? %) (= :bound (first %))) (tree-seq vector? seq binder))
            sort (when closed? (let [r (kernel/infer env binder universes)]
                                 (when (= :checked (:status r)) (:type r))))]
        (if (and sort (= :sort (first sort)) (not= [:sort [:zero]] sort))
          true
          (recur (nth t 2))))
      false)))

(defn- proof-is-reflexivity?
  "True when a proof term is, under its binders, an application of equality/reflexive:
  the statement holds by unfolding definitions, and says nothing beyond them."
  [env value]
  (let [refl (environment/resolve-id env 'equality/reflexive)
        body (loop [t value] (if (= :lam (first t)) (recur (nth t 2)) t))
        head (loop [t body] (if (= :app (first t)) (recur (second t)) t))]
    (and refl (= :const (first head)) (= refl (second head)))))

(defn- axiom-names
  "{axiom id -> its alias} in env, for printing an axiom closure by name (B-20261103-6); an axiom
  without an alias maps to nil."
  [env ids]
  (into {} (for [id ids] [id (some-> (environment/declaration env id) :rainbow/aliases sort first)])))

(defn- axioms-text
  "\"  axioms: a/x (id), b/y (id)\": each axiom by alias, then its content id, sorted by alias."
  [axioms names]
  (str "  axioms: "
       (string/join ", " (for [id (sort-by (juxt #(str (get names %)) str) axioms)]
                           (if-let [alias (get names id)] (str alias " (" id ")") (str id))))))

;; ---------------------------------------------------------------- why a module did not install

(defn- term-by-alias
  "A kernel term printed with each constant's alias in place of its content id, cut at 240 characters.
  The alias is the one names gives ({id alias}: the refusal's own aliases, from the environment the
  declaration was checked in, which holds what the module installed before it, B-20261110-4), else
  the one env gives; the id stays when neither holds the declaration."
  [env names t]
  (let [s (pr-str (walk/postwalk
                   (fn [x]
                     (if (and (vector? x) (= :const (first x)) (string? (second x)))
                       (let [alias (or (get names (second x))
                                       (some-> (environment/declaration env (second x)) :rainbow/aliases sort first))]
                         (cond (nil? alias) x (seq (nth x 2 nil)) [:const alias (nth x 2)] :else alias))
                       x))
                   t))]
    (if (> (count s) 240) (str (subs s 0 240) "...") s)))

(defn- refusal-chain
  "The [message error-data] pairs of a refusal result ({:status :rejected :error .. :message ..}),
  outermost first, following each :cause (the kernel nests the check that failed under the
  declaration it refused)."
  [result]
  (loop [r result acc []]
    (cond
      (and (map? r) (map? (:error r))) (recur (:cause (:error r)) (conj acc [(:message r) (:error r)]))
      (and (map? r) (:error/category r)) (recur (:cause r) (conj acc [nil r]))
      :else acc)))

(defn- refusal-text [env names result]
  (string/join ": " (for [[message error] (refusal-chain result)]
                      (str (or message "refused") " (" (pr-str (:error/category error)) ")"
                           (string/join (for [k [:name :alias :expected :actual]
                                              :let [v (get error k)] :when (some? v)]
                                          (str ", " (name k) " " (term-by-alias env names v))))))))

(defn- spec-sites
  "Where a surface expression stands in the loaded theorem specs (public vars whose name mentions
  spec): \"the statement of x\" or \"the proof of x\" for each."
  [expression]
  (distinct
   (for [n (all-ns)
         [sym v] (ns-publics n)
         :when (and (string/includes? (name sym) "spec") (bound? v))
         :let [x @v]
         spec (cond (map? x) [x] (and (sequential? x) (every? map? x)) x :else [])
         :when (symbol? (:name spec))
         part [:type :value]
         :when (= expression (get spec part))]
     (str (if (= :type part) "the statement of " "the proof of ") (:name spec)))))

(defn- install-failure
  "Why installing a module threw, for a FAIL line (B-20261105-2): the declaration the kernel refused,
  with the kernel's reason and its expected and actual types (by alias), or the theorem whose
  statement or proof did not elaborate, with the elaborator's reason; otherwise the exception's
  message. env is the environment the module was installed into; a declaration the module added
  itself is named by the :aliases milestone-support puts in the ex-data (B-20261110-4)."
  [env ^Throwable t]
  (let [data (ex-data t)
        result (:result data)
        names (when (map? (:aliases data)) (:aliases data))]
    (cond
      (empty? (refusal-chain result)) (or (.getMessage t) (.getName (class t)))
      ;; milestone-support add-spec throws {:name :producer :result <the kernel's refusal>}
      (symbol? (:name data)) (str (:name data) " is refused by the kernel: " (refusal-text env names result))
      ;; milestone-support elaborate! throws {:expression :result <the elaborator's refusal>}
      (contains? data :expression) (let [sites (spec-sites (:expression data))]
                                     (str (if (seq sites) (string/join ", " sites) "a module expression")
                                          " does not elaborate: " (refusal-text env names result)))
      :else (str (.getMessage t) ": " (refusal-text env names result)))))

(defn- file-path?
  "True when a namespace argument is a source file path (B-20261105-7)."
  [^String arg]
  (boolean (or (re-find #"\.clj[cs]?$" arg)
               (and (re-find #"[/\\]" arg) (.exists (java.io.File. arg))))))

(defn- path->namespace
  "The namespace a source file declares (its ns form), or, when there is no such file, the one its
  path spells: src/rainbow/math/finite/rational_argmax.clj -> rainbow.math.finite.rational-argmax."
  [^String path]
  (let [f (java.io.File. path)]
    (or (when (.isFile f) (second (re-find #"\(ns\s+([\w.\-]+)" (slurp f))))
        (-> path
            (string/replace "\\" "/")
            (string/replace #"^(\./)?((src|test)/)?" "")
            (string/replace #"\.clj[cs]?$" "")
            (string/replace "/" ".")
            (string/replace "_" "-")))))

(defn- path-problem
  "The error for a namespace argument that is a file path, or nil."
  [ns-sym]
  (when (file-path? (str ns-sym))
    (str "a file path, not a namespace -- Name its namespace instead: " (path->namespace (str ns-sym)))))

(defn- underscore-problem
  "The error for a namespace spelt with underscores that names no namespace (the file is
  rational_argmax.clj, the namespace rational-argmax), or nil."
  [ns-sym]
  (when (and (string/includes? (str ns-sym) "_") (nil? (find-ns ns-sym)))
    (str "no namespace is named " ns-sym "; namespace names use hyphens where file names use underscores"
         " -- Name " (string/replace (str ns-sym) "_" "-") " instead.")))

(defn verify-namespace
  "Installs ns-sym on base and re-checks its theorems. Returns
  {:namespace .. :theorems [{:name :id :status :axioms :axiom-names}] } or {:namespace .. :error ..}.

  base is a declaration environment (a replayed checkpoint's :environment); ns-sym names a proof
  module, which is required and its extend-environment applied to base. Each theorem named by the
  module's theorem-ids (or definition-ids) is re-checked by the kernel: :status is the kernel's
  status (:checked when it holds), or :alias-mismatch when the module's id is not what the alias
  resolves to; :axioms is its axiom closure and :axiom-names maps each of those ids to its alias;
  :scope is :for-all, :unfolding (it holds by reflexivity) or :instance (about specific values). A
  module that defines no theorem-ids or definition-ids (it installs others' theorems) returns
  {:namespace .. :theorems [] :bundle? true}. Nothing is thrown: a file path or an underscored
  namespace in place of a namespace, a namespace that does not load, one that is not a proof module,
  one whose theorem-ids names no theorem, or one whose extend-environment fails (naming the refused
  theorem and the kernel's or the elaborator's reason) or returns something else gives the :error
  string, which says what to check.

  Example:
    (main/verify-namespace (environment/empty-environment) 'clojure.string)
    ;; => {:namespace clojure.string :error \"no extend-environment (not a proof module) -- Name a proof module, such as rainbow.math.finite.rational-argmax.\"}"
  [base ns-sym]
  (try
    (when-let [problem (path-problem ns-sym)]
      (throw (ex-info problem {::argument-problem problem})))
    (require ns-sym)
    (let [extend (ns-resolve ns-sym 'extend-environment)
          ids-fn (or (ns-resolve ns-sym 'theorem-ids) (ns-resolve ns-sym 'definition-ids))]
      (cond
        (nil? extend) {:namespace ns-sym :error (str "no extend-environment (not a proof module) -- Name a proof module, "
                                                     "such as rainbow.math.finite.rational-argmax.")}
        :else
        (let [env (extend base)]
          (when-not (and (map? env)
                         (= environment/schema-version (:rainbow.environment/schema-version env))
                         (map? (:rainbow.environment/declarations env))
                         (map? (:rainbow.environment/aliases env))
                         (vector? (:rainbow.environment/order env)))
            (throw (ex-info "extend-environment did not return a declaration environment" {:namespace ns-sym})))
          (cond
            ;; Installs others' theorems (a tactic or a bundle): installing is the check.
            (nil? ids-fn) {:namespace ns-sym :theorems [] :bundle? true}
            ;; B-20261105-7: this printed `FAIL  ns (0 theorems: ...)` with no reason
            (empty? (ids-fn env))
            (let [fn-name (if (ns-resolve ns-sym 'theorem-ids) "theorem-ids" "definition-ids")]
              {:namespace ns-sym
               :error (str "installed, but its " fn-name " names no theorems, so there is nothing to re-check"
                           " -- List the module's theorems in " fn-name ", or name another module.")})
            :else
            {:namespace ns-sym
             :theorems (vec (for [[name id] (ids-fn env)]
                              {:name name :id id
                               :status (if (and id (= id (environment/resolve-id env name)))
                                         (recheck env id)
                                         :alias-mismatch)
                               :axioms (kernel/axioms env id)
                               :axiom-names (axiom-names env (kernel/axioms env id))
                               ;; :for-all when the statement quantifies over data, :instance when it is a
                               ;; statement about specific values (a worked instance)
                               ;; :for-all quantifies over data; :unfolding does too but holds by reflexivity
                               ;; (a definition unfolded); :instance is about specific values
                               :scope (let [d (environment/declaration env id)]
                                        (cond
                                          (not (quantifies-over-data? env (:rainbow/type d) (set (:rainbow/universes d)))) :instance
                                          (proof-is-reflexivity? env (:rainbow/value d)) :unfolding
                                          :else :for-all))}))}))))
    (catch Throwable t
      (if-let [problem (or (::argument-problem (ex-data t)) (underscore-problem ns-sym))]
        {:namespace ns-sym :error problem}
        {:namespace ns-sym
         :error (str (install-failure base t)
                     (if (and (instance? java.io.FileNotFoundException t) (re-find #"Could not locate" (str (.getMessage t))))
                       (str " -- Check the namespace name (such as rainbow.math.finite.rational-argmax), and run from"
                            " the Rainbow directory so that its source file is on the classpath.")
                       " -- The module did not install; fix the error above or name another module."))}))))

(defn- ok? [result]
  (and (not (:error result))
       (or (:bundle? result) (seq (:theorems result)))
       (every? #(= :checked (:status %)) (:theorems result))))

(defn- print-result [{:keys [namespace error theorems] :as result}]
  (if error
    (println "FAIL " namespace "--" error)
    (do (println (if (ok? result) "OK   " "FAIL ") namespace
                 (if (:bundle? result)
                   "(installed; declares no theorems of its own)"
                   (let [c (frequencies (map :scope theorems))]
                     (str "(" (count theorems) " theorems: " (get c :for-all 0) " for all inputs, "
                          (get c :unfolding 0) " definitional unfoldings, "
                          (get c :instance 0) " worked instances)"))))
        (doseq [{:keys [name id status axioms axiom-names scope]} theorems]
          (println (fmt "       %-9s %-9s %s%s" (clojure.core/name status) (clojure.core/name scope) name
                           (cond (nil? id) "  -- names no declaration: the module's theorem ids give it no id"
                                 (seq axioms) (axioms-text axioms axiom-names)
                                 :else "  axiom-free")))))))

(declare verify-namespace-main verify-bundles-main)

(defn- verify-main [args]
  (if (= "--bundle" (first args))
    (verify-bundles-main (rest args))
    (verify-namespace-main args)))

(defn- checkpoint-map? [value]
  (and (map? value) (not (contains? value :rainbow.bundle/schema-version))
       (or (contains? value :rainbow.checkpoint/id) (contains? value :rainbow.checkpoint/schema-version))))

(defn- gzip-data? [^bytes data]
  (and (>= (alength data) 2) (= 0x1f (bit-and 0xff (aget data 0))) (= 0x8b (bit-and 0xff (aget data 1)))))

(defn- utf-8-text? [^bytes data]
  (try (.decode (doto (.newDecoder java.nio.charset.StandardCharsets/UTF_8)
                  (.onMalformedInput java.nio.charset.CodingErrorAction/REPORT)
                  (.onUnmappableCharacter java.nio.charset.CodingErrorAction/REPORT))
                (java.nio.ByteBuffer/wrap data))
       true
       (catch java.nio.charset.CharacterCodingException _ false)))

(defn- gzip-first-value
  "The first EDN value in the gzip-compressed file at path, or ::unreadable."
  [path]
  (try (with-open [in (java.io.PushbackReader.
                       (java.io.InputStreamReader. (java.util.zip.GZIPInputStream. (java.io.FileInputStream. (str path))) "UTF-8"))]
         (edn/read {:eof nil} in))
       (catch Exception _ ::unreadable)))

(defn- checkpoint-file-reason
  "What the file at path is, as [why next-step], when it is plainly not a checkpoint this version reads
  (B-20261103-5: verify --checkpoint on a proof bundle gave only :day54/unsupported-schema); nil when it
  cannot be read or looks like a checkpoint."
  [path]
  (try
    (let [data (java.nio.file.Files/readAllBytes (.toPath (java.io.File. (str path))))
          name-one (str "Name a checkpoint file (.edn.gz), such as " default-checkpoint ".")
          bundle-next (str "To check a proof bundle, run lein verify --bundle " path ".")]
      (cond
        (zero? (alength data)) ["the file is empty" name-one]
        (binary/binary? data) ["the file is a binary proof bundle, not a checkpoint" bundle-next]
        :else
        (let [text (when (and (not (gzip-data? data)) (utf-8-text? data)) (String. ^bytes data "UTF-8"))
              ;; B-20261110-1: a leading byte order mark is not EDN content; skip it to say what the file is
              v (cond (gzip-data? data) (gzip-first-value path)
                      text (edn/read-string (edn-text/without-byte-order-mark text))
                      :else ::unreadable)]
          (cond
            (= ::unreadable v) nil
            (and text (not= text (edn-text/without-byte-order-mark text)) (checkpoint-map? v))
            ["the file starts with a UTF-8 byte order mark (U+FEFF), which the checkpoint reader takes for EDN content"
             "Save the file without the mark (UTF-8 without BOM), or name the compressed checkpoint (.edn.gz)."]
            (nil? v) ["the file holds no EDN value" name-one]
            (and (map? v) (contains? v :rainbow.bundle/schema-version))
            [(str "the file is a proof bundle (schema " (pr-str (:rainbow.bundle/schema-version v)) "), not a checkpoint")
             bundle-next]
            (and (map? v) (contains? v :rainbow.checkpoint/schema-version)
                 (not= 1 (:rainbow.checkpoint/schema-version v)))
            [(str "the file is a checkpoint of schema " (pr-str (:rainbow.checkpoint/schema-version v))
                  ", and this version reads schema 1")
             "Use the Rainbow release that wrote it, or a newer one."]
            (not (map? v)) [(str "the file holds " (if (vector? v) "a vector" (str "a " (.getSimpleName (class v))))
                                 ", not a checkpoint map")
                            name-one]
            (not (checkpoint-map? v)) ["the map has no :rainbow.checkpoint/schema-version key" name-one]))))
    (catch Exception _ nil)))

(declare checkpoint-failure-message*)

(defn- checkpoint-failure-message [path loaded]
  (if-let [[why next-step] (when (#{:day54/unsupported-schema :day54/checkpoint-read-failed} (:error/category loaded))
                             (checkpoint-file-reason path))]
    (str "checkpoint " path " is not a checkpoint this version reads: " why " (" (pr-str (:error/category loaded)) ")"
         " -- " next-step)
    (checkpoint-failure-message* path loaded)))

(defn- checkpoint-failure-message* [path loaded]
  (str "checkpoint " path " could not be loaded/replayed: "
       (pr-str (or (:error/category loaded) (:status loaded)))
       (when-let [message (:message loaded)] (str " -- " message))
       "." (if (= :day54/checkpoint-read-failed (:error/category loaded))
              " Check that the checkpoint path exists and the file is readable and complete."
              " Use a checkpoint compatible with this version; the category names the replay check that failed.")))

(def ^:private verify-usage "usage: lein verify [--checkpoint path] <namespace> ...")

(defn- option? [arg] (string/starts-with? arg "-"))

(defn- verify-namespace-args
  "{:checkpoint path :namespaces [..]} of lein verify's arguments, or {:problem ..} for a usage error:
  --checkpoint without a path or given twice, --bundle after the first argument, or any other
  option (B-20261031-1: a misspelt --checkpoint was read as a namespace name)."
  [args]
  (loop [[a & more] args cp nil nss []]
    (cond
      (nil? a) {:checkpoint (or cp default-checkpoint) :namespaces nss}
      (= "--checkpoint" a) (cond (or (nil? (first more)) (option? (first more))) {:problem "verify: --checkpoint needs a path"}
                                 cp {:problem "verify: --checkpoint given twice"}
                                 :else (recur (rest more) (first more) nss))
      (= "--bundle" a) {:problem "verify: --bundle must be the first argument"}
      (option? a) {:problem (str "verify: unknown option " a " (the options are --checkpoint <path>, and --bundle as the first argument)")}
      :else (recur more cp (conj nss a)))))

(defn- verify-namespace-main [args]
  (let [{cp :checkpoint nss :namespaces problem :problem} (verify-namespace-args args)]
    (cond
      problem (usage! problem verify-usage)
      (empty? nss) (usage! nil verify-usage)
      :else
      (let [loaded (checkpoint/load-checkpoint cp)]
        (if-not (= :replayed (:status loaded))
          (do (println "FAIL" (checkpoint-failure-message cp loaded)) false)
          (do
            (println "checkpoint" cp "replayed: environment" (:environment/id loaded) "names" (:names/id loaded))
            (let [results (mapv #(verify-namespace (:environment loaded) (symbol %)) nss)]
              (run! print-result results)
              (every? ok? results))))))))

;; ---------------------------------------------------------------- proof bundles

(defn- bundle-entries [env ids]
  (second
   (reduce (fn [[blocks entries] id]
             (let [declaration (environment/declaration env id)]
               (if-let [block-id (:rainbow/block-id declaration)]
                 (if (contains? blocks block-id)
                   [blocks entries]
                   [(conj blocks block-id)
                    (conj entries {:entry/kind :inductive-block
                                   :entry/value (assoc (:block/spec (environment/block env block-id))
                                                       :rainbow/id block-id)})])
                 [blocks (conj entries {:entry/kind :declaration :entry/value declaration})])))
           [#{} []] ids)))

(defn proof-bundle
  "A self-contained, re-checkable record of declarations proved on top of a public
  base: the base (a checkpoint plus the proof modules installed on it, in order),
  every new declaration or added declaration alias (in installation order),
  and the claims -- aliases with their ids and axiom closures. The declarations
  carry their proof terms, so the bundle can be checked by the kernel alone,
  without whatever program generated them. Ordinary declarations use schema 1.
  A bundle adding inductive blocks uses schema 2's ordered :entries, so each
  block is checked atomically before declarations that use its members.

  Takes one map: :checkpoint (the base checkpoint's path, recorded), :modules (the proof module
  namespaces installed on it, recorded as strings), :base-env (the environment they give), :env
  (base-env with the new declarations), :claims (the aliases claimed), :meta (anything, not
  checked) and optionally :reductions (the kernel reduction budget to record; default the current
  one). Returns {:rainbow.bundle/schema-version 1 or 2, :base {:checkpoint :modules :environment-id
  :names-id}, :claims {alias {:id :axioms}}, :check {:reductions n}, :meta ..} plus :declarations
  (schema 1) or :entries (schema 2); a claim that names no declaration in env throws, naming it.
  Write it to a file with write-bundle!. In the example, base
  is the replayed default checkpoint's environment and env is base with the proof module
  rainbow.math.rational.nnrat.identities (alias identities) installed.

  Example:
    (main/proof-bundle {:checkpoint main/default-checkpoint :modules [] :base-env base :env env
                        :claims (keys (identities/theorem-ids env)) :meta {:made-by \"me\"}})
    ;; => {:rainbow.bundle/schema-version 1 :base {...} :claims {nnrat/add-zero-left {...} ...} :meta {:made-by \"me\"} :declarations [...] ...}"
  [{:keys [checkpoint modules base-env env claims meta reductions]}]
  ;; B-20261102-10: a claim that resolves to nothing was recorded as {:id nil :axioms nil}
  (when-let [unresolved (seq (remove #(environment/resolve-id env %) claims))]
    (throw (ex-info (str "proof-bundle: claim " (string/join ", " (map pr-str unresolved))
                         " names no declaration in :env -- Check the spelling of the alias, and that :env is"
                         " the environment with your proofs installed.")
                    {:claims (vec unresolved)})))
  (let [exported-ids (filter (fn [id]
                               (let [before (environment/declaration base-env id)
                                     after (environment/declaration env id)]
                                 (or (nil? before)
                                     (not= (:rainbow/aliases before) (:rainbow/aliases after)))))
                             (distinct (:rainbow.environment/order env)))
        entries (bundle-entries env exported-ids)
        blocks? (some #(= :inductive-block (:entry/kind %)) entries)]
    (assoc
     {:rainbow.bundle/schema-version (if blocks? 2 1)
     :base {:checkpoint checkpoint
            :modules (mapv str modules)
            :environment-id (environment/environment-id base-env)
            :names-id (persistence/names-id base-env)}
     :claims (into (sorted-map)
                   (for [alias claims
                         :let [id (environment/resolve-id env alias)]]
                     [alias {:id id :axioms (kernel/axioms env id)}]))
     ;; the kernel reduction budget the declarations were checked under. A budget is a resource limit, not
     ;; trust: a larger one only lets the check run longer, it cannot make a false proof pass.
     :check {:reductions (or reductions kernel/*reduction-budget*)}
      :meta meta}
     (if blocks? :entries :declarations)
     (if blocks? entries (mapv :entry/value entries)))))

(defn write-bundle!
  "Writes bundle (a proof bundle map, plain or shared) to the file at path (anything spit takes:
  a path string or a java.io.File), replacing its contents, as one EDN form and a newline. The
  caller's print settings do not matter: no namespace-map syntax, nothing cut by *print-length*
  or *print-level*, no metadata, so reading the file back with edn/read-string gives the same
  value. Returns nil; an unwritable path throws the I/O exception.

  Example:
    (main/write-bundle! \"identities.edn\" bundle)
    ;; => nil"
  [path bundle]
  ;; Persist complete EDN regardless of the caller's diagnostic print settings.
  ;; Namespace-map lifting turns e.g. exported/true keys into Boolean true on read.
  (binding [*print-namespace-maps* false
            *print-length* nil *print-level* nil
            *print-meta* false *print-dup* false *print-readably* true]
    (spit path (str (pr-str bundle) "\n"))))

(declare check-bundle*)

(defn check-bundle
  "Replays a proof bundle through the kernel: the base checkpoint must replay, the
  named modules install on it to the recorded environment id (and, when the bundle records one,
  to the recorded names id: the aliases the claims are read by), every declaration
  is re-checked by kernel/add-declaration (inductive blocks by add-inductive-block),
  and every claim resolves to its
  recorded id with its recorded axiom closure.

  bundle is a bundle map in either EDN encoding (a shared, schema-3 bundle is decoded first; a
  binary file is read into one by read-bundle). reductions, when given, raises the kernel
  reduction budget: the check runs under the largest of the current budget, reductions and the
  bundle's recorded :check :reductions. Returns {:ok? true :claims {alias {:id :resolved :status
  :axioms :axiom-names :problems []}} :names :pinned} when everything holds (:axiom-names maps each
  axiom id to its alias; :names is :not-pinned for a bundle that records no names id); a claim with
  a non-empty :problems vector makes :ok? false. Any other failure (not a bundle map, unknown
  schema, no claims, a claim recorded with no id, a checkpoint that does not replay, a base module
  that is not a proof module, a base that does not reproduce its ids, a rejected entry) is
  {:ok? false :error \"..\"} (with :error/category too when the checkpoint does not replay); it
  never throws.

  Example:
    (main/check-bundle (main/read-bundle \"identities.edn\"))
    ;; => {:ok? true :claims {nnrat/add-zero-left {:status :checked :axioms #{} ...} ...} :names :pinned}"
  ([bundle] (check-bundle bundle nil))
  ([bundle reductions]
   (try
     (binding [kernel/*reduction-budget* (max kernel/*reduction-budget*
                                              (or reductions 0)
                                              (or (get-in bundle [:check :reductions]) 0))]
       (check-bundle* bundle))
     (catch Throwable t
       {:ok? false :error (.getMessage t)}))))

(defn- kernel-reason
  "The most informative kernel category in a (nested) rejection: a budget
  exhaustion anywhere inside wins, because it means \"not decided\", not \"false\";
  otherwise the innermost category."
  [result]
  (let [categories (->> (tree-seq coll? seq result)
                        (filter map?)
                        (keep :error/category)
                        vec)]
    (or (some #{:kernel/resource-limit} categories)
        (peek categories))))

(def supported-bundle-schemas #{1 2 shared/schema-version})

(defn- not-a-bundle-reason
  "Why bundle, read from a file of in-bytes bytes (nil: not read from a file), is not a proof bundle
  verify --bundle checks and share-bundle converts; nil when it is one."
  [bundle in-bytes]
  (let [version (when (map? bundle) (:rainbow.bundle/schema-version bundle))]
    (cond
      (and in-bytes (zero? in-bytes)) "the file is empty"
      (nil? bundle) "the file holds no EDN value"
      ;; B-20261103-4: explore recognises a checkpoint; verify --bundle said its schema-version was nil
      (checkpoint-map? bundle) "the file holds a checkpoint (a map with :rainbow.checkpoint/id), not a bundle map"
      (not (map? bundle))
      (str "the file holds "
           (cond (vector? bundle) "a vector" (seq? bundle) "a list" (set? bundle) "a set"
                 (string? bundle) "a string" (number? bundle) "a number" (keyword? bundle) "a keyword"
                 (symbol? bundle) "a symbol" (boolean? bundle) "a boolean"
                 :else (str "a " (.getSimpleName (class bundle))))
           ", not a bundle map")
      (not (contains? bundle :rainbow.bundle/schema-version))
      "the map has no :rainbow.bundle/schema-version key"
      (not (contains? supported-bundle-schemas version))
      (str ":rainbow.bundle/schema-version is " (pr-str version)
           ", and this version reads 1 and 2 (plain) and " shared/schema-version " (shared)"))))

(def ^:private not-a-bundle-next
  (str " -- Name a proof bundle: plain EDN (schema 1 or 2), shared EDN (schema 3) or the binary file"
       " share-bundle --binary writes; doc/bundles.md shows how to make one."))

(defn- not-a-bundle-message
  "\"not a proof bundle: <why> -- <what to name instead>\", with how to check a checkpoint when the
  input is one (path: the file, when known)."
  [why path checkpoint?]
  (str "not a proof bundle: " why not-a-bundle-next
       (when checkpoint?
         (str " To check a checkpoint, run lein verify --checkpoint " (or path "<checkpoint>") " <namespace> ..."))))

(defn- bundle-payload-error [bundle]
  (case (:rainbow.bundle/schema-version bundle)
    1 (cond
        (contains? bundle :entries) "schema 1 uses :declarations, not :entries"
        (not (vector? (:declarations bundle))) "schema 1 requires a :declarations vector")
    2 (cond
        (contains? bundle :declarations) "schema 2 uses :entries, not :declarations"
        (not (vector? (:entries bundle))) "schema 2 requires an :entries vector")
    nil))

(defn- replay-bundle-entry [env {:entry/keys [kind value]}]
  (case kind
    :declaration (kernel/add-declaration env value)
    :inductive-block (kernel/add-inductive-block env value)
    {:status :rejected :error {:error/category :bundle/unknown-entry-kind :kind kind}}))

(defn- check-bundle* [bundle]
  (try
    (let [bundle (if (shared/shared? bundle) (shared/decode bundle) bundle)]
    (cond
      (not-a-bundle-reason bundle nil)
      {:ok? false :error (not-a-bundle-message (not-a-bundle-reason bundle nil) nil (checkpoint-map? bundle))}
      (not (and (map? (:claims bundle)) (seq (:claims bundle))))
      {:ok? false :error "a proof bundle must name at least one claim in a :claims map"}
      ;; B-20261102-10: made before proof-bundle refused a claim that resolves to nothing
      (some (comp nil? :id val) (:claims bundle))
      {:ok? false :error (str "claim " (string/join ", " (map key (filter (comp nil? :id val) (:claims bundle))))
                              " records no declaration id: the alias named nothing when the bundle was made"
                              " -- Check the spelling of the claim and make the bundle again.")}
      (bundle-payload-error bundle)
      {:ok? false :error (bundle-payload-error bundle)}
      :else
    (let [{:keys [checkpoint modules environment-id names-id]} (:base bundle)
          loaded (checkpoint/load-checkpoint checkpoint)]
      (if-not (= :replayed (:status loaded))
        {:ok? false :error (checkpoint-failure-message checkpoint loaded)
         :error/category (:error/category loaded)}
        (let [base (reduce (fn [env m]
                             (let [s (symbol m)]
                               (require s)
                               (if-let [extend (ns-resolve s 'extend-environment)]
                                 (extend env)
                                 ;; B-20261102-15: calling the missing var gave a NullPointerException message
                                 (throw (ex-info (str "base module " m " is not a proof module (it defines no"
                                                      " extend-environment) -- Check the bundle's :base :modules: each"
                                                      " names a module that installs declarations, such as"
                                                      " rainbow.math.finite.rational-argmax.")
                                                 {})))))
                           (:environment loaded) modules)]
          (cond
            (not= environment-id (environment/environment-id base))
            {:ok? false :error "the base modules did not reproduce the recorded environment id"}
            (and names-id (not= names-id (persistence/names-id base)))
            {:ok? false :error "the base's names do not match the recorded names id"}
            :else
            (let [entries (if (= 2 (:rainbow.bundle/schema-version bundle))
                            (:entries bundle)
                            (mapv #(hash-map :entry/kind :declaration :entry/value %) (:declarations bundle)))
                  replayed (reduce (fn [[env added] entry]
                                     (let [r (replay-bundle-entry env entry)]
                                       (if (= :accepted (:status r))
                                         [(:environment r) (into added (keep :rainbow/id) [(:declaration r)])]
                                         (reduced {:rejected (or (get-in entry [:entry/value :rainbow/id]) :unnamed)
                                                   :cause r}))))
                                   [base #{}] entries)
                  result (if (:rejected replayed) replayed (first replayed))
                  ;; add-declaration has just checked these; checking them again cannot change the verdict
                  added (when-not (:rejected replayed) (second replayed))]
              (if (:rejected result)
                {:ok? false :error (str "kernel rejected bundle entry " (:rejected result)
                                        (when-let [why (kernel-reason (:cause result))] (str " (" why ")"))
                                        (when (= :kernel/resource-limit (kernel-reason (:cause result)))
                                          (str "; the reduction budget was " kernel/*reduction-budget*
                                               ", try --reductions with a larger value")))}
                (let [claims
                      (into (sorted-map)
                               (for [[alias {:keys [id]}] (:claims bundle)]
                                 (let [resolved (environment/resolve-id result alias)
                                       status (cond (nil? resolved) :unresolved
                                                    (contains? added resolved) :checked
                                                    :else (recheck result resolved))
                                       actual (some->> resolved (kernel/axioms result))
                                       recorded (get-in bundle [:claims alias :axioms])]
                                   [alias {:id id :resolved resolved :status status :axioms actual
                                           :axiom-names (axiom-names result actual)
                                           :problems (cond-> []
                                                       (nil? resolved) (conj "names no declaration in the replayed environment")
                                                       (and resolved (not= id resolved)) (conj (str "resolves to " resolved ", recorded " id))
                                                       (and resolved (not= :checked status)) (conj "does not re-check")
                                                       (and resolved (not= recorded actual)) (conj (str "recorded axioms " (pr-str recorded)
                                                                                         " but the kernel computes " (pr-str actual))))}])))]
                  {:ok? (every? (comp empty? :problems val) claims) :claims claims
                   :names (if names-id :pinned :not-pinned)})))))))
    ))
    (catch Throwable t
      {:ok? false :error (.getMessage t)})))

(defn- read-one-edn-form
  "The one EDN value in text (nil when it holds none), read by rainbow.edn-text/read-one: a leading UTF-8
  byte order mark is skipped (B-20261110-1), and a second form is refused (B-20261102-21: edn/read-string
  read the first form and ignored the rest), as the binary reader refuses one."
  [^String text]
  (try (edn-text/read-one text)
       (catch clojure.lang.ExceptionInfo e
         (throw (if (= :more-than-one-form (:edn-text/problem (ex-data e)))
                  (ex-info (.getMessage e)
                           (assoc (ex-data e)
                                  :bundle/reason :more-than-one-form
                                  :bundle/check "Keep one bundle per file; lein verify --bundle takes several files.")
                           e)
                  e)))))

(defn read-bundle
  "A bundle file in any encoding: EDN (plain or shared) or the binary file format.

  path is a file path string. A file that starts with the binary magic is unpacked by
  rainbow.bundle.binary/unpack (giving the shared, schema-3 map); anything else is read as one
  UTF-8 EDN form by rainbow.edn-text/read-one (a leading byte order mark is skipped), and anything
  after that form but whitespace and comments is refused. The bundle
  is returned as stored: a shared bundle is not decoded (check-bundle does that). Nothing else is
  validated here; a missing file, malformed EDN, a second EDN form or a malformed binary file
  throws.

  Example:
    (main/read-bundle \"identities-shared.edn\")
    ;; => {:rainbow.bundle/schema-version 3 :rainbow.bundle/payload-schema 1 :constants [...] :terms [...] ...}"
  [path]
  (let [data (java.nio.file.Files/readAllBytes (.toPath (java.io.File. ^String path)))]
    (if (binary/binary? data)
      (binary/unpack data)
      (read-one-edn-form (String. ^bytes data "UTF-8")))))

(defn- gzip-checkpoint?
  "True when the gzip-compressed file at path holds a checkpoint (its first EDN value is a checkpoint map)."
  [path]
  (checkpoint-map? (gzip-first-value path)))

(defn- file-content-reason
  "Why the bytes of a file are not a bundle file before any EDN is read (B-20261103-4): gzip-compressed
  data (a checkpoint, or not) or binary data that is neither text nor the binary bundle format. Returns
  [why checkpoint?], or nil."
  [path ^bytes data]
  (cond (gzip-data? data) (if (gzip-checkpoint? path)
                            ["the file is a gzip-compressed checkpoint" true]
                            ["the file is gzip-compressed and holds no checkpoint (a proof bundle is not compressed)" false])
        (and (not (binary/binary? data)) (not (utf-8-text? data)))
        [(str "the file is binary data, neither EDN text nor the binary bundle format"
              " (it does not begin with the binary format's magic bytes)") false]))

(defn- read-bundle-file
  "read-bundle, with a missing, unreadable or incomplete file, or one that is not a proof bundle (an empty
  file, a checkpoint, random bytes, a value that is not a bundle map), refused by a message that says
  what the file is and what to check. verify --bundle and share-bundle read their input through it, so
  both give the same reason for the same file."
  [path]
  (let [f (java.io.File. ^String path)]
    (cond (not (.exists f)) (throw (ex-info "no such file -- Check the path of the bundle file." {}))
          (.isDirectory f) (throw (ex-info "is a directory, not a bundle file -- Name the bundle file." {})))
    (let [data (try (java.nio.file.Files/readAllBytes (.toPath f))
                    ;; B-20261105-1: the exception's message is only the path, so name the reason
                    (catch java.nio.file.AccessDeniedException _
                      (throw (ex-info (str "permission denied: no read permission for this file"
                                           " -- Check the file's permissions; the user running Rainbow must be able to read it.")
                                      {})))
                    (catch Exception e
                      (throw (ex-info (str "not readable: " (or (.getMessage e) (.getName (class e)))
                                           " -- Check that the file is readable.")
                                      {}))))]
      (when-let [[why checkpoint?] (file-content-reason path data)]
        (throw (ex-info (not-a-bundle-message why path checkpoint?) {})))
      (let [bundle (try (read-bundle path)
                        (catch Exception e
                          (let [{:edn-text/keys [problem eof? line]} (ex-data e)
                                message (or (.getMessage e) (.getName (class e)))]
                            (throw (ex-info (cond
                                              (:bundle/check (ex-data e))
                                              (str "not a proof bundle: " message " -- " (:bundle/check (ex-data e)))
                                              ;; B-20261109-1: the reader stopped on something it cannot read before
                                              ;; the end of the text, so a copy cut short is not the reason
                                              (and (= :unreadable problem) (not eof?))
                                              (str "not readable as a proof bundle: " message
                                                   " -- Check the EDN on line " line ", where the reader stopped;"
                                                   " a proof bundle is EDN, or the binary file share-bundle --binary writes.")
                                              :else
                                              (str "not readable as a proof bundle: " message
                                                   " -- Check that the file is complete (a copy cut short ends in the middle of a form)"
                                                   " and is a proof bundle: EDN, or the binary file share-bundle --binary writes."))
                                            {})))))]
        (when-let [why (not-a-bundle-reason bundle (alength data))]
          (throw (ex-info (not-a-bundle-message why path (checkpoint-map? bundle)) {})))
        bundle))))

(def ^:private verify-bundle-usage "usage: lein verify --bundle [--reductions N] <bundle> ...")

(defn- reductions-option
  "[reductions paths] of verify --bundle's arguments; throws a usage error when --reductions is not
  followed by a positive whole number."
  [args]
  (if (= "--reductions" (first args))
    (let [value (second args) n (some-> value parse-long)]
      (when-not (and n (pos? n))
        (let [problem (str "verify --bundle: --reductions needs a positive whole number" (when value (str ", not " value)))]
          (throw (ex-info problem {:usage verify-bundle-usage :problem problem}))))
      [n (drop 2 args)])
    [nil args]))

(defn- verify-bundles-main [args]
  ;; mapv, not for: every bundle is checked and reported even after one fails
  (try
    (let [[reductions paths] (reductions-option args)]
      (when (empty? paths)
        (throw (ex-info "no bundle named" {:usage verify-bundle-usage :problem nil})))
      (when-let [o (first (filter option? paths))]
        (let [problem (if (= "--reductions" o)
                        "verify --bundle: --reductions must come before the bundle files"
                        (str "verify --bundle: unknown option " o " (the option is --reductions N, before the bundle files)"))]
          (throw (ex-info problem {:usage verify-bundle-usage :problem problem}))))
      (every? true?
              (mapv (fn [path]
                      (let [started (System/nanoTime)
                            {:keys [ok? error claims names]}
                            (try (check-bundle (read-bundle-file path) reductions)
                                 (catch Throwable t {:ok? false :error (.getMessage t)}))]
                        (println (if ok? "OK   " "FAIL ") path (if error (str "-- " error) "")
                                 (fmt "(%.1f s)" (/ (- (System/nanoTime) started) 1e9)))
                        (when (= :not-pinned names)
                          (println "       names not pinned: the bundle records no names id (made before 1.4.4)"))
                        (doseq [[alias {:keys [status resolved axioms axiom-names problems]}] claims]
                          (println (fmt "       %-9s %s%s%s" (name status) alias
                                           (cond (nil? resolved) ""
                                                 (seq axioms) (axioms-text axioms axiom-names)
                                                 :else "  axiom-free")
                                           (if (seq problems) (str "  -- " (string/join "; " problems)) ""))))
                        (flush)
                        (boolean ok?)))
                    paths)))
    (catch Throwable t
      (if-let [usage (:usage (ex-data t))]
        (usage! (:problem (ex-data t)) usage)
        (do (println "FAIL --" (.getMessage t)) false)))))

;; ---------------------------------------------------------------- share-bundle, show

(def ^:private share-bundle-usage "usage: lein share-bundle [--binary|--plain] in out")

(defn- same-file?
  "True when out names the file in names: the same path by any spelling, a symbolic link to it, or
  a hard link to it."
  [in out]
  (let [i (java.io.File. ^String in) o (java.io.File. ^String out)]
    (or (= (.getCanonicalPath i) (.getCanonicalPath o))
        (and (.exists i) (.exists o)
             (java.nio.file.Files/isSameFile (.toPath i) (.toPath o))))))

(defn- io-reason
  "The operating system's reason in an exception from writing a file."
  [^Exception e]
  (let [message (str (.getMessage e))]
    (or (when (instance? java.nio.file.AccessDeniedException e) "Permission denied")
        (when (instance? java.nio.file.FileSystemException e) (.getReason ^java.nio.file.FileSystemException e))
        (second (re-find #"\(([^()]+)\)$" message))
        (str (.getSimpleName (class e)) (when (seq message) (str ": " message))))))

(defn- write-share-output!
  "Calls write!, which writes the file out; a directory in the way, a missing directory or a failed
  write is refused by an ex-info that says what failed and what to do next."
  [^String out write!]
  (let [f (.getAbsoluteFile (java.io.File. out))
        parent (.getParentFile f)
        refuse! #(throw (ex-info (str "cannot write " out ": " %) {}))]
    (cond (.isDirectory f) (refuse! "it is a directory -- Name an output file, not a directory.")
          (not (.exists parent)) (refuse! (str "the directory " parent " does not exist"
                                               " -- Create it, or name an output file in an existing directory."))
          (not (.isDirectory parent)) (refuse! (str parent " is a file, not a directory"
                                                    " -- Name an output file in an existing directory.")))
    (try (write!)
         (catch Exception e
           (refuse! (str (io-reason e) " -- Check that the output directory is writable."))))))

(defn- share-bundle-main
  "lein share-bundle in out writes the shared encoding of a bundle as EDN; --binary
  writes it in the compact binary file format; --plain writes a plain bundle. Every
  form holds the same declarations with the same ids."
  [args]
  (let [[mode [in out]] (case (first args)
                        "--plain" [:plain (rest args)]
                        "--binary" [:binary (rest args)]
                        [:shared args])]
    (cond
      ;; B-20261104-2: both given was reported as a missing input or output file
      (and (some #{"--binary"} args) (some #{"--plain"} args))
      (usage! (str "share-bundle: --binary and --plain exclude each other -- Give at most one:"
                   " --binary writes the compact binary file, --plain a plain bundle, neither the shared EDN encoding.")
              share-bundle-usage)
      (not (and in out (= 2 (count (if (#{"--plain" "--binary"} (first args)) (rest args) args)))
                (not-any? #(string/starts-with? % "--") [in out])))
      (usage! (when (seq args) (str "share-bundle: expected an input and an output file, got: " (string/join " " args)))
              share-bundle-usage)
      ;; B-20261101-1: writing over the input replaced it, and its size was then read from the output
      (same-file? in out)
      (usage! (str "share-bundle: the output " out " is the input file " in
                   " -- Name a different output file; share-bundle never writes over its input.")
              share-bundle-usage)
      :else
      ;; B-20261103-3: each step refuses with what failed and what to do next
      (try
        ;; read-bundle-file refuses an input that is not a proof bundle, with the reason verify --bundle gives
        (let [bundle (read-bundle-file in)
              in-bytes (.length (java.io.File. ^String in))
              output (try (let [as-shared #(if (shared/shared? bundle) bundle (shared/encode bundle))]
                            (case mode
                              :plain (if (shared/shared? bundle) (shared/decode bundle) bundle)
                              :shared (as-shared)
                              :binary (binary/pack (as-shared))))
                          (catch Exception e
                            (throw (ex-info (str "cannot convert the bundle: " (or (.getMessage e) (.getName (class e)))
                                                 " -- Check it with lein verify --bundle " in
                                                 ", which reports what is malformed.")
                                            {}))))]
          (write-share-output! out #(if (= :binary mode)
                                      (java.nio.file.Files/write (.toPath (java.io.File. ^String out)) ^bytes output
                                                                 ^"[Ljava.nio.file.OpenOption;" (make-array java.nio.file.OpenOption 0))
                                      (write-bundle! out output)))
          (println (fmt "%s (%,d bytes) -> %s (%,d bytes)" in in-bytes
                           out (.length (java.io.File. ^String out))))
          true)
        (catch clojure.lang.ExceptionInfo e
          (println "FAIL share-bundle" in "->" out "--" (.getMessage e))
          false)))))

(defn- show-main
  "lein show alias [module namespace ...] prints the statement of a declaration for
  humans: a view of the term the kernel checks, not the term itself."
  [args]
  (let [[alias & modules] args
        show-usage "usage: lein show some/theorem [module namespace ...]"]
    (cond
      (not alias) (usage! nil show-usage)
      (some option? args) (usage! (str "show: unknown option " (first (filter option? args))
                                       " (show takes a declaration name, then the module namespaces that install it)")
                                  show-usage)
      :else
      (try
        (let [loaded (checkpoint/load-checkpoint default-checkpoint)
              ;; B-20261102-11: a checkpoint that did not replay read as an unknown name, and
              ;; modules were installed on its nil environment; report it as verify does
              _ (when-not (= :replayed (:status loaded))
                  (throw (ex-info (checkpoint-failure-message default-checkpoint loaded) {:show/replay-failed true})))
              env (reduce (fn [env m]
                            (let [s (symbol m)]
                              (require s)
                              (if-let [extend (ns-resolve s 'extend-environment)]
                                ;; B-20261105-2: a declaration the kernel refused read as a classpath problem
                                (try (extend env)
                                     (catch Exception t
                                       (throw (ex-info (str m " did not install: " (install-failure env t))
                                                       {:show/check "Fix the declaration named above, or name another module."}))))
                                ;; B-20261031-3: calling the missing var printed a NullPointerException message
                                (throw (ex-info (str m " is not a proof module (it defines no extend-environment)")
                                                {:show/check (str "Name the module that installs the declaration, such as"
                                                                  " rainbow.math.finite.rational-argmax.")})))))
                          (:environment loaded) modules)]
          (if-not (environment/resolve-id env (symbol alias))
            (do (println "FAIL show" alias "-- unknown declaration"
                         (if (seq modules) (str "(not in the default checkpoint or " (string/join ", " modules) ")") "in the default checkpoint")
                         "-- Check the name, and name the module that installs it: lein show some/theorem rainbow.math.finite.rational-argmax")
                false)
            (do (render/print-statement env (symbol alias)) true)))
        (catch Exception e
          (if (:show/replay-failed (ex-data e))
            (println "FAIL show" alias "--" (.getMessage e))
            (println "FAIL show" alias "--" (.getMessage e) "--"
                     (or (:show/check (ex-data e))
                         "Check the module names and that their source files are available on the classpath.")))
          false)))))

;; ---------------------------------------------------------------- reproduce

(defn reproduce-milestone
  "Rebuilds a milestone's checkpoint from source and compares it with the recorded one.

  A reproducible milestone namespace defines `run` (input checkpoint path, and any further paths,
  -> {:checkpoint :report}), `checkpoint-path`, and `default-<arg>` for each argument of `run` (always
  `default-input-checkpoint-path`). An argument file that does not exist -- the Mathlib catalog, made
  by scripts/export-mathlib-catalog.sh -- is reported as needed, not as a failure. `run` writes
  nothing: the recorded evidence is only read. The comparison is by content id -- the hash of the whole checkpoint value (environment,
  mappings, remaining targets) -- so equal ids mean the rebuild produced the same declarations.

  Returns {:namespace :recorded-path :recorded-status :recorded-id :rebuilt-id :rebuilt-claimed-id
  :match?}, where :match? is true only when the recorded checkpoint replays and the rebuilt one's
  content id equals both the id it claims and the recorded id; {:namespace .. :needs path} when an
  argument file is missing; {:namespace .. :error \"..\"} for a file path or an underscored namespace
  (naming the namespace to use), a namespace that does not load or is not a reproducible milestone,
  or a rebuild that throws (nothing is thrown).

  Example:
    (:error (main/reproduce-milestone 'clojure.string))
    ;; => \"not a reproducible milestone (needs run, a default-<arg> for each of its arguments, checkpoint-path) -- Name a milestone namespace, such as rainbow.milestones.ahof-bisection, or run lein reproduce --all.\""
  [ns-sym]
  (try
    (when-let [problem (path-problem ns-sym)]
      (throw (ex-info problem {::argument-problem problem})))
    (require ns-sym)
    (let [run (ns-resolve ns-sym 'run)
          args (map #(some-> (ns-resolve ns-sym (symbol (str "default-" %))) deref)
                    (first (:arglists (meta run))))
          recorded-path (some-> (ns-resolve ns-sym 'checkpoint-path) deref)
          missing (first (remove #(.exists (java.io.File. (str %))) args))]
      (cond
        (not (and run (seq args) (every? some? args) recorded-path))
        {:namespace ns-sym :error (str "not a reproducible milestone (needs run, a default-<arg> for each of its arguments, checkpoint-path)"
                                       " -- Name a milestone namespace, such as rainbow.milestones.ahof-bisection, or run lein reproduce --all.")}
        missing
        {:namespace ns-sym :needs missing}
        :else
        (let [recorded (checkpoint/load-checkpoint recorded-path)
              rebuilt (:checkpoint (apply run args))
              claimed-id (:rainbow.checkpoint/id rebuilt)
              rebuilt-id (when (map? rebuilt)
                           (canonical/content-id (dissoc rebuilt :rainbow.checkpoint/id)))]
          {:namespace ns-sym
           :recorded-path recorded-path
           :recorded-status (:status recorded)
           :recorded-id (:checkpoint/id recorded)
           :rebuilt-id rebuilt-id
           :rebuilt-claimed-id claimed-id
           :match? (and (= :replayed (:status recorded))
                        (some? rebuilt-id)
                        (= claimed-id rebuilt-id)
                        (= rebuilt-id (:checkpoint/id recorded)))})))
    (catch Throwable t
      {:namespace ns-sym
       :error (or (::argument-problem (ex-data t))
                  (underscore-problem ns-sym)
                  (str (or (.getMessage t) (.getName (class t)))
                       (if (and (instance? java.io.FileNotFoundException t) (re-find #"Could not locate" (str (.getMessage t))))
                         (str " -- Check the namespace name (such as rainbow.milestones.ahof-bisection; lein reproduce --all rebuilds"
                              " every milestone), and run from the Rainbow directory so that its source file is on the classpath.")
                         " -- The milestone did not rebuild; fix the error above or name another milestone.")))})))

(defn reproducible-milestones
  "Every namespace under src/rainbow/milestones that has the reproducible shape (found by reading the
  source tree, so a new milestone is picked up without a list to maintain).

  Takes no arguments; the directory is relative to the working directory, so it returns [] when
  not run from the Rainbow directory. A namespace qualifies when its file defines run, a
  default-input-checkpoint-path and a checkpoint-path. Returns a vector of namespace symbols,
  sorted by name; lein reproduce --all rebuilds each of them.

  Example:
    (main/reproducible-milestones)
    ;; => [... rainbow.milestones.ahof-bisection ...]"
  []
  (->> (file-seq (java.io.File. "src/rainbow/milestones"))
       (filter #(.endsWith (.getName ^java.io.File %) ".clj"))
       (keep (fn [f]
               (let [text (slurp f)]
                 (when (and (re-find #"\(defn run \[" text)
                            (re-find #"\(def default-input-checkpoint-path" text)
                            (re-find #"\(def checkpoint-path" text))
                   (second (re-find #"\(ns ([\w.\-]+)" text))))))
       sort
       (mapv symbol)))

(def ^:private reproduce-usage "usage: lein reproduce <milestone-namespace> ... | lein reproduce --all")

(defn- reproduce-main [args]
  (let [all? (= ["--all"] (vec args))
        option (first (filter option? args))
        nss (delay (if all? (reproducible-milestones) (map symbol args)))]
    (cond
      (and (not all?) (some #{"--all"} args))
      (usage! "reproduce: --all rebuilds every milestone; give either --all or milestone namespaces" reproduce-usage)
      ;; B-20261031-1: an unknown option was read as a namespace name
      (and (not all?) option)
      (usage! (str "reproduce: unknown option " option " (the one option is --all, alone)") reproduce-usage)
      (empty? args) (usage! nil reproduce-usage)
      ;; B-20261102-17: --all where no milestone is found (not run from the Rainbow directory)
      (empty? @nss)
      (do (println "FAIL  --all -- no reproducible milestone found in src/rainbow/milestones under"
                   (.getAbsolutePath (java.io.File. ""))
                   "-- Run lein reproduce --all from the Rainbow directory.")
          false)
      :else
      (let [results (mapv (fn [n] (let [r (reproduce-milestone n)]
                                    (cond
                                      (:error r) (println "FAIL " n "--" (:error r))
                                      (:needs r) (println "NEEDS" n "--" (:needs r) "not found (scripts/export-mathlib-catalog.sh makes the Mathlib catalog)")
                                      :else (println (if (:match? r) "SAME " "DIFF ") n
                                                     (str "recorded " (:recorded-id r) " (" (name (:recorded-status r)) ")"
                                                          (when-not (:match? r) (str ", rebuilt " (:rebuilt-id r))))))
                                    (flush)
                                    r))
                          @nss)
            needs (count (filter :needs results))
            rebuilt (- (count results) needs)]
        (if (zero? rebuilt)
          ;; B-20261102-17: every milestone NEEDS an input, so nothing was checked
          (do (println "FAIL  nothing was rebuilt: every milestone named needs an input file that is missing"
                       "-- Make it as its NEEDS line says, or name a milestone that needs none, such as rainbow.milestones.ahof-bisection.")
              false)
          (do (println (count (filter :match? results)) "of" rebuilt "rebuilt checkpoints match their recorded content id"
                       (if (pos? needs) (str "(" needs " not rebuilt: an input file is missing)") ""))
              (every? #(or (:match? %) (:needs %)) results)))))))

(defn exit-code
  "The exit code of a command's result: 0 when everything checked (true), 2 on a usage error
  (:usage), 1 otherwise (a failed check or a refused input).

  result is what a command returns: true, :usage, or anything else (false, nil). Returns 0, 2
  or 1.

  Example:
    (map main/exit-code [true false nil :usage])
    ;; => (0 1 1 2)"
  [result]
  (cond (= :usage result) 2 (true? result) 0 :else 1))

(defn run
  "lein verify ... | lein reproduce ... | lein share-bundle ... | lein show ... (the first argument
  names the command); returns the exit code (see exit-code).

  Takes one sequence of argument strings, the command first. The command prints its report to
  *out*; an unknown or missing command prints \"unknown command: ..\" (when one was given) and the
  usage line, and returns 2. It does not exit the JVM (see -main).

  Example:
    (main/run [\"no-such-command\"])
    ;; => 2"
  [[command & args]]
  (exit-code (case command
               "verify" (verify-main args)
               "reproduce" (reproduce-main args)
               "share-bundle" (share-bundle-main args)
               "show" (show-main args)
               (usage! (when command (str "unknown command: " command))
                       "usage: lein verify ... | lein reproduce ... | lein share-bundle ... | lein show ..."))))

(defn -main
  "Runs the command named by the first argument and exits with its exit code.

  args are the command-line strings (the lein verify, reproduce, share-bundle and show aliases
  call it). It calls run, shuts down the agent thread pools and then calls System/exit, so it
  never returns.

  Example:
    (main/-main \"verify\" \"rainbow.math.finite.rational-argmax\")
    ;; => does not return: prints the checkpoint line and OK    rainbow.math.finite.rational-argmax (15 theorems: ...), then exits with status 0"
  [& args]
  (let [code (run args)]
    (shutdown-agents)
    (System/exit code)))
