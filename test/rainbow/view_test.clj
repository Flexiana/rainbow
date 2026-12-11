(ns rainbow.view-test
  "The Proof Explorer (lein explore): its data on small environments (the direct-term corpus, and a
  natural-number fixture whose example values the kernel computes), the page files, and proof
  bundles (replayed, claims shown, refused when the kernel or the base disagrees)."
  (:require [clojure.java.io :as io]
            [clojure.string :as string]
            [clojure.test :refer [deftest is testing]]
            [rainbow.history.direct-term-corpus :as direct-term-corpus]
            [rainbow.data.inductive :as inductive]
            [rainbow.elaborate :as elaborate]
            [rainbow.environment :as environment]
            [rainbow.kernel :as kernel]
            [rainbow.math.logic.function :as f]
            [rainbow.checkpoint :as checkpoint]
            [rainbow.persistence]
            [rainbow.term :as term]
            [rainbow.view :as view]))

;; ---------------------------------------------------------------- a JSON reader, so the files are read back as JSON

(defn- parse-json [^String s]
  (let [i (volatile! 0)
        peek* #(when (< @i (count s)) (.charAt s @i))
        ws #(while (and (peek*) (Character/isWhitespace (char (peek*)))) (vswap! i inc))
        expect (fn [^String t] (assert (.startsWith s t @i) (str "JSON: expected " t " at " @i)) (vswap! i + (count t)))]
    (letfn [(value []
              (ws)
              (let [c (peek*)]
                (case c
                  \{ (do (expect "{") (ws)
                         (if (= \} (peek*)) (do (expect "}") {})
                             (loop [m {}] (ws) (let [k (string*)] (ws) (expect ":") (let [m (assoc m k (value))] (ws)
                                                                                         (if (= \, (peek*)) (do (expect ",") (recur m)) (do (expect "}") m)))))))
                  \[ (do (expect "[") (ws)
                         (if (= \] (peek*)) (do (expect "]") [])
                             (loop [v []] (let [v (conj v (value))] (ws) (if (= \, (peek*)) (do (expect ",") (recur v)) (do (expect "]") v))))))
                  \" (string*)
                  \t (do (expect "true") true) \f (do (expect "false") false) \n (do (expect "null") nil)
                  (let [m (re-find #"^-?\d+(\.\d+)?([eE][-+]?\d+)?" (subs s @i))] (assert m (str "JSON: bad value at " @i))
                       (vswap! i + (count (first m))) (if (second m) (Double/parseDouble (first m)) (parse-long (first m)))))))
            (string* []
              (expect "\"")
              (let [sb (StringBuilder.)]
                (loop []
                  (let [c (.charAt s @i)]
                    (vswap! i inc)
                    (cond (= c \") (str sb)
                          (= c \\) (let [e (.charAt s @i)]
                                     (vswap! i inc)
                                     (if (= e \u) (do (.append sb (char (Integer/parseInt (subs s @i (+ @i 4)) 16))) (vswap! i + 4))
                                         (.append sb (case e \n \newline \t \tab \r \return \b \backspace \f \formfeed e)))
                                     (recur))
                          :else (do (.append sb c) (recur)))))))]
      (let [v (value)] (ws) (assert (= @i (count s)) "JSON: trailing text") v))))

(defn- tmp-dir [label] (str (doto (java.io.File/createTempFile (str "rainbow-view-" label) "") (.delete))))

;; ---------------------------------------------------------------- the Proof Explorer

(deftest the-direct-term-corpus-exports-every-declaration
  (let [env (direct-term-corpus/build-environment)
        dir (tmp-dir "day1")
        data (view/explorer-data env {:source {:kind "checkpoint" :path "day1"}})
        _ (view/write-page! dir "scripts/proof-explorer.html" "data.json" data false)
        json (parse-json (slurp (io/file dir "data.json")))]
    (testing "every theorem of the corpus is a root, and the closure adds nothing (no dependencies)"
      (is (= (count direct-term-corpus/proofs) (count (get json "nodes")) (count (get json "roots"))))
      (is (= (set (map (comp str :name) direct-term-corpus/proofs)) (set (map #(get % "alias") (get json "nodes"))))))
    (testing "each node carries the kernel's facts"
      (doseq [n (get json "nodes")]
        (is (= "theorem" (get n "kind")))
        (is (= [] (get n "axioms")) "the direct-term proofs use no axiom")
        (is (= "assume" (get-in n ["proof" "k"])) "every proof here starts with a lambda")
        (is (string/starts-with? (get n "statement") (get n "alias")))))
    (is (= (environment/environment-id env) (get json "environment")))
    (testing "the page carries the same data inline, so it opens from disk"
      (let [html (slurp (io/file dir "index.html"))
            inline (second (re-find #"(?s)<script id=\"rainbow-data\" type=\"application/json\">(.*?)</script>" html))]
        (is (= json (parse-json inline)))
        (is (not (string/includes? html "/*RAINBOW-DATA*/")))
        (is (string/includes? html "integrity=\"sha384-"))))))

(defn- nat-fixture
  "The direct-term corpus with Nat and equality (rainbow.data.inductive), plus a definition and two
  theorems about it, each added by the kernel."
  []
  (let [nat (f/const* 'data/Nat []) succ #(f/app (f/const* 'data/succ []) %) level [:succ [:zero]]
        add-two #(f/app (f/const* 'fixture/add-two []) %)
        add (fn [env kind alias type value]
              (let [core #(:term (elaborate/core-expression env %)) t (core type) v (core value)
                    r (kernel/add-declaration env {:rainbow/kind kind :rainbow/aliases #{alias} :rainbow/universes []
                                                   :rainbow/type t :rainbow/value v
                                                   :rainbow/transparency (if (= :definition kind) :reducible :opaque)
                                                   :rainbow/dependencies (into (term/constants t) (term/constants v))
                                                   :rainbow/provenance {:origin :native :producer :view-test} :rainbow/schema-version 1})]
                (assert (= :accepted (:status r)) (pr-str (dissoc r :environment)))
                (:environment r)))]
    (-> (inductive/build-environment)
        (add :definition 'fixture/add-two (f/arrow nat nat) (f/lam [['n nat]] (succ (succ 'n))))
        (add :theorem 'fixture/add-two-unfolds (f/forall [['n nat]] (f/equality level nat (add-two 'n) (succ (succ 'n))))
             (f/lam [['n nat]] (f/app (f/const* 'equality/reflexive [level]) nat (succ (succ 'n)))))
        (add :theorem 'fixture/add-two-twice (f/forall [['m nat] ['n nat]] (f/equality level nat (add-two (add-two 'm)) (succ (succ (succ (succ 'm))))))
             (f/lam [['m nat] ['n nat]] (f/app (f/const* 'equality/reflexive [level]) nat (succ (succ (succ (succ 'm))))))))))

(deftest example-values-are-computed-by-the-kernel
  (let [env (nat-fixture)
        roots (map #(environment/resolve-id env %) '[fixture/add-two-unfolds fixture/add-two-twice])
        dir (tmp-dir "nat")
        _ (view/write-page! dir "scripts/proof-explorer.html" "data.json" (view/explorer-data env {:roots roots}) true)
        json (parse-json (slurp (io/file dir "data.json")))
        by-alias (into {} (map (juxt #(get % "alias") identity) (get json "nodes")))
        unfolds (by-alias "fixture/add-two-unfolds")]
    (testing "the closure of the two roots: themselves, the definition, Nat, its constructors, Eq and reflexivity"
      (is (= 2 (count (get json "roots"))))
      (is (= (count (into #{} (mapcat #(tree-seq (constantly true) (fn [id] (:rainbow/dependencies (environment/declaration env id))) %)) roots))
             (count (get json "nodes"))))
      (is (every? by-alias ["fixture/add-two" "data/Nat" "data/succ" "equality/Eq" "equality/reflexive"])))
    (testing "the first input row is 2: add-two 2 and succ (succ 2) both normalize to 4"
      (let [row (first (get unfolds "examples"))]
        (is (= "nat" (get row "type")))
        (is (= [2] (get row "inputs")))
        (is (= 4 (get row "lhs") (get row "rhs")))
        (is (true? (get row "equal")))
        (is (some #(= {"expr" "(fixture/add-two 2)" "value" 4} %) (get row "steps")))))
    (testing "every row agrees with the kernel's own normalization of the instantiated sides"
      (doseq [row (get unfolds "examples") :let [[n] (get row "inputs")]]
        (is (= (+ n 2) (get row "lhs") (get row "rhs")))
        (is (= {:status :normalized :term [:nat (+ n 2)]}
               (select-keys (kernel/normalize env [:app [:const (environment/resolve-id env 'fixture/add-two) []] [:nat n]] {:rainbow.kernel/literals true}) [:status :term])))))
    (testing "two binders, one unused"
      (is (every? #(= 2 (count (get % "inputs"))) (get-in by-alias ["fixture/add-two-twice" "examples"])))
      (is (= "assume" (get-in by-alias ["fixture/add-two-twice" "proof" "k"]))))
    (testing "a definition gets no examples, and its statement comes from the renderer"
      (is (nil? (get-in by-alias ["fixture/add-two" "examples"])))
      (is (string/starts-with? (get-in by-alias ["fixture/add-two" "statement"]) "fixture/add-two :")))
    (testing "--offline inlines the vendored libraries and drops every network reference"
      (let [html (slurp (io/file dir "index.html"))]
        (is (not (re-find #"<script src=" html)))
        (is (not (re-find #"fonts\.googleapis|cdnjs|cdn\.jsdelivr" html)))
        (is (string/includes? html (subs (slurp "scripts/cytoscape-3.28.1.min.js") 0 200)))))))

;; ---------------------------------------------------------------- the graph library's options (B-20261030-5)

(deftest the-explorer-page-sets-no-cytoscape-option-that-warns
  ;; cytoscape 3.28 logs a console warning on load for a custom wheelSensitivity and for the
  ;; deprecated `width: label` style; a generated page must load with an empty console
  (let [html (slurp "scripts/proof-explorer.html")
        graph (subs html (string/index-of html "cytoscape({") (string/index-of html "// ------------------------------------------------------------ tooltip"))]
    (testing "no custom wheel sensitivity"
      (is (not (string/includes? html "wheelSensitivity"))))
    (testing "no `label` value for width or height; a node is sized by measuring its label"
      (is (not (re-find #"[\"']?(width|height)[\"']?\s*:\s*[\"']label[\"']" html)))
      (is (string/includes? graph "\"width\": labelWidth"))
      (is (string/includes? graph "measureText(n.data(\"label\"))")))))

;; ---------------------------------------------------------------- a proof bundle on the default checkpoint

(def ^:private default-checkpoint "artifacts/ahof/d63-eligibility-traces/checkpoint.edn.gz")

(deftest a-proof-bundle-is-replayed-and-its-claims-shown
  (let [base (:environment (checkpoint/load-checkpoint default-checkpoint))
        nat (f/const* 'data/Nat []) level [:succ [:zero]]
        core #(:term (elaborate/core-expression base %))
        t (core (f/forall [['n nat]] (f/equality level nat 'n 'n)))
        v (core (f/lam [['n nat]] (f/app (f/const* 'equality/reflexive [level]) nat 'n)))
        r (kernel/add-declaration base {:rainbow/kind :theorem :rainbow/aliases #{'bundle/self-equal} :rainbow/universes []
                                        :rainbow/type t :rainbow/value v :rainbow/transparency :opaque
                                        :rainbow/dependencies (into (term/constants t) (term/constants v))
                                        :rainbow/provenance {:origin :native :producer :view-test} :rainbow/schema-version 1})
        id (environment/resolve-id (:environment r) 'bundle/self-equal)
        bundle {:rainbow.bundle/schema-version 1
                :base {:checkpoint default-checkpoint :modules []
                       :environment-id (environment/environment-id base) :names-id (rainbow.persistence/names-id base)}
                :claims {'bundle/self-equal {:id id :axioms #{}}}
                :declarations [(environment/declaration (:environment r) id)]}
        write (fn [b] (let [f (str (tmp-dir "bundle") ".edn")] (spit f (pr-str b)) f))
        dir (tmp-dir "bundle-page")
        data (view/explore! (write bundle) dir {})]
    (is (= :accepted (:status r)))
    (testing "the default roots are the bundle's claims"
      (is (= [id] (:roots data)))
      (is (= [{:alias "bundle/self-equal" :id id :resolved id :axioms [] :ok true}] (:claims data)))
      (is (= "bundle" (get-in data [:source :kind])))
      (is (= (environment/environment-id base) (:baseEnvironment data))))
    (testing "the same bundle saved with a UTF-8 byte order mark is explored as the bundle (B-20261110-1, E2E T-V02)"
      (let [f (str (tmp-dir "bundle-bom") ".edn")]
        (spit f (str "\uFEFF" (pr-str bundle)))
        (is (= (:claims data) (:claims (view/explore! f (tmp-dir "bundle-bom-page") {}))))))
    (testing "a second form after the bundle is refused, not ignored (B-20261109-1)"
      (let [f (str (tmp-dir "bundle-two") ".edn")]
        (spit f (str (pr-str bundle) "\n" (pr-str bundle)))
        (is (thrown-with-msg? clojure.lang.ExceptionInfo #"^the file holds more than one EDN form"
                              (view/explore! f (tmp-dir "bundle-two-page") {})))))
    (testing "a claim whose recorded axioms differ from the kernel's is shown as not matching"
      (let [wrong (assoc-in bundle [:claims 'bundle/self-equal :axioms] #{"sha256:0"})]
        (is (= [false] (map :ok (:claims (view/explore! (write wrong) dir {})))))))
    (testing "a bundle whose proof the kernel rejects is refused"
      (let [wrong (assoc-in bundle [:declarations 0 :rainbow/value] (core (f/lam [['n nat]] 'n)))]
        (is (thrown-with-msg? clojure.lang.ExceptionInfo #"kernel rejected bundle entry" (view/explore! (write wrong) dir {})))))
    (testing "a bundle whose base does not reproduce its environment id is refused"
      (let [wrong (assoc-in bundle [:base :environment-id] "sha256:0")]
        (is (thrown-with-msg? clojure.lang.ExceptionInfo #"environment id" (view/explore! (write wrong) dir {})))))))

;; ---------------------------------------------------------------- lein explore: refusals and usage errors (B-20261030-1)

(defn- run-explore
  "[exit code, printed text] of lein explore with args."
  [& args]
  (let [code (atom nil) text (with-out-str (reset! code (view/run args)))] [@code text]))

(defn- actionable-failure?
  "One FAIL explore line naming `what`, with a reason and something to check, and no raw exception."
  [text what]
  (and (re-find #"(?m)^FAIL explore .+ -- .+ -- .*\b(Check|Name|Use)\b" text)
       (string/includes? text what)
       (not (re-find #"Execution error|Full report at|Exception|\.java:\d+" text))))

(deftest explore-refuses-wrong-inputs-with-one-actionable-line
  (let [dir (tmp-dir "refusals") _ (.mkdirs (io/file dir))
        file (fn [name content] (let [f (io/file dir name)] (spit f content) (str f)))
        out (str (io/file dir "page"))
        missing (str (io/file dir "does-not-exist.edn"))
        truncated (file "truncated.edn" "{:rainbow.bundle/schema-version 1 :base {:checkpoint \"artifacts/x")
        not-a-bundle (file "not-a-bundle.edn" "{:hello \"not a bundle\"}")
        future-schema (file "future.edn" "{:rainbow.bundle/schema-version 99}")
        no-base (file "no-base.edn" (pr-str {:rainbow.bundle/schema-version 1 :base {:checkpoint "artifacts/no/such/checkpoint.edn.gz" :modules []}
                                             :claims {} :declarations []}))
        checkpoint-file (file "small.edn.gz" "")]
    (testing "the E2E inputs (D23-D28): each is one FAIL line, exit 1, and nothing is written"
      (doseq [[args what why] [[[missing out] missing #"no such file"]
                               [[truncated out] truncated #"not readable: EOF while reading"]
                               [[not-a-bundle out] not-a-bundle #"neither a proof bundle .* nor a checkpoint"]
                               [[future-schema out] future-schema #"schema 99"]
                               [[no-base out] "the bundle's base checkpoint artifacts/no/such/checkpoint.edn.gz" #"could not be read"]
                               [["artifacts/no/such/checkpoint.edn.gz" out] "artifacts/no/such/checkpoint.edn.gz" #"no such file"]
                               [[dir out] dir #"is a directory"]]]
        (let [[code text] (apply run-explore args)]
          (is (= 1 code) text)
          (is (actionable-failure? text what) text)
          (is (re-find why text) text)
          (is (not (re-find #"checkpoint did not replay" text)) text)
          (is (not (.exists (io/file out))) "no page is written"))))
    (testing "an unknown --roots name, an unknown or non-proof --modules namespace, a missing --lean file"
      (with-redefs [checkpoint/load-checkpoint (constantly {:status :replayed :environment (direct-term-corpus/build-environment)})]
        (doseq [[args what why] [[[checkpoint-file out "--roots" "no.such/theorem"] "--roots no.such/theorem" #"no declaration named no.such/theorem"]
                                 [[checkpoint-file out "--modules" "rainbow.no.such.module"] "module rainbow.no.such.module" #"could not be loaded"]
                                 [[checkpoint-file out "--modules" "rainbow.render"] "module rainbow.render" #"not a proof module"]
                                 [[checkpoint-file out "--lean" missing] (str "--lean " missing) #"no such file"]
                                 [[checkpoint-file out "--loop" truncated] (str "--loop " truncated) #"not readable EDN"]]]
          (let [[code text] (apply run-explore args)]
            (is (= 1 code) text)
            (is (actionable-failure? text what) text)
            (is (re-find why text) text)
            (is (not (.exists (io/file out))) "no page is written")))
        (testing "and the same checkpoint with a known root is written, exit 0"
          (let [[code text] (run-explore checkpoint-file out "--roots" (str (:name (first direct-term-corpus/proofs))))]
            (is (= 0 code) text)
            (is (.exists (io/file out "index.html")))))))))

;; B-20261110-1, B-20261109-1: explore reads its source and data files with rainbow.edn-text/read-one
(deftest explore-reads-one-form-and-names-the-reader-error
  (let [dir (tmp-dir "reader") _ (.mkdirs (io/file dir))
        file (fn [name content] (let [f (io/file dir name)] (spit f content) (str f)))
        out (str (io/file dir "page"))
        bom-not-a-bundle (file "bom-not-a-bundle.edn" "\uFEFF{:hello \"not a bundle\"}")
        two-forms (file "two.edn" "{:rainbow.bundle/schema-version 1}\n{:rainbow.bundle/schema-version 1}\n")
        ratio (file "ratio.edn" "{:rainbow.bundle/schema-version 1\n :x 1/0}")
        dispatch (file "dispatch.edn" "{:rainbow.bundle/schema-version #=(+ 1 0)}")
        truncated (file "truncated.edn" "{:rainbow.bundle/schema-version 1 :base {:checkpoint \"artifacts/x")
        checkpoint-file (file "small.edn.gz" "")]
    (testing "the source file"
      (doseq [[path why check] [[bom-not-a-bundle #"-- neither a proof bundle .* nor a checkpoint .*, but a map without either key -- " nil]
                                [two-forms #"-- the file holds more than one EDN form \(another follows the first, which ends on line 1\) -- "
                                 #"-- Check the file: keep one bundle or checkpoint per file\. "]
                                [ratio #"-- not readable on line 2: Divide by zero -- " #"-- Check the EDN on line 2, where the reader stopped\. "]
                                [dispatch #"-- not readable on line 1: No dispatch macro for: = -- " #"-- Check the EDN on line 1, where the reader stopped\. "]
                                [truncated #"-- not readable: EOF while reading" #"-- Check that the file is complete \(a copy cut short"]]]
        (testing path
          (let [[code text] (run-explore path out)]
            (is (= 1 code) text)
            (is (actionable-failure? text path) text)
            (is (re-find why text) text)
            (when check (is (re-find check text) text))
            (is (not (re-find #"a Symbol" text)) text)
            (is (not (.exists (io/file out))) "no page is written")))))
    (testing "a data file (--loop): a second form and a read error that is not a missing bracket"
      (with-redefs [checkpoint/load-checkpoint (constantly {:status :replayed :environment (direct-term-corpus/build-environment)})]
        (doseq [[path why] [[two-forms #"-- the file holds more than one EDN form .* -- Check that the --loop file holds one EDN value\."]
                            [ratio #"-- not readable EDN on line 2: Divide by zero -- Check the EDN on line 2 of the --loop file, where the reader stopped\."]
                            [truncated #"-- not readable EDN: EOF while reading.* -- Check that the --loop file is complete EDN, with every bracket closed\."]]]
          (testing path
            (let [[code text] (run-explore checkpoint-file out "--loop" path)]
              (is (= 1 code) text)
              (is (actionable-failure? text (str "--loop " path)) text)
              (is (re-find why text) text)
              (is (not (.exists (io/file out))) "no page is written"))))))))

(deftest a-loop-record-for-an-alias-the-checkpoint-already-has-is-not-badged
  ;; B-20261102-6: install-loop-proofs skips a record whose alias the environment already has, so
  ;; that theorem is the checkpoint's (here hand-written), not the loop's, and gets no loop badge.
  (let [dir (tmp-dir "loop-alias") _ (.mkdirs (io/file dir))
        checkpoint-file (str (io/file dir "small.edn.gz")) _ (spit checkpoint-file "")
        out (str (io/file dir "page"))
        prop (term/sort-term [:zero])
        identity-at-prop {:type (term/pi-term prop (term/pi-term (term/bound 0) (term/bound 1)))
                          :proof (term/lambda-term prop (term/lambda-term (term/bound 0) (term/bound 0)))}
        loop-file (str (doto (io/file dir "loop.edn")
                         (spit (pr-str [{:alias 'logic/polymorphic-identity :how "AI proposal" :proved identity-at-prop}
                                        {:alias 'loop/identity-at-prop :how "search" :proved identity-at-prop}
                                        {:alias 'loop/identity-at-prop :how "hand-written" :proved identity-at-prop}]))))]
    (with-redefs [checkpoint/load-checkpoint (constantly {:status :replayed :environment (direct-term-corpus/build-environment)})]
      (let [[code text] (run-explore checkpoint-file out "--loop" loop-file "--roots" "logic/polymorphic-identity,loop/identity-at-prop")
            json (parse-json (slurp (io/file out "data.json")))
            by-alias (into {} (map (juxt #(get % "alias") identity) (get json "nodes")))
            hand (by-alias "logic/polymorphic-identity")]
        (is (= 0 code) text)
        (testing "the checkpoint's own theorem is not shown with the loop record's provenance"
          (is (some? hand))
          (is (nil? (get hand "how")) (pr-str (select-keys hand ["how" "howClass"])))
          (is (nil? (get hand "howClass")))
          (is (not-any? #(and (= (get hand "id") (get % "id")) (string/includes? (get % "caption") "proving loop")) (get json "tour"))
              (pr-str (get json "tour"))))
        (testing "the proof the kernel added from the loop record is badged with that record's :how, the first one"
          (is (= "search" (get-in by-alias ["loop/identity-at-prop" "how"]))))
        (testing "the footer and the summary line count only proofs the loop added"
          (is (= 1 (get-in json ["loop" "proofs"])))
          (is (string/includes? text "1 loop badges") text))))))

(deftest explore-usage-errors-exit-2
  (doseq [args [[] ["--offline"] ["b.edn" "out" "extra"] ["b.edn" "--roots"] ["b.edn" "--roots" "--offline"]
                ["b.edn" "--root" "x"] ["b.edn" "--tree-cap" "abc"] ["b.edn" "--tree-cap" "0"]]]
    (let [[code text] (apply run-explore args)]
      (is (= 2 code) (pr-str args))
      (is (string/includes? text "usage: lein explore") (pr-str args))
      (is (not (re-find #"FAIL|Exception" text)) (pr-str args)))))

(deftest explore-refuses-modules-for-a-bundle-source
  ;; B-20261102-16: a bundle installs the base modules it records, so --modules was silently ignored
  ;; for a bundle source (`lein explore b.edn --modules no.such.ns` exited 0), although run says an
  ;; unknown module is refused. A --modules list other than the bundle's own is now refused.
  (let [dir (tmp-dir "bundle-modules") _ (.mkdirs (io/file dir))
        out (str (io/file dir "page"))
        base (direct-term-corpus/build-environment)
        bundle-file (str (doto (io/file dir "bundle.edn")
                           (spit (pr-str {:rainbow.bundle/schema-version 1
                                          :base {:checkpoint "small.edn.gz" :modules []
                                                 :environment-id (environment/environment-id base)}
                                          :claims {} :declarations []}))))]
    (with-redefs [checkpoint/load-checkpoint (constantly {:status :replayed :environment base})]
      (doseq [modules ["no.such.ns" "rainbow.render"]]
        (testing (str "--modules " modules " with a bundle is one FAIL line, exit 1, and nothing is written")
          (let [[code text] (run-explore bundle-file out "--modules" modules)]
            (is (= 1 code) text)
            (is (actionable-failure? text (str "--modules " modules)) text)
            (is (re-find #"bundle" text) text)
            (is (not (.exists (io/file out))) "no page is written"))))
      (testing "the same bundle without --modules is written, exit 0"
        (let [[code text] (run-explore bundle-file out)]
          (is (= 0 code) text)
          (is (.exists (io/file out "index.html"))))))))

(deftest the-page-names-its-source-without-the-local-directory
  ;; B-20261105-10: the page printed the source path as typed, e.g. `Declarations of the proof bundle
  ;; /Users/.../errors/good-bundle.edn`, on a page meant to be shared. It now shows the path relative
  ;; to the Rainbow directory (the working directory) for a file inside it, else the file name alone,
  ;; for the source and for a bundle's base checkpoint.
  (let [dir (tmp-dir "source-path") _ (.mkdirs (io/file dir))
        out (str (io/file dir "page"))
        base (direct-term-corpus/build-environment)
        page-text #(str (slurp (io/file out "data.json")) (slurp (io/file out "index.html")))
        source #(get (parse-json (slurp (io/file out "data.json"))) "source")]
    (with-redefs [checkpoint/load-checkpoint (constantly {:status :replayed :environment base})]
      (testing "a bundle outside the Rainbow directory, typed as an absolute path, recording an absolute base checkpoint"
        (let [bundle-file (str (doto (io/file dir "good-bundle.edn")
                                 (spit (pr-str {:rainbow.bundle/schema-version 1
                                                :base {:checkpoint (str (io/file dir "base.edn.gz")) :modules []
                                                       :environment-id (environment/environment-id base)}
                                                :claims {} :declarations []}))))
              [code text] (run-explore bundle-file out)]
          (is (.isAbsolute (io/file bundle-file)))
          (is (= 0 code) text)
          (is (= {"kind" "bundle" "path" "good-bundle.edn" "checkpoint" "base.edn.gz" "modules" []} (source)))
          (is (not (string/includes? (page-text) dir)) "neither data.json nor index.html holds the local directory")))
      (testing "a checkpoint inside the Rainbow directory, typed as an absolute path, is shown relative to it"
        (let [root (System/getProperty "user.dir")
              f (io/file root "target" (str "view-source-path-" (System/nanoTime) ".edn.gz"))]
          (.mkdirs (.getParentFile f))
          (spit f "")
          (try (let [[code text] (run-explore (str f) out "--roots" (str (:name (first direct-term-corpus/proofs))))
                     shown (str "target/" (.getName f))]
                 (is (= 0 code) text)
                 (is (= {"kind" "checkpoint" "path" shown "checkpoint" shown "modules" []} (source)))
                 (is (not (string/includes? (page-text) root)) "the page does not hold the Rainbow directory's location"))
               (finally (.delete f)))))
      (testing "a relative path is shown as typed"
        (let [rel (str "target/view-source-path-" (System/nanoTime) ".edn.gz")]
          (spit (io/file rel) "")
          (try (let [[code text] (run-explore rel out "--roots" (str (:name (first direct-term-corpus/proofs))))]
                 (is (= 0 code) text)
                 (is (= rel (get (source) "path"))))
               (finally (.delete (io/file rel)))))))))

(deftest write-page-writes-nothing-when-the-template-or-a-script-is-missing
  ;; B-20261102-18: write-page! made the directory and wrote the JSON before reading the template
  ;; (and, with --offline, the vendored scripts), so explore or lp-view run outside the Rainbow
  ;; directory left a directory with data.json and no index.html, although both say nothing is written.
  (let [data {:nodes []}]
    (testing "a missing template"
      (let [dir (tmp-dir "no-template")]
        (is (thrown? Exception (view/write-page! dir "scripts/no-such-template.html" "data.json" data false)))
        (is (not (.exists (io/file dir))) "no directory and no JSON are written")))
    (testing "a missing vendored script with --offline"
      (let [dir (tmp-dir "no-script")]
        (with-redefs [view/vendored {"https://example.invalid/x.js" "scripts/no-such-script.js"}]
          (is (thrown? Exception (view/write-page! dir "scripts/proof-explorer.html" "data.json" data true))))
        (is (not (.exists (io/file dir))) "no directory and no JSON are written")))
    (testing "with the template and scripts present both files are written"
      (let [dir (tmp-dir "page-ok")]
        (view/write-page! dir "scripts/proof-explorer.html" "data.json" data true)
        (is (.exists (io/file dir "data.json")))
        (is (.exists (io/file dir "index.html")))))))
