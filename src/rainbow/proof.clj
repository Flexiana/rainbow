(ns rainbow.proof
  "Immutable proof states and kernel-checked terminal reconstruction."
  (:require [rainbow.canonical :as canonical]
            [rainbow.environment :as environment]
            [rainbow.kernel :as kernel]
            [rainbow.term :as term]))

(defn hole
  "A hole: the placeholder [:hole ID] that a partial proof term holds where the open goal with
  :goal/id ID will be filled in. Returns the two-element vector [:hole id].

  Example:
    (proof/hole \"g-0\")
    ;; => [:hole \"g-0\"]"
  [id] [:hole id])
(defn hole?
  "True when VALUE is a hole, i.e. a two-element vector whose first element is :hole (any id);
  false otherwise.

  Example:
    (proof/hole? [:hole \"g-0\"])
    ;; => true"
  [value] (and (vector? value) (= :hole (first value)) (= 2 (count value))))

(defn replace-hole
  "Fills the hole with id ID in the partial proof term PARTIAL with REPLACEMENT (a term, which may
  itself contain new holes), walking nested vectors. Returns the new partial term; PARTIAL comes
  back unchanged when it holds no such hole.

  Example:
    (proof/replace-hole [:app [:hole \"g-0\"] [:bound 0]] \"g-0\" [:bound 1])
    ;; => [:app [:bound 1] [:bound 0]]"
  [partial id replacement]
  (cond
    (= partial (hole id)) replacement
    (not (vector? partial)) partial
    :else (mapv #(replace-hole % id replacement) partial)))

(defn contains-holes?
  "True when the partial proof term PARTIAL still contains at least one hole anywhere inside it
  (an unfinished proof), false for a complete term.

  Example:
    (proof/contains-holes? [:lam [:sort [:zero]] [:hole \"g-1\"] :explicit])
    ;; => true"
  [partial]
  (cond
    (hole? partial) true
    (vector? partial) (boolean (some contains-holes? partial))
    :else false))

(defn term-axioms
  "Computes the explicit transitive axiom closure of a proof term.
  Takes CHECKED-ENVIRONMENT and PROOF-TERM; returns the set of declaration ids (\"sha256:...\"
  strings) of the axioms the term depends on: for every constant in the term that the environment
  declares, its recorded :rainbow/axioms, plus the constant itself when it is an axiom. Constants
  the environment does not declare are skipped. A term without constants gives #{}.

  Example:
    (proof/term-axioms env [:lam [:sort [:zero]] [:bound 0] :explicit])
    ;; => #{}"
  [checked-environment proof-term]
  (reduce
   (fn [result id]
     (if-let [declaration (environment/declaration checked-environment id)]
       (cond-> (into result (:rainbow/axioms declaration))
         (= :axiom (:rainbow/kind declaration)) (conj id))
       result))
   #{}
   (term/constants proof-term)))

(defn close-over-context
  "Abstracts an open term over an innermost-first local context.
  CONTEXT is a vector of {:goal/type type :goal/mode mode} maps whose first entry is [:bound 0];
  CONSTRUCTOR is term/pi-term (to close a goal's target into a type) or term/lambda-term (to close
  a proof). A missing :goal/mode counts as :explicit. Returns the closed term; an empty context
  returns EXPRESSION unchanged.

  Example:
    (proof/close-over-context [{:goal/type [:sort [:zero]]}] [:bound 0] term/pi-term)
    ;; => [:pi [:sort [:zero]] [:bound 0] :explicit]"
  [context expression constructor]
  (reduce (fn [body {:goal/keys [type mode]}]
            (constructor type body (or mode :explicit)))
          expression
          context))

;; ---- untrusted search-side conversion: fast answers the kernel would give; it rechecks every proof ----
(defn application-spine
  "Splits a (possibly nested) application into its head and its arguments in order. Returns
  [head [argument ...]]; an expression that is not an [:app ...] comes back as [expression []].

  Example:
    (proof/application-spine [:app [:app [:const \"f\" []] [:bound 0]] [:bound 1]])
    ;; => [[:const \"f\" []] [[:bound 0] [:bound 1]]]"
  [expression]
  (loop [current expression arguments []]
    (if (= :app (first current)) (recur (second current) (into [(nth current 2)] arguments)) [current arguments])))

(def ^:private memos (atom {}))
(def ^:private normal-cache-node-limit
  ;; Vector nodes retained by all normal-cache entries together, keys included.
  ;; This bounds retention only, not the working heap of kernel/normalize.
  200000)

(defn- normal-entry-weight [expression value limit]
  ;; Count shared subterms by identity, never by their expanded tree size.
  ;; Summing per-entry counts conservatively overcounts cross-entry sharing.
  (let [seen (java.util.IdentityHashMap.)]
    (loop [pending [expression value]]
      (cond
        (> (.size seen) limit) (inc limit)
        (empty? pending) (.size seen)
        :else
        (let [node (peek pending) rest (pop pending)]
          (if (and (vector? node) (not (.containsKey seen node)))
            (do (.put seen node true)
                (recur (into rest (filter vector? node))))
            (recur rest)))))))

(defn- remember-normal! [environment expression value]
  (let [weight (normal-entry-weight expression value normal-cache-node-limit)]
    (when (<= weight normal-cache-node-limit)
      (swap! memos update ::normal
             (fn [[latest cache total :as current]]
               ;; Extended tuple is private to ::normal. Other memo kinds keep
               ;; [environment cache]; normal-form readers can still take two.
               (let [same? (and (identical? latest environment) (integer? total))]
                 (cond
                   ;; Another worker may have inserted the same pure result.
                   (and same? (contains? cache expression)) current
                   (and same? (< (count cache) 256)
                        (<= (+ total weight) normal-cache-node-limit))
                   [environment (assoc cache expression value) (+ total weight)]
                   ;; As with the entry-count cap, drop the old batch. Capacity
                   ;; check and insertion share one atomic swap across workers.
                   :else [environment {expression value} weight])))))))

(defn memoized
  "A pure function of (environment, key), remembered for the latest environment: 256 results per
  `kind` (65536 for ::infer), so a search pays for a normal form, type or hash once.
  KIND is a keyword naming the cache, ENVIRONMENT is compared by identity, KEY is any value and
  COMPUTE is a function of no arguments, called only on a miss. Returns the cached value, or
  COMPUTE's value (then remembered). A different environment, or a full cache, starts a fresh
  cache for that kind.
  ::normal additionally bounds retained key/value vector nodes across the cache.

  Example:
    (proof/memoized :demo env :answer (fn [] 42))
    ;; => 42"
  [kind environment key compute]
  (let [[latest cache] (get @memos kind)]
    (if-let [hit (and (identical? latest environment) (find cache key))]
      (val hit)
      (let [value (compute)]
        (if (= kind ::normal)
          (remember-normal! environment key value)
          (swap! memos update kind (fn [[latest cache]] (if (and (identical? latest environment) (< (count cache) (if (= kind ::infer) 65536 256)))
                                                          [latest (assoc cache key value)] [environment {key value}]))))
        value))))

(defn normal
  "Untrusted search-side helper: the kernel's normal form of EXPRESSION in ENVIRONMENT (the :term
  of kernel/normalize, with numerals given back in unary form), memoized per environment. The latest environment's
  cache retains at most 256 entries and 200,000 vector nodes across keys and values;
  larger results are returned unchanged but not retained. This is not a kernel heap limit.
  Returns the normal term, or nil when the kernel rejects the term or exceeds its budget.

  Example:
    (proof/normal env [:sort [:zero]])
    ;; => [:sort [:zero]]"
  [environment expression]
  (memoized ::normal environment expression #(:term (kernel/normalize environment expression))))

(def ^:private numerals #{(second @#'kernel/zero-term) (second @#'kernel/succ-term)})
(defn- head-view [environment expression]   ; the kernel's own whnf (read-only use), or nil
  (try (first (#'kernel/whnf* environment expression 100000 #{})) (catch clojure.lang.ExceptionInfo _ nil)))

;; proof/normal gives nil when the kernel rejects a term or a budget runs out (the reduction budget,
;; or the 1,000,000 unary numeral nodes: [:nat 1000001] alone exceeds it). Its consumers go through
;; the two helpers below, or report :tactic/normalization-failed; none may read nil as a shape or
;; hash it as a value (B-20261116-5, -6, -7, -23).
(defn normal-or-whnf
  "Untrusted search-side helper for a caller that reads only the outer shape of EXPRESSION (a Pi,
  a sort, a head constant): proof/normal's normal form when it succeeds, else the kernel's weak-head
  normal form (whnf, fuel 100,000), else nil. The whnf keeps numerals compact, so a type such as
  x = 1000001, whose unary normal form is over the kernel's budget, still shows the Pi of Eq's
  Leibniz body. Takes ENVIRONMENT and EXPRESSION; returns a core term definitionally equal to
  EXPRESSION, or nil when neither form is available. A caller reports that nil as a failure
  (tactics use :tactic/normalization-failed) and never reads it as a shape.

  Example:
    (proof/normal-or-whnf env [:sort [:zero]])
    ;; => [:sort [:zero]]"
  [environment expression]
  (or (normal environment expression) (head-view environment expression)))

(defn normal-key
  "The value a content hash takes for EXPRESSION up to definitional unfolding: proof/normal's normal
  form, or {:proof/unnormalized EXPRESSION} when normalization fails. A term is a vector, so the
  tagged map never equals a normal form, and two expressions that do not normalize get the same key
  only when they are the same term (alpha-equivalent: terms use de Bruijn indices). Takes
  ENVIRONMENT and EXPRESSION; returns a core term or that map.

  Example:
    (proof/normal-key env [:sort [:zero]])
    ;; => [:sort [:zero]]"
  [environment expression]
  (let [normal-form (normal environment expression)]
    (if (some? normal-form) normal-form {:proof/unnormalized expression})))

(defn rigid-view
  "The whnf of `expression` when its head fixes its normal form's outer shape (Pi, sort, bound
  variable, or a non-numeral constant: whnf leaves no redex at a constant head), else nil.
  Takes ENVIRONMENT and EXPRESSION; also returns nil when the kernel's whnf fails (for example on
  an unknown constant). A lambda, a let or a literal head gives nil.

  Example:
    (proof/rigid-view env [:sort [:zero]])
    ;; => [:sort [:zero]]"
  [environment expression]
  (let [view (head-view environment expression) [head arguments] (application-spine view)]
    (when (case (first head) (:pi :sort) (empty? arguments) :bound true :const (not (numerals (second head))) false)
      view)))

(defn distinct-normal-forms?
  "True only when the normal forms differ (so kernel definitional equality, which compares them up
  to levels, is false): rigid views differ in shape, head, arity or a corresponding part.
  Takes ENVIRONMENT, the terms LEFT and RIGHT, and DEPTH, the recursion bound (search uses 24).
  Returns a boolean; false means \"not shown different\", not \"equal\" (equal inputs give false).

  Example:
    (proof/distinct-normal-forms? env [:sort [:zero]] [:pi [:sort [:zero]] [:sort [:zero]] :explicit] 24)
    ;; => true"
  [environment left right depth]
  (let [l (when (and (pos? depth) (not= left right)) (rigid-view environment left))
        r (when l (rigid-view environment right))
        [lh la] (application-spine l) [rh ra] (application-spine r)
        different? #(distinct-normal-forms? environment %1 %2 (dec depth))]
    (boolean
     (when r
       (cond (not= (first lh) (first rh)) true
             (= :sort (first lh)) false
             (= :pi (first lh)) (or (not= (nth lh 3) (nth rh 3)) (different? (second lh) (second rh))
                                    (different? (nth lh 2) (nth rh 2)))
             (or (not= (second lh) (second rh)) (not= (count la) (count ra))) true
             :else (some true? (map different? la ra)))))))

(defn convertible?
  "Untrusted fast definitional-equality test used by search: false at once when
  distinct-normal-forms? (depth 24) shows the normal forms differ, otherwise true exactly when
  kernel/definitionally-equal? returns true (a resource-limit answer counts as false). Takes
  ENVIRONMENT, LEFT and RIGHT; extra arguments are ignored. Returns a boolean.

  Example:
    (proof/convertible? env [:sort [:zero]] [:sort [:zero]])
    ;; => true"
  [environment left right & _]   ; = (true? (kernel/definitionally-equal? ...))
  (and (not (distinct-normal-forms? environment left right 24))
       (true? (kernel/definitionally-equal? environment left right))))

(defn rigidly-free?
  "True only when bound `index` survives in the normal form: it occurs at a rigid head or in a part
  of a Pi or of an application with a constant or variable head.
  Takes ENVIRONMENT, EXPRESSION, the de Bruijn INDEX and DEPTH, the recursion bound. Returns a
  boolean; false means \"not shown to occur\", not \"absent\".

  Example:
    (proof/rigidly-free? env [:bound 0] 0 24)
    ;; => true"
  [environment expression index depth]
  (let [view (when (pos? depth) (head-view environment expression))
        [head arguments] (application-spine view)
        free? #(rigidly-free? environment %1 %2 (dec depth))]
    (boolean (case (first head)
               :bound (or (= index (second head)) (some #(free? % index) arguments))
               :pi (or (free? (second head) index) (free? (nth head 2) (inc index)))
               :const (some #(free? % index) arguments)
               false))))

(defn- in-context
  "The kernel's own infer* / check* run directly in a goal's context (which proof states build from
  checked types) instead of re-checking that context for each candidate."
  [operation environment context expression & expected]
  (try (clojure.core/apply operation environment (mapv :goal/type context) expression expected)
       (catch Exception exception   ; a malformed term fails here too (no assert-term! walk)
         {:status :rejected :error (ex-data exception) :message (ex-message exception)})))

(defn check-in-context
  "Kernel check that EXPRESSION has type EXPECTED in a goal's local CONTEXT (a vector of
  {:goal/type type ...} maps, innermost first), trusting the context's types instead of
  re-checking them. The optional universe-parameters argument is ignored. Returns
  {:status :checked :term expression :type expected}, or {:status :rejected :error ex-data
  :message ...} when the kernel rejects the term (a malformed term is rejected the same way).

  Example:
    (proof/check-in-context env [{:goal/type [:sort [:zero]]}] [:bound 0] [:sort [:zero]])
    ;; => {:status :checked :term [:bound 0] :type [:sort [:zero]]}"
  ([environment context expression expected] (check-in-context environment context expression expected #{}))
  ([environment context expression expected _universe-parameters]
   (in-context #(do (#'kernel/check* %1 %2 %3 %4) {:status :checked :term %3 :type %4})
               environment context expression expected)))

(defn infer-in-context
  "Kernel type inference for EXPRESSION in a goal's local CONTEXT (a vector of {:goal/type ...}
  maps, innermost first, trusted as in check-in-context), memoized per environment. The fourth
  argument (universe parameters) is ignored. Returns {:status :checked :type type}, or
  {:status :rejected :error ...}: an application whose parts fail, whose function type is no Pi
  or whose argument type certainly differs from the domain is rejected early with :error
  {:error/category :proof/certain-type-mismatch}; other kernel errors carry the kernel's ex-data
  and a :message.

  Example:
    (proof/infer-in-context env [{:goal/type [:sort [:zero]]}] [:bound 0] #{})
    ;; => {:status :checked :type [:sort [:zero]]}"
  [environment context expression _universe-parameters]
  (memoized
   ::infer environment [(mapv :goal/type context) expression]
   ;; an application the kernel must reject (a part fails, the function's type is no Pi, or the
   ;; argument's type is certainly not its domain) is rejected without normalizing anything
   (fn [] (let [part (fn [e] (:type (infer-in-context environment context e nil)))
                [function argument] (when (= :app (first expression)) (map part (rest expression)))
                view (when function (memoized ::view environment function (fn [] (rigid-view environment function))))]
      (if (and (= :app (first expression))
               (or (nil? function) (nil? argument)
                   (and view (or (not= :pi (first view)) (distinct-normal-forms? environment (second view) argument 24)))))
        {:status :rejected :error {:error/category :proof/certain-type-mismatch}}
        (in-context #(hash-map :status :checked :type (#'kernel/infer* %1 %2 %3)) environment context expression))))))

(defn session-id
  "The content id (a \"sha256:...\" string) that identifies a proof session: a hash of the
  environment's id, the root TARGET, the types of the root CONTEXT (a vector of {:goal/type ...}
  maps) and the sorted UNIVERSES names. proof/start stores it as :proof/session-id and
  session/validate-state recomputes it to detect a state moved to a different problem.

  Example:
    (= (proof/session-id env target [] []) (get-in (proof/start env target) [:state :proof/session-id]))
    ;; => true"
  [environment target context universes]
  (canonical/content-id
   {:environment (environment/environment-id environment)
    :target target
    :context (mapv :goal/type context)
    :universes (vec (sort-by str universes))}))

(defn start
  "Starts a proof of TARGET (a core term that must be a type, such as a proposition) in
  ENVIRONMENT. A proof state is an immutable map holding the environment, the open goals (each a
  target type in a local context of named hypotheses; the first goal is the focused one) and a
  partial proof term with a hole for every open goal; tactics (tactic/run) and search
  (search/prove) take a state and return new ones. OPTIONS: :context, a vector of hypothesis
  types, innermost first (the first is [:bound 0]); :names, their names (default h0, h1, ...);
  :universes, the universe parameter names TARGET may use (e.g. ['u]).
  Returns {:status :ready :state state} with the single goal \"g-0\", or {:status :rejected
  :error {:error/category :proof/invalid-target :cause kernel-result}} when TARGET does not
  type-check or is not a type. The example's target is the proposition \"for every A : Prop,
  A implies A\".

  Example:
    (proof/start env [:pi [:sort [:zero]] [:pi [:bound 0] [:bound 1] :explicit] :explicit])
    ;; => {:status :ready :state {:rainbow/kind :proof-state :proof/goals [{:goal/id \"g-0\" ...}] ...}}"
  ([environment target] (start environment target {}))
  ([environment target {:keys [context names universes]
                        :or {context [] names [] universes []}}]
   (let [context (mapv (fn [index type]
                         {:goal/name (or (nth names index nil)
                                         (symbol (str "h" index)))
                          :goal/type type
                          :goal/mode :explicit})
                       (range)
                       context)
         target-check (if (empty? context)
                        (kernel/infer environment target (set universes))
                        (kernel/infer environment
                                      (close-over-context context target term/pi-term)
                                      (set universes)))
         target-kind (when (= :checked (:status target-check))
                       (:term (kernel/normalize environment (:type target-check))))]
     (if-not (and (= :checked (:status target-check))
                  (= :sort (first target-kind)))
       {:status :rejected
        :error {:error/category :proof/invalid-target
                :cause target-check}}
       (let [root-id (session-id environment target context universes)]
         {:status :ready
          :state {:rainbow/kind :proof-state
                  :proof/schema-version 1
                  :proof/session-id root-id
                  :proof/environment environment
                  :proof/root-goal target
                  :proof/root-context context
                  :proof/universes (set universes)
                  :proof/goals [{:goal/id "g-0"
                                 :goal/context context
                                 :goal/target target
                                 :goal/path []}]
                  :proof/partial-term (hole "g-0")
                  :proof/next-id 1
                  :proof/history []
                  :proof/attempted #{}
                  :proof/metrics {:kernel-checks 1 :branches 0}}})))))

(defn current-goal
  "The focused goal of STATE (the one tactics act on): the first of :proof/goals, a map
  {:goal/id \"g-N\" :goal/context [local ...] :goal/target term :goal/path [...]}, where each local
  is {:goal/name sym :goal/type term :goal/mode mode}, innermost first. Returns nil when no goal
  is open.

  Example:
    (proof/current-goal (:state (proof/start env target)))
    ;; => {:goal/id \"g-0\" :goal/context [] :goal/target target :goal/path []}"
  [state]
  (first (:proof/goals state)))

(defn fresh-goal-id
  "The id the next new goal of STATE will get: \"g-\" followed by :proof/next-id. It does not
  change STATE (proof/progress advances the counter).

  Example:
    (proof/fresh-goal-id (:state (proof/start env target)))
    ;; => \"g-1\""
  [state]
  (str "g-" (:proof/next-id state)))

(defn fail-result
  "Builds the standard tactic failure result {:status :failure :state state :failure
  {:failure/category category :failure/tactic tactic :failure/detail detail}}. STATE is the
  unchanged input state, so a failed tactic never loses work.

  Example:
    (proof/fail-result state :exact :tactic/type-mismatch {:term [:bound 0]})
    ;; => {:status :failure :state state :failure {:failure/category :tactic/type-mismatch :failure/tactic :exact :failure/detail {:term [:bound 0]}}}"
  [state tactic category detail]
  {:status :failure
   :state state
   :failure {:failure/category category
             :failure/tactic tactic
             :failure/detail detail}})

(defn progress
  "Replaces the focused goal and either returns a new state or kernel-checks a terminal term.
  REPLACEMENT fills the focused goal's hole and may hold holes for NEW-GOALS, which go in front
  of the remaining goals; EVENT (a map with :event/tactic) is appended to :proof/history.
  While goals remain, returns {:status :progress :state ... :goals ... :event ...}. When none
  remain, the term is closed over the root context and kernel-checked against the root target:
  {:status :proved :proof {:rainbow/kind :checked-proof :proof/term ... :proof/type ...
  :proof/environment-id ... :proof/axioms ... :proof/history ...} :state ... :kernel ... :event ...},
  or a failure on the original state with :proof/orphan-hole or :proof/kernel-rejected-terminal.
  In the example, state is the fresh proof/start state for the target
  [:pi [:sort [:zero]] [:pi [:bound 0] [:bound 1] :explicit] :explicit].

  Example:
    (proof/progress state [:lam [:sort [:zero]] [:lam [:bound 0] [:bound 0] :explicit] :explicit] [] {:event/tactic :exact})
    ;; => {:status :proved :proof {:rainbow/kind :checked-proof ...} ...}"
  [state replacement new-goals event]
  (let [focused (current-goal state)
        updated (-> state
                    (assoc :proof/partial-term
                           (replace-hole (:proof/partial-term state)
                                         (:goal/id focused)
                                         replacement))
                    (assoc :proof/goals
                           (into (vec new-goals) (rest (:proof/goals state))))
                    (update :proof/next-id + (count new-goals))
                    (update :proof/history conj event)
                    (update-in [:proof/metrics :kernel-checks] (fnil inc 0)))]
    (if (seq (:proof/goals updated))
      {:status :progress :state updated :goals (:proof/goals updated) :event event}
      (if (contains-holes? (:proof/partial-term updated))
        (fail-result state (:event/tactic event) :proof/orphan-hole
                     {:partial-term (:proof/partial-term updated)})
        (let [environment (:proof/environment state)
              proof-term (:proof/partial-term updated)
              expected (close-over-context (:proof/root-context state)
                                           (:proof/root-goal state)
                                           term/pi-term)
              closed-proof (close-over-context (:proof/root-context state)
                                               proof-term
                                               term/lambda-term)
              checked (kernel/check environment closed-proof expected
                                    (:proof/universes state))]
          (if (= :checked (:status checked))
            {:status :proved
             :proof {:rainbow/kind :checked-proof
                     :proof/term closed-proof
                     :proof/type expected
                     :proof/environment-id (environment/environment-id environment)
                     :proof/axioms (term-axioms environment closed-proof)
                     :proof/history (:proof/history updated)}
             :state updated
             :kernel checked
             :event event}
            (fail-result state (:event/tactic event) :proof/kernel-rejected-terminal
                         {:kernel checked})))))))
