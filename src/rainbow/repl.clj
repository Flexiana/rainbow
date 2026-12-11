(ns rainbow.repl
  "REPL-first operations over the same immutable proof functions used by search."
  (:refer-clojure :exclude [type])
  (:require [clojure.set :as set]
            [clojure.string :as string]
            [rainbow.elaborate :as elaborate]
            [rainbow.kernel :as kernel]
            [rainbow.proof :as proof]
            [rainbow.search :as search]
            [rainbow.session :as session]
            [rainbow.tactic :as tactic]))

(defn goal
  "REPL entry point: starts a proof of the core-term TARGET in ENVIRONMENT; the same as
  proof/start (OPTIONS :context, :names, :universes). A proof state is an immutable map of open
  goals (each a target type in a local context) plus a partial proof term. Returns
  {:status :ready :state state}, or {:status :rejected :error {:error/category
  :proof/invalid-target ...}} when TARGET is not a type.

  Example:
    (repl/goal env [:pi [:sort [:zero]] [:pi [:bound 0] [:bound 1] :explicit] :explicit])
    ;; => {:status :ready :state {:rainbow/kind :proof-state ...}}"
  ([environment target] (proof/start environment target))
  ([environment target options] (proof/start environment target options)))

(defn surface-goal
  "Like repl/goal, but the target is a surface proposition (quoted data such as
  [:forall [['A 'Prop]] [:-> 'A 'A]]) that elaborate/type-expression first turns into a core term.
  Returns proof/start's result ({:status :ready :state ...} or an :proof/invalid-target
  rejection), or the elaboration's {:status :rejected :error ...} when the surface is malformed.

  Example:
    (repl/surface-goal env [:forall [['A 'Prop]] [:-> 'A 'A]])
    ;; => {:status :ready :state {:rainbow/kind :proof-state ...}}"
  ([environment surface] (surface-goal environment surface {}))
  ([environment surface options]
   (let [elaborated (elaborate/type-expression surface)]
     (if (= :elaborated (:status elaborated))
       (proof/start environment (:term elaborated) options)
       elaborated))))

(defn goals
  "The open goals of the proof STATE, focused goal first: a vector of {:goal/id \"g-N\"
  :goal/context [...] :goal/target term :goal/path [...]} maps; empty once nothing is left.

  Example:
    (count (repl/goals (:state (repl/goal env target))))
    ;; => 1"
  [state] (:proof/goals state))
(defn context
  "The local context of STATE's focused goal: a vector of hypotheses {:goal/name sym
  :goal/type term :goal/mode mode}, innermost first (the first one is [:bound 0]); nil when no
  goal is open. In the example, state is the fresh state for
  [:forall [['A 'Prop]] [:-> 'A 'A]].

  Example:
    (repl/context (:state (repl/try! state (tactic/intro 'A))))
    ;; => [{:goal/name A :goal/type [:sort [:zero]] :goal/mode :explicit}]"
  [state] (:goal/context (proof/current-goal state)))
(defn proof-state
  "The proof state inside a result map (its :state), or RESULT-OR-STATE itself when it is
  already a state. Use it to chain tactic or search results. A result without a state, such as
  repl/goal's {:status :rejected ...}, is returned as it is: repl/try! and repl/search! refuse it
  with :repl/not-a-proof-state and pass its cause on.

  Example:
    (= (:state result) (repl/proof-state result))
    ;; => true"
  [result-or-state] (or (:state result-or-state) result-or-state))

(defn- proof-state-value? [value]
  (and (map? value) (= :proof-state (:rainbow/kind value))))

(defn- not-a-proof-state
  "The refusal of OPERATION (repl/try! or repl/search!) for VALUE, which is not a proof state:
  {:status :rejected :error {:error/category :repl/not-a-proof-state :operation ... :given ...
  :cause <VALUE's :error, for a rejection>} :message ...}."
  [operation value]
  (let [given (if (nil? value)
                "nil"
                (let [text (binding [*print-length* 6 *print-level* 2] (pr-str value))
                      text (if (> (count text) 80) (str (subs text 0 80) "...") text)]
                  (if (map? value) text (str text " (a " (.getName ^Class (class value)) ")"))))
        rejection? (and (map? value) (= :rejected (:status value)) (map? (:error value)))
        category (get-in value [:error :error/category])
        cause-message (when rejection?
                        (or (:message value)
                            (get-in value [:error :cause :message])
                            (get-in value [:error :message])))
        message
        (cond
          rejection?
          (str operation " was given a rejection " (pr-str category) ", not a proof state"
               (when cause-message (str ": " cause-message))
               (if (= :proof/invalid-target category)
                 (str ". repl/goal refused the target, so there is no goal to work on. repl/goal takes a core"
                      " term that is a type: elaborate surface data such as [:forall ...] with"
                      " elaborate/core-expression (or start with repl/surface-goal)")
                 ". Fix what the rejection names, then start again from (repl/proof-state (repl/goal env target))"))

          (and (map? value) (contains? value :status))
          (str operation " was given a result map {:status " (pr-str (:status value)) " ...}, not a proof state;"
               " pass its state: (repl/proof-state result)")

          :else
          (str operation " was given " given ", not a proof state; pass a state such as"
               " (repl/proof-state (repl/goal env target)) or (repl/proof-state (repl/try! state tactic))"))]
    {:status :rejected
     :error (cond-> {:error/category :repl/not-a-proof-state :operation (symbol operation) :given given}
              rejection? (assoc :cause (:error value)))
     :message message}))

(defn try!
  "Runs one TACTIC (a tactic/... value) on the proof STATE; the same as tactic/run. STATE is
  never changed. Returns {:status :progress :state ...}, {:status :proved :proof ...} or
  {:status :failure :state state :failure ...}. A STATE that is not a proof state (nil, a result
  map, repl/goal's rejection) is refused, without running the tactic, with {:status :rejected
  :error {:error/category :repl/not-a-proof-state ...} :message ...}; for a rejection the message
  passes its cause on. In the example, state is the fresh state for
  [:forall [['A 'Prop]] [:-> 'A 'A]].

  Example:
    (:status (repl/try! state (tactic/intro 'A)))
    ;; => :progress"
  [state tactic]
  (if (proof-state-value? state)
    (tactic/run state tactic)
    (not-a-proof-state "repl/try!" state)))

(defn search!
  "Runs proof search (search/prove) from STATE. BUDGET is a map merged over the default budget
  (:states 1000, :depth 32, :wall-ms 10000, ...); {} keeps the defaults. Returns a kernel-checked
  {:status :proved :proof ... :attempts ... :telemetry ...}, or {:status :blocked :reason ...
  :remaining [...] :dominant-failures [...] :attempts [...] :telemetry ...} when it stops without
  a proof. A STATE that is not a proof state is refused, without searching, as by repl/try!:
  {:status :rejected :error {:error/category :repl/not-a-proof-state ...} :message ...}. In the
  example, state is the fresh state for the unprovable
  [:forall [['A 'Prop] ['B 'Prop]] [:-> 'A 'B]].

  Example:
    (:status (repl/search! state {}))
    ;; => :blocked"
  [state budget]
  (if (proof-state-value? state)
    (search/prove state budget)
    (not-a-proof-state "repl/search!" state)))
(defn why
  "Why a tactic failed: the :failure map of RESULT, {:failure/category ... :failure/tactic ...
  :failure/detail ... :failure/message ...} (the message, added by tactic/run, names the focused
  goal by alias), or nil when RESULT is not a failure. In the example, state is a fresh state with
  an empty context, so [:bound 0] does not check.

  Example:
    (repl/why (repl/try! state (tactic/exact [:bound 0])))
    ;; => {:failure/category :tactic/type-mismatch :failure/tactic :exact ...}"
  [result] (:failure result))
(defn checkpoint
  "Saves the proof STATE under LABEL so it can be restored later; the same as
  session/checkpoint. Returns {:rainbow/kind :proof-checkpoint :checkpoint/label label
  :checkpoint/state state ...}.

  Example:
    (repl/checkpoint state :after-intros)
    ;; => {:rainbow/kind :proof-checkpoint :checkpoint/label :after-intros ...}"
  [state label] (session/checkpoint state label))
(defn restore
  "The proof state saved in CHECKPOINT (a repl/checkpoint result); the same as session/restore.

  Example:
    (= state (repl/restore (repl/checkpoint state :after-intros)))
    ;; => true"
  [checkpoint] (session/restore checkpoint))

(defn diff-attempts
  "Compares the attempt ids that two proof states have recorded as tried (:proof/attempted, which
  search fills in). Returns {:only-left #{...} :only-right #{...}}: the ids only LEFT has and the
  ids only RIGHT has.

  Example:
    (repl/diff-attempts state state)
    ;; => {:only-left #{} :only-right #{}}"
  [left right]
  {:only-left (set/difference (:proof/attempted left) (:proof/attempted right))
   :only-right (set/difference (:proof/attempted right) (:proof/attempted left))})

(def ^:private step-forms
  "The program steps run-program knows, in the order its docstring lists them."
  ["[:intro name]" "[:exact term]" "[:apply term]" "[:assumption]" "[:refine term types]"
   "[:rewrite equation options?]" "[:simplify lemmas? options?]" "[:calc steps]" "[:induction target]"
   "[:search budget?]"])

(def ^:private step-heads
  #{:intro :exact :apply :assumption :refine :rewrite :simplify :calc :induction :search})

(defn- compile-step [step]
  (case (first step)
    :intro (tactic/intro (second step))
    :exact (tactic/exact (second step))
    :apply (tactic/apply (second step))
    :assumption (tactic/assumption)
    :refine (tactic/refine (second step) (nth step 2))
    :rewrite (tactic/rewrite (second step) (or (nth step 2 nil) {}))
    :simplify (tactic/simplify (or (second step) []) (or (nth step 2 nil) {}))
    :calc (tactic/calc (second step))
    :induction (tactic/induction (second step))))

(defn- unsupported-step
  "The rejection for STEP, the INDEX-th step of a program, which is not a known step."
  [step index]
  {:status :rejected
   :error {:error/category :repl/unsupported-step :step step :index index}
   :message (str "Program step " index " is " (pr-str step) ", which is not a tactic program step. "
                 (if (and (sequential? step) (keyword? (first step)))
                   (str "There is no " (pr-str (first step)) " step. ")
                   "A step is a vector whose first element names it. ")
                 "The steps are " (string/join ", " step-forms) ".")})

(defn run-program
  "Runs a tactic program, given as data, from STARTED (a result such as repl/goal's
  {:status :ready :state ...}). Each step is [:intro name], [:exact term], [:apply term],
  [:assumption], [:refine term types], [:rewrite equation options?], [:simplify lemmas? options?],
  [:calc steps], [:induction target] or [:search budget?]. Steps run while the status is :ready or
  :progress; returns the last result (e.g. {:status :proved ...}) or the first other result,
  such as a failure. An unknown step that is reached (any value that is not one of these vectors)
  is refused with {:status :rejected :error {:error/category :repl/unsupported-step :step step
  :index i} :message ...}, the message listing the steps.

  Example:
    (:status (repl/run-program (repl/surface-goal env [:forall [['A 'Prop]] [:-> 'A 'A]]) [[:intro 'A] [:intro 'x] [:assumption]]))
    ;; => :proved"
  [started steps]
  (loop [result started
         remaining (seq steps)
         index 0]
    (if-not remaining
      result
      (let [step (first remaining)]
        (cond
          (not (contains? #{:ready :progress} (:status result)))
          result

          (not (and (sequential? step) (contains? step-heads (first step))))
          (unsupported-step step index)

          (= :search (first step))
          (recur (search/prove (:state result) (or (second step) {})) (next remaining) (inc index))

          :else
          (recur (tactic/run (:state result) (compile-step step)) (next remaining) (inc index)))))))

(defn declare-theorem
  "Elaborates quoted surface data and interprets a quoted proof program without host evaluation.
  The deftheorem macro expands to this. Takes ENVIRONMENT, the theorem's ALIAS symbol, OPTIONS
  ({:universes [...]}), the surface proposition SURFACE and PROOF-FORM, either [:core term]
  (checked directly by the kernel) or [:by steps] (run with repl/run-program). Returns
  kernel/add-declaration's result for an opaque theorem, {:status :accepted :environment ...
  :declaration ...} on success; otherwise the elaboration rejection, the kernel or proof result
  that was not :proved (for an unknown step in [:by steps], run-program's {:status :rejected
  :error {:error/category :repl/unsupported-step ...} :message ...}), or {:status :rejected :error
  {:error/category :repl/unsupported-proof-form ...}}.

  Example:
    (:status (repl/declare-theorem env 'my-identity {:universes []} [:forall [['A 'Prop]] [:-> 'A 'A]] [:by [[:intro 'A] [:intro 'x] [:assumption]]]))
    ;; => :accepted"
  [environment alias options surface proof-form]
  (let [elaborated (elaborate/type-expression surface)]
    (if-not (= :elaborated (:status elaborated))
      elaborated
      (let [target (:term elaborated)
            universes (vec (:universes options))
            proof-result
            (case (first proof-form)
              :core (let [checked (kernel/check environment (second proof-form)
                                                target (set universes))]
                      (if (= :checked (:status checked))
                        {:status :proved
                         :proof {:proof/term (second proof-form)
                                 :proof/type target}
                         :kernel checked}
                        checked))
              :by (run-program (proof/start environment target {:universes universes})
                               (second proof-form))
              {:status :rejected
               :error {:error/category :repl/unsupported-proof-form
                       :proof-form proof-form}})]
        (if-not (= :proved (:status proof-result))
          proof-result
          (kernel/add-declaration
           environment
           {:rainbow/kind :theorem
            :rainbow/aliases #{alias}
            :rainbow/universes universes
            :rainbow/type target
            :rainbow/value (get-in proof-result [:proof :proof/term])
            :rainbow/transparency :opaque
            :rainbow/dependencies #{}
            :rainbow/provenance {:origin :native :producer :repl-tactic-program}
            :rainbow/schema-version 1}))))))
