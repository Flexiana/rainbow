(ns rainbow.tactic
  "Untrusted proof-state transformations. Success is always reconstructed by the kernel."
  (:refer-clojure :exclude [apply repeat])
  (:require [clojure.string :as string]
            [rainbow.environment :as environment]
            [rainbow.proof :as proof]
            [rainbow.render :as render]
            [rainbow.term :as term]))

(defn- no-goal [state tactic]
  (proof/fail-result state tactic :tactic/no-goal {}))

(defn- focused [state tactic operation]
  (if-let [goal (proof/current-goal state)]
    (operation goal)
    (no-goal state tactic)))

(defn exact
  "Tactic: close the focused goal with the core term EXPRESSION when the kernel checks it against
  the goal's target in the goal's context. Returns a function of a proof state. That function
  returns {:status :progress :state ... :goals ... :event {:event/tactic :exact ...}} when other
  goals remain, {:status :proved :proof ... :state ... :kernel ...} when this was the last goal
  (after the terminal kernel check), or {:status :failure :state state :failure ...} with
  :failure/category :tactic/type-mismatch (detail {:term expression :kernel verdict}), or
  :tactic/no-goal when the state has no goal.

  Example (state: the polymorphic identity Pi (A : Sort u), A -> A after two intros):
    (tactic/run state (tactic/exact [:bound 0]))
    ;; => {:status :proved :proof {...} ...}"
  [expression]
  (fn [state]
    (focused
     state :exact
     (fn [goal]
       (let [checked (proof/check-in-context (:proof/environment state)
                                             (:goal/context goal)
                                             expression
                                             (:goal/target goal)
                                             (:proof/universes state))]
         (if (= :checked (:status checked))
           (proof/progress state expression []
                           {:event/tactic :exact :event/term expression})
           (proof/fail-result state :exact :tactic/type-mismatch
                              {:term expression :kernel checked})))))))

(defn- introduce [state goal [_ domain body mode] name event]
  (let [id (proof/fresh-goal-id state)
        local {:goal/name (or name (symbol (str "h" (:proof/next-id state))))
               :goal/type domain
               :goal/mode mode}]
    (proof/progress state [:lam domain (proof/hole id) mode]
                    [{:goal/id id
                      :goal/context (into [local] (:goal/context goal))
                      :goal/target body
                      :goal/path (conj (:goal/path goal) 0)}]
                    (merge {:event/tactic :intro :event/name (:goal/name local)} event))))

(defn intro
  "Tactic: introduce the outermost Pi binder of the focused goal's target as a local named NAME
  (default: h followed by the state's :proof/next-id, e.g. h1). A target that is not syntactically
  a Pi is normalized first; when its normal form is over the kernel's budget, its whnf is used
  (proof/normal-or-whnf). Returns a function of a proof state; that function returns
  {:status :progress :state ... :goals [new-goal ...] :event {:event/tactic :intro :event/name name}}
  (the new goal \"g-N\" has the binder's body as target and the local prepended to its context),
  or a failure with :tactic/target-not-pi (detail {:target original-target}),
  :tactic/normalization-failed (detail {:role :target :term original-target}: neither form is
  available) or :tactic/no-goal.

  Example (state: a fresh proof/start state whose target is a Pi, goal \"g-0\"):
    (tactic/run state (tactic/intro 'A))
    ;; => {:status :progress :goals [{:goal/id \"g-1\" ...}] ...}"
  ([] (intro nil))
  ([name]
   (fn [state]
     (focused
      state :intro
      (fn [goal]
        (let [raw-target (:goal/target goal)
              target (if (= :pi (first raw-target))
                       raw-target
                       (proof/normal-or-whnf (:proof/environment state) raw-target))]
          (cond
            (nil? target)
            (proof/fail-result state :intro :tactic/normalization-failed
                               {:role :target :term raw-target})

            (not= :pi (first target))
            (proof/fail-result state :intro :tactic/target-not-pi
                               {:target (:goal/target goal)})

            :else (introduce state goal target name nil))))))))

(defn intro-from
  "Introduces a binder from a supplied Pi view of the focused target.

  Search may obtain this view by weak-head unfolding a reducible definition.
  The view must be definitionally equal to the actual goal, and the final proof
  is still reconstructed and checked against the original target.

  Takes PI-TARGET (a [:pi ...] core term) and an optional local NAME. Returns a function of a proof
  state; that function returns the same {:status :progress ...} result as intro (its event also
  carries :event/focused-target), or a failure tagged :failure/tactic :intro with
  :tactic/target-not-pi (PI-TARGET is no Pi), :tactic/focused-target-mismatch (PI-TARGET is not
  convertible with the goal's target) or :tactic/no-goal.

  Example (state: any state with a focused goal):
    (tactic/run state (tactic/intro-from [:sort [:zero]]))
    ;; => {:status :failure :failure {:failure/category :tactic/target-not-pi ...} ...}"
  ([pi-target] (intro-from pi-target nil))
  ([pi-target name]
   (fn [state]
     (focused
      state :intro
      (fn [goal]
        (let [environment (:proof/environment state)
              raw-target (:goal/target goal)]
          (cond
            (not= :pi (first pi-target))
            (proof/fail-result state :intro :tactic/target-not-pi
                               {:target pi-target})

            (not (proof/convertible? environment raw-target pi-target))
            (proof/fail-result state :intro
                               :tactic/focused-target-mismatch
                               {:target raw-target :focused-target pi-target})

            :else
            (introduce state goal pi-target name {:event/focused-target pi-target}))))))))

(defn assumption
  "Tactic: close the focused goal with the innermost local of its context whose type the kernel
  accepts for the target (locals whose normal form certainly differs are skipped without a kernel
  check), via exact. Takes no arguments; returns a function of a proof state. That function returns
  exact's :progress or :proved result, or a failure with :tactic/no-matching-assumption (detail
  {:target ... :context [local types]}) or :tactic/no-goal.

  Example (state: the polymorphic identity Pi (A : Sort u), A -> A after intro 'A and intro 'x):
    (tactic/run state (tactic/assumption))
    ;; => {:status :proved :kernel {:status :checked ...} ...}"
  []
  (fn [state]
    (focused
     state :assumption
     (fn [goal]
       (let [environment (:proof/environment state)
             match (first
                    (keep-indexed
                     (fn [index local]
                       (let [candidate (term/bound index)
                             checked (if (proof/distinct-normal-forms? environment (term/shift (:goal/type local) (inc index))
                                                                       (:goal/target goal) 24)
                                       {:status :rejected}   ; the kernel could only reject it
                                       (proof/check-in-context environment (:goal/context goal) candidate
                                                               (:goal/target goal) (:proof/universes state)))]
                         (when (= :checked (:status checked)) candidate)))
                     (:goal/context goal)))]
         (if match
           ((exact match) state)
           (proof/fail-result state :assumption :tactic/no-matching-assumption
                              {:target (:goal/target goal)
                               :context (mapv :goal/type (:goal/context goal))})))))))

(def application-spine proof/application-spine)

(defn- apply-arguments [function arguments]
  (reduce term/application function arguments))

(defn beta-head
  "Reduces the head of the core term EXPRESSION: substitutes every head let (zeta) and every beta
  redex whose function reduces to a lambda, until the head is neither. Arguments are left as they
  are; no definition is unfolded. Returns the reduced term (EXPRESSION itself when nothing reduces).

  Example:
    (tactic/beta-head [:app [:lam [:sort [:zero]] [:bound 0] :explicit] [:bound 3]])
    ;; => [:bound 3]"
  [expression]
  (loop [current expression]
    (case (first current)
      :let (recur (term/instantiate (nth current 3) (nth current 2)))
      :app (let [function (beta-head (second current))]
             (if (= :lam (first function))
               (recur (term/instantiate (nth function 2) (nth current 2)))
               [:app function (nth current 2)]))
      current)))

(defn unfold-head
  "Beta and reducible-definition unfolding at the head (at most 16 steps), stopping at a head
  constant in `protected`. Untrusted focusing; the kernel still checks every term.

  Only a :definition with a value and :reducible or :semireducible transparency is unfolded.
  Takes an environment, a core term and a set of protected declaration ids; returns the resulting
  core term (EXPRESSION after beta-head when nothing unfolds).

  Example (env: any environment; no constant head, so only beta applies):
    (tactic/unfold-head env [:app [:lam [:sort [:zero]] [:bound 0] :explicit] [:bound 2]] #{})
    ;; => [:bound 2]"
  [environment expression protected]
  (loop [current (beta-head expression) remaining 16]
    (let [[head arguments] (application-spine current)
          declaration (when (= :const (first head)) (environment/declaration environment (second head)))]
      (if (and (pos? remaining) declaration (not (contains? protected (second head)))
               (= :definition (:rainbow/kind declaration)) (:rainbow/value declaration)
               (contains? #{:reducible :semireducible} (:rainbow/transparency declaration)))
        (let [unfolded (beta-head (apply-arguments (term/instantiate-universes
                                                    (:rainbow/value declaration)
                                                    (zipmap (:rainbow/universes declaration) (nth head 2)))
                                                   arguments))]
          (if (= current unfolded) current (recur unfolded (dec remaining))))
        current))))

(defn- quick-application-failure
  "The failure apply's normalizing plan would reach for `type` against `target`, or nil if unknown:
  no Pi suffix down to a non-Pi (conclusion mismatch) or a dependent Pi equals the target."
  [environment type target]
  (loop [current type]
    (when (proof/distinct-normal-forms? environment current target 24)
      (let [view (proof/rigid-view environment current)
            body (when (= :pi (first view)) (try (term/shift (nth view 2) -1) (catch clojure.lang.ExceptionInfo _ nil)))]
        (cond (not= :pi (first view)) :tactic/conclusion-mismatch
              body (recur body)
              (proof/rigidly-free? environment (nth view 2) 0 32) :tactic/dependent-apply-unsupported)))))

(defn- equality-view
  "[Eq-head [carrier left right]] of an equality type seen through beta, reducible definitions
  and Eq's own Leibniz body, Pi (P : A -> Prop), P x -> P y (what normalizing Eq A x y gives)."
  [environment context universes type equality-id]
  (let [type (unfold-head environment type #{equality-id})
        [head arguments] (application-spine type)
        [_ motive body] type
        [_ premise conclusion] body]
    (if (and (= :const (first head)) (= equality-id (second head)) (= 3 (count arguments)))
      [head arguments]
      (when (and (= :pi (first type)) (= :pi (first motive) (first body))
                 (= [:sort [:zero]] (nth motive 2)) (= :app (first premise) (first conclusion))
                 (= [:bound 0] (second premise)) (= [:bound 1] (second conclusion)))
        (let [sort (:type (proof/infer-in-context environment context (second motive) universes))]
          (try (when (= :sort (first sort))
                 [[:const equality-id [(second sort)]]
                  [(second motive) (term/shift (nth premise 2) -1) (term/shift (nth conclusion 2) -2)]])
               (catch clojure.lang.ExceptionInfo _ nil)))))))

(defn reflexivity
  "Tactic: close a focused goal Eq A l r (seen through beta-head only) whose sides are
  definitionally equal, by exact with equality/reflexive A l. Takes no arguments; returns a
  function of a proof state. That function returns exact's :progress or :proved result, or a
  failure with :tactic/target-not-equality (also when the environment lacks equality/Eq or
  equality/reflexive), :tactic/sides-not-definitionally-equal (detail {:left :right}) or
  :tactic/no-goal.

  Example (state: Pi (A : Sort u) (x : A), Eq A x x after two intros):
    (tactic/run state (tactic/reflexivity))
    ;; => {:status :proved :kernel {:status :checked ...} ...}"
  []
  (fn [state]
    (focused
     state :reflexivity
     (fn [goal]
       (let [environment (:proof/environment state)
             equality-id (environment/resolve-id environment 'equality/Eq)
             reflexivity-id (environment/resolve-id environment 'equality/reflexive)
             [head arguments] (application-spine (beta-head (:goal/target goal)))]
         (if-not (and equality-id reflexivity-id
                      (= :const (first head))
                      (= equality-id (second head))
                      (= 3 (count arguments)))
           (proof/fail-result state :reflexivity :tactic/target-not-equality
                              {:target (:goal/target goal)})
           (let [[carrier left right] arguments]
             (if-not (proof/convertible? environment left right carrier)
               (proof/fail-result state :reflexivity :tactic/sides-not-definitionally-equal
                                  {:left left :right right})
               ((exact (-> [:const reflexivity-id (nth head 2)]
                           (term/application carrier)
                           (term/application left)))
                state)))))))))

(defn- replace-subterm
  "Capture-avoiding syntactic replacement of free occurrences."
  [expression from to]
  (letfn [(walk [node depth]
            (let [needle (term/shift from depth)
                  replacement (term/shift to depth)]
              (if (= node needle)
                [replacement 1]
                (case (first node)
                  (:sort :bound :const :nat) [node 0]
                  :app (let [[function function-count] (walk (second node) depth)
                             [argument argument-count] (walk (nth node 2) depth)]
                         [[:app function argument] (+ function-count argument-count)])
                  :lam (let [[domain domain-count] (walk (second node) depth)
                             [body body-count] (walk (nth node 2) (inc depth))]
                         [[:lam domain body (nth node 3)] (+ domain-count body-count)])
                  :pi (let [[domain domain-count] (walk (second node) depth)
                            [body body-count] (walk (nth node 2) (inc depth))]
                        [[:pi domain body (nth node 3)] (+ domain-count body-count)])
                  :let (let [[type type-count] (walk (second node) depth)
                             [value value-count] (walk (nth node 2) depth)
                             [body body-count] (walk (nth node 3) (inc depth))]
                         [[:let type value body]
                          (+ type-count value-count body-count)])))))]
    (walk expression 0)))

(defn rewrite
  "Rewrites the goal with h : Eq A l r (Leibniz equality: h P : P l -> P r). :forward, the
  default, replaces occurrences of r in the goal by l (goal P r becomes P l); :backward replaces
  l by r (the goal-side reading of Lean's rw [h]). A failure for want of an occurrence reports
  whether the other direction has one.

  Takes the equality proof term and an optional {:direction :forward|:backward}. Returns a function
  of a proof state; that function returns {:status :progress ...} with one new goal (the rewritten
  target; event keys :event/equality :event/direction :event/occurrences), or a failure with
  :tactic/invalid-rewrite-direction, :tactic/not-equality-proof, :tactic/no-rewrite-occurrence
  (detail carries :other-direction-occurs?), :tactic/normalization-failed (detail {:role
  :carrier|:left|:right|:target :term t}: that term's normal form, which rewrite matches on, is over
  the kernel's budget), :tactic/motive-construction-failed or :tactic/no-goal.

  Example (state: equality/substitution after six intros, h : Eq A x y at [:bound 2]):
    (tactic/run state (tactic/rewrite [:bound 2]))
    ;; => {:status :progress ...}"
  ([equality-proof] (rewrite equality-proof {:direction :forward}))
  ([equality-proof {:keys [direction] :or {direction :forward}}]
   (fn [state]
     (focused
      state :rewrite
      (fn [goal]
        (let [environment (:proof/environment state)
              equality-id (environment/resolve-id environment 'equality/Eq)
              symmetric-id (environment/resolve-id environment 'equality/symmetric)
              inferred (proof/infer-in-context environment (:goal/context goal)
                                               equality-proof (:proof/universes state))
              [head arguments] (when (= :checked (:status inferred))
                                 (equality-view environment (:goal/context goal) (:proof/universes state)
                                                (:type inferred) equality-id))
              ;; carrier, left and right in normal form, once the term is known to prove an equation
              normals (delay (mapv #(proof/normal environment %) arguments))]
          (cond
            (not (contains? #{:forward :backward} direction))
            (proof/fail-result state :rewrite :tactic/invalid-rewrite-direction
                               {:direction direction})

            (not (and equality-id (= :checked (:status inferred))
                      (= :const (first head)) (= equality-id (second head))
                      (= 3 (count arguments))))
            (proof/fail-result state :rewrite :tactic/not-equality-proof
                               {:term equality-proof :inferred inferred})

            (some nil? @normals)
            (let [index (first (keep-indexed (fn [index value] (when (nil? value) index)) @normals))]
              (proof/fail-result state :rewrite :tactic/normalization-failed
                                 {:role (nth [:carrier :left :right] index) :term (nth arguments index)}))

            :else
            (let [[carrier left right] @normals
                  backward? (= :backward direction)
                  evidence (if backward?
                             (-> [:const symmetric-id (nth head 2)]
                                 (term/application carrier)
                                 (term/application left)
                                 (term/application right)
                                 (term/application equality-proof))
                             equality-proof)
                  from (if backward? left right)
                  to (if backward? right left)
                  initial-target (beta-head (:goal/target goal))
                  [initial-rewrite initial-count] (replace-subterm initial-target from to)
                  [target-head target-arguments] (application-spine initial-target)
                  target-normals
                  (when (and (zero? initial-count)
                             (= :const (first target-head))
                             (= equality-id (second target-head))
                             (= 3 (count target-arguments)))
                    (mapv #(proof/normal environment %) target-arguments))
                  ;; a target side over the budget: its normal form cannot be searched
                  target-stuck (some (fn [[argument value]] (when (nil? value) argument))
                                     (map vector target-arguments target-normals))
                  normalized-target (when (and target-normals (not target-stuck))
                                      (apply-arguments target-head target-normals))
                  working-target (or normalized-target initial-target)
                  [new-target occurrence-count]
                  (if (pos? initial-count)
                    [initial-rewrite initial-count]
                    (replace-subterm working-target from to))]
              (if (zero? occurrence-count)
                (if target-stuck
                  (proof/fail-result state :rewrite :tactic/normalization-failed
                                     {:role :target :term target-stuck})
                  (proof/fail-result state :rewrite :tactic/no-rewrite-occurrence
                                     {:direction direction :from from :target working-target
                                      :other-direction-occurs?
                                      (pos? (second (replace-subterm working-target to from)))}))
                (let [id (proof/fresh-goal-id state)
                      shifted-target (term/shift working-target 1)
                      [motive-body motive-count]
                      (replace-subterm shifted-target (term/shift from 1)
                                       [:bound 0])
                      motive [:lam carrier motive-body :explicit]
                      replacement (-> evidence
                                      (term/application motive)
                                      (term/application (proof/hole id)))
                      next-goal {:goal/id id
                                 :goal/context (:goal/context goal)
                                 :goal/target new-target
                                 :goal/path (conj (:goal/path goal) 0)}]
                  (if (zero? motive-count)
                    (proof/fail-result state :rewrite :tactic/motive-construction-failed
                                       {:from from :target working-target})
                    (proof/progress state replacement [next-goal]
                                    {:event/tactic :rewrite
                                     :event/equality equality-proof
                                     :event/direction direction
                                     :event/occurrences occurrence-count}))))))))))))

(defn- recursor-for-block [environment block-id]
  (some (fn [member-id]
          (let [declaration (environment/declaration environment member-id)]
            (when (= :recursor (:rainbow/kind declaration)) declaration)))
        (:block/member-ids (environment/block environment block-id))))

(defn- peel-independent-domains [environment type count]
  (loop [current type
         remaining count
         domains []]
    (if (zero? remaining)
      {:status :ok :domains domains :result current}
      (let [head (if (= :pi (first current))
                   current
                   (proof/normal-or-whnf environment current))]
        (cond
          (nil? head)
          {:status :normalization-failed :type current :domains domains}

          (not= :pi (first head))
          {:status :rejected :type current :domains domains}

          :else
          (let [body (nth head 2)
                shifted (try
                          (term/shift body -1)
                          (catch clojure.lang.ExceptionInfo _ ::dependent))]
            (if (= ::dependent shifted)
              {:status :dependent :type current :domains domains}
              (recur shifted (dec remaining) (conj domains (second head))))))))))

(defn induction
  "Tactic: case split on EXPRESSION, a term of an inductive type, by applying that type's recursor
  with the motive obtained by abstracting EXPRESSION's occurrences in the focused target. Returns a
  function of a proof state; that function returns {:status :progress ...} with one new goal per
  constructor (paths (conj path index)), event {:event/tactic :induction :event/expression ...
  :event/cases n}, or a failure with :tactic/cannot-infer-induction-expression, :tactic/not-inductive,
  :tactic/goal-not-a-type, :tactic/cannot-build-induction-cases, :tactic/normalization-failed
  (detail {:role :goal-sort|:recursor-type :term t}) or :tactic/no-goal.

  Example (state: Pi (n : Nat), Eq Nat n n after intro 'n):
    (tactic/run state (tactic/induction [:bound 0]))
    ;; => {:status :progress :event {:event/tactic :induction :event/expression [:bound 0] :event/cases 2} ...}"
  [expression]
  (fn [state]
    (focused
     state :induction
     (fn [goal]
       (let [environment (:proof/environment state)
             context (:goal/context goal)
             universes (:proof/universes state)
             expression-type-result (proof/infer-in-context environment context expression universes)
             expression-type (:type expression-type-result)
             [inductive-head parameters] (when (= :checked (:status expression-type-result))
                                           (application-spine expression-type))
             inductive (when (= :const (first inductive-head))
                         (environment/declaration environment (second inductive-head)))
             recursor (when (= :inductive (:rainbow/kind inductive))
                        (recursor-for-block environment (:rainbow/block-id inductive)))
             goal-type-result (proof/infer-in-context environment context
                                                       (:goal/target goal) universes)
             goal-sort (when (= :checked (:status goal-type-result))
                         (proof/normal-or-whnf environment (:type goal-type-result)))]
         (cond
           (not= :checked (:status expression-type-result))
           (proof/fail-result state :induction :tactic/cannot-infer-induction-expression
                              {:expression expression :cause expression-type-result})

           (not= :inductive (:rainbow/kind inductive))
           (proof/fail-result state :induction :tactic/not-inductive
                              {:expression expression :type expression-type})

           (and (= :checked (:status goal-type-result)) (nil? goal-sort))
           (proof/fail-result state :induction :tactic/normalization-failed
                              {:role :goal-sort :term (:type goal-type-result)})

           (not= :sort (first goal-sort))
           (proof/fail-result state :induction :tactic/goal-not-a-type
                              {:target (:goal/target goal) :cause goal-type-result})

           :else
           (let [shifted-target (term/shift (:goal/target goal) 1)
                 [motive-body _occurrences]
                 (replace-subterm shifted-target (term/shift expression 1) [:bound 0])
                 motive [:lam expression-type motive-body :explicit]
                 recursor-levels (conj (nth inductive-head 2) (second goal-sort))
                 recursor-head [:const (:rainbow/id recursor) recursor-levels]
                 prefix (apply-arguments recursor-head (concat parameters [motive]))
                 prefix-type-result (proof/infer-in-context environment context prefix universes)
                 constructor-count (get-in recursor [:rainbow/recursor :constructor-count])
                 peeled (when (= :checked (:status prefix-type-result))
                          (peel-independent-domains environment
                                                    (:type prefix-type-result)
                                                    constructor-count))]
             (cond
               (= :normalization-failed (:status peeled))
               (proof/fail-result state :induction :tactic/normalization-failed
                                  {:role :recursor-type :term (:type peeled)})

               (not= :ok (:status peeled))
               (proof/fail-result state :induction :tactic/cannot-build-induction-cases
                                  {:prefix prefix :cause (or peeled prefix-type-result)})

               :else
               (let [start (:proof/next-id state)
                     ids (mapv #(str "g-" %)
                               (range start (+ start constructor-count)))
                     case-goals (mapv (fn [id target index]
                                        {:goal/id id
                                         :goal/context context
                                         :goal/target target
                                         :goal/path (conj (:goal/path goal) index)})
                                      ids (:domains peeled) (range))
                     replacement (apply-arguments prefix
                                                  (concat (map proof/hole ids) [expression]))]
                 (proof/progress state replacement case-goals
                                 {:event/tactic :induction
                                  :event/expression expression
                                  :event/cases constructor-count}))))))))))

(defn- independent-application-plan [environment type target]
  (loop [current type
         domains []]
    (if (proof/convertible? environment current target)
      {:status :independent :domains domains :result current}
      (let [normalized (proof/normal-or-whnf environment current)]
        (cond
          (nil? normalized)
          {:status :normalization-failed :domains domains :result current}

          (proof/convertible? environment normalized target)
          {:status :independent :domains domains :result normalized}

          (= :pi (first normalized))
          (let [domain (second normalized)
                body (nth normalized 2)
                shifted (try
                          (term/shift body -1)
                          (catch clojure.lang.ExceptionInfo _ ::dependent))]
            (if (= ::dependent shifted)
              {:status :dependent :domains domains :result normalized}
              (recur shifted (conj domains [domain (nth normalized 3)]))))

          :else
          {:status :independent :domains domains :result normalized})))))

(defn- match-binders
  "First-order matching of `pattern`, under `open` binders still to instantiate, against `target`
  in the same scope and under `depth` further binders. Extends `assignment` (outermost binder
  index -> term in the goal's context) or returns nil."
  [pattern target depth open assignment]
  (let [tag (first pattern) index (second pattern)]
    (cond
      (nil? assignment) nil
      (and (= :bound tag) (<= depth index) (< index (+ depth open)))
      (let [value (try (term/shift target (- (+ depth open))) (catch clojure.lang.ExceptionInfo _ nil))
            key (- open 1 (- index depth))]
        (when (and value (= value (get assignment key value))) (assoc assignment key value)))
      (and (#{:app :lam :pi :let} tag) (= tag (first target)))
      (reduce (fn [acc position]
                (if (vector? (nth pattern position))
                  (match-binders (nth pattern position) (nth target position)
                                 (if (and (not= :app tag) (= position (if (= :let tag) 3 2)))
                                   (inc depth) depth)
                                 open acc)
                  (when (= (nth pattern position) (nth target position)) acc)))
              assignment (range 1 (count pattern)))
      :else (when (= pattern target) assignment))))

(defn- dependent-application-plan
  "Instantiates a lemma's binders by matching its conclusion against the target. A binder the
  match leaves open becomes a subgoal when no later binder type and not the conclusion uses it.
  Returns {:arguments (nil = subgoal) :domains :result} or nil."
  [environment type target]
  (let [;; Eq stays folded: matching through its Leibniz body would apply any equation anywhere
        pi-view #(unfold-head environment % #{(environment/resolve-id environment 'equality/Eq)})
        targets [target (pi-view target)]]
    (loop [body type open 0]
      (if-let [assignment (some #(match-binders body (term/shift % open) 0 open {}) targets)]
        (loop [current type index 0 arguments [] domains []]
          (if (= index open)
            {:arguments arguments :domains domains :result current}
            (let [[_ domain inner] (pi-view current)
                  value (get assignment index)]
              (when-let [next (if value
                                (term/instantiate inner value)
                                (try (term/shift inner -1) (catch clojure.lang.ExceptionInfo _ nil)))]
                (recur next (inc index) (conj arguments value)
                       (cond-> domains (nil? value) (conj domain)))))))
        (let [view (pi-view body)]
          (when (= :pi (first view)) (recur (nth view 2) (inc open))))))))

(defn apply
  "Applies a lemma, leaving its premises as subgoals. A lemma with dependent binders is
  instantiated from the goal unless `:independent-only?` (the search's own candidates).

  Takes the lemma term and an optional {:independent-only? bool}. Returns a function of a proof
  state; that function returns {:status :progress ...} (or :proved when no premise is left) with
  one new goal per premise, \"g-N\" ids in premise order, or a failure with :tactic/cannot-infer,
  :tactic/conclusion-mismatch, :tactic/dependent-apply-unsupported, :tactic/normalization-failed
  (detail {:role :lemma-type :term t}: neither the normal form nor the whnf of the lemma's type
  t is available) or :tactic/no-goal.

  Example (state: (A -> B -> C) -> A -> B -> C after six intros, f at [:bound 2]; the result has goals A and B):
    (tactic/run state (tactic/apply [:bound 2]))
    ;; => {:status :progress ...}"
  ([expression] (apply expression {}))
  ([expression {:keys [independent-only?]}]
  (fn [state]
    (focused
     state :apply
     (fn [goal]
       (let [environment (:proof/environment state)
             inferred (proof/infer-in-context environment (:goal/context goal) expression
                                              (:proof/universes state))
             ;; the search's own candidates fail fast where normalizing could only confirm a failure
             quick (when (and independent-only? (= :checked (:status inferred)))
                     (quick-application-failure environment (:type inferred) (:goal/target goal)))]
         (cond
           (not= :checked (:status inferred))
           (proof/fail-result state :apply :tactic/cannot-infer
                              {:term expression :kernel inferred})
           quick (proof/fail-result state :apply quick {:candidate-result (:type inferred) :target (:goal/target goal)})
           :else
           (let [{:keys [status domains result]}
                 (independent-application-plan
                  environment (:type inferred) (:goal/target goal))
                 dependent (when (and (= :dependent status) (not independent-only?))
                             (dependent-application-plan environment (:type inferred)
                                                         (:goal/target goal)))
                 [domains result] (if dependent
                                    [(:domains dependent) (:result dependent)]
                                    [(map first domains) result])]
             (cond
               (= :normalization-failed status)
               (proof/fail-result state :apply :tactic/normalization-failed
                                  {:role :lemma-type :term result})

               (and (= :dependent status) (nil? dependent))
               (proof/fail-result state :apply :tactic/dependent-apply-unsupported
                                  {:type (:type inferred)})

               (not (proof/convertible? environment result (:goal/target goal)))
               (proof/fail-result state :apply :tactic/conclusion-mismatch
                                  {:candidate-result result :target (:goal/target goal)})

               :else
               (let [start (:proof/next-id state)
                     ids (mapv #(str "g-" %) (range start (+ start (count domains))))
                     goals (mapv (fn [id domain index]
                                   {:goal/id id
                                    :goal/context (:goal/context goal)
                                    :goal/target domain
                                    :goal/path (conj (:goal/path goal) index)})
                                 ids domains (range))
                     replacement (first (reduce (fn [[function ids] argument]
                                                  (if argument
                                                    [[:app function argument] ids]
                                                    [[:app function (proof/hole (first ids))] (rest ids)]))
                                                [expression ids]
                                                (or (:arguments dependent) (clojure.core/repeat (count ids) nil))))]
                 (proof/progress state replacement goals
                                 {:event/tactic :apply
                                  :event/term expression
                                  :event/subgoals (count goals)})))))))))))

(defn- replace-markers [template ids]
  (cond
    (and (vector? template)
         (= :hole (first template))
         (= 2 (count template))
         (integer? (second template)))
    (if-let [id (nth ids (second template) nil)]
      (proof/hole id)
      (throw (ex-info "Refine template names a missing subgoal"
                      {:error/category :tactic/refine-hole-index
                       :index (second template)
                       :subgoals (count ids)})))

    (vector? template) (mapv #(replace-markers % ids) template)
    :else template))

(defn refine
  "Refines the focused hole with an explicit partial core term.
  Template holes are [:hole 0], [:hole 1], ... and targets are explicit core types.

  [:hole i] becomes the new goal for (nth targets i). Nothing checks the template against the goal
  here; only the terminal kernel check does. Returns a function of a proof state; that function
  returns {:status :progress ...} with one new goal per target, or a failure with
  :tactic/refine-hole-index (a hole index without a target) or :tactic/no-goal.

  Example (state: (A -> B) -> A -> B after four intros, f at [:bound 1], a-type = A; the result has goal A):
    (tactic/run state (tactic/refine [:app [:bound 1] [:hole 0]] [a-type]))
    ;; => {:status :progress ...}"
  [template targets]
  (fn [state]
    (focused
     state :refine
     (fn [goal]
       (try
         (let [start (:proof/next-id state)
               ids (mapv #(str "g-" %) (range start (+ start (count targets))))
               replacement (replace-markers template ids)
               goals (mapv (fn [id target index]
                             {:goal/id id
                              :goal/context (:goal/context goal)
                              :goal/target target
                              :goal/path (conj (:goal/path goal) index)})
                           ids targets (range))]
           (proof/progress state replacement goals
                           {:event/tactic :refine
                            :event/template template
                            :event/subgoals (count goals)}))
         (catch clojure.lang.ExceptionInfo exception
           (proof/fail-result state :refine
                              (:error/category (ex-data exception))
                              (ex-data exception))))))))

(def ^:private failure-reasons
  {:tactic/no-goal "there is no open goal"
   :tactic/not-a-tactic "a tactic is a function of a proof state, built by a constructor such as (tactic/intro)"
   :tactic/type-mismatch "the term does not have the goal's type"
   :tactic/target-not-pi "the goal is not a ∀ or →, so there is no binder to introduce"
   :tactic/focused-target-mismatch "the supplied Pi view is not definitionally equal to the goal"
   :tactic/no-matching-assumption "no hypothesis in the context has the goal's type"
   :tactic/target-not-equality "the goal is not an equation equality/Eq A x y"
   :tactic/sides-not-definitionally-equal "the two sides of the equation are not definitionally equal"
   :tactic/invalid-rewrite-direction "the direction must be :forward or :backward"
   :tactic/not-equality-proof "the term given to rewrite does not prove an equation"
   :tactic/no-rewrite-occurrence "the side to replace does not occur in the goal"
   :tactic/motive-construction-failed "no rewrite motive could be built from the goal"
   :tactic/cannot-infer-induction-expression "the kernel could not infer the type of the induction expression"
   :tactic/not-inductive "the expression's type is not an inductive type"
   :tactic/goal-not-a-type "the goal is not a type"
   :tactic/cannot-build-induction-cases "the induction cases could not be built from the recursor"
   :tactic/cannot-infer "the kernel could not infer the type of the term"
   :tactic/conclusion-mismatch "the lemma's conclusion does not match the goal"
   :tactic/normalization-failed (str "the normal form of the term in :failure/detail :term is over the kernel's budget"
                                     " (reduction steps, or 1,000,000 unary numeral nodes), so its shape could not be read")
   :tactic/dependent-apply-unsupported "the lemma's dependent arguments could not be instantiated from the goal"
   :tactic/refine-hole-index "the template names a subgoal index that has no target"
   :tactic/no-choice-succeeded "every alternative failed (their failures are in :failure/detail :failures)"
   :tactic/goal-not-found "no goal matches the selector"
   :tactic/empty-calc "calc needs at least one equation"
   :tactic/calc-step-not-equality "a calc step does not prove an equation"
   :tactic/calc-endpoint-mismatch "consecutive calc steps do not chain: a right side differs from the next left side"
   :proof/orphan-hole "no goals remain but the proof term still has a hole"
   :proof/kernel-rejected-terminal "the kernel rejected the finished proof term"})

(defn- goal-text
  "The goal as a signature, printed by rainbow.render: constants by alias, the context's
  hypotheses as the first binders under their names. Nil when it cannot be rendered."
  [state goal]
  (try
    (let [closed (reduce (fn [body {:goal/keys [name type mode]}]
                           [:pi type body (or mode :explicit) name])
                         (:goal/target goal)
                         (:goal/context goal))
          {:keys [text legend]}
          (render/declaration-statement (:proof/environment state)
                                        {:rainbow/type closed
                                         :rainbow/universes (vec (sort-by str (:proof/universes state)))}
                                        (symbol (:goal/id goal)))]
      (string/join "\n" (cons text (for [[sign meaning] legend] (str "  -- " sign "  " meaning)))))
    (catch Throwable _ nil)))

(defn- call-forms
  "How to call the public function NAME of this namespace (its var V), from its arglists:
  \"(tactic/intro) or (tactic/intro name)\"."
  [name v]
  (->> (:arglists (meta v))
       (map (fn [arguments]
              (let [shown (loop [remaining (seq arguments) shown []]
                            (if-let [argument (first remaining)]
                              (if (= '& argument)
                                (recur (nnext remaining) (conj shown (str (second remaining) " ...")))
                                (recur (next remaining) (conj shown (if (symbol? argument) (str argument) "options"))))
                              shown))]
                (str "(tactic/" name (when (seq shown) (str " " (string/join " " shown))) ")"))))
       (string/join " or ")))

(defn failure-message
  "One readable account of a tactic failure: what failed, why, and the focused goal of the
  failure's state named by alias (not by de Bruijn indices and content hashes).

  STATE is the failure's :state (may be nil) and the second argument its :failure map
  {:failure/category :failure/tactic :failure/detail}. Returns a string: \"<tactic> failed
  (<category>): <reason>.\", then \" Kernel: <message>.\" when the detail carries a kernel message,
  then, when STATE has a focused goal, \"Goal <id>:\" (or \"Goal <id> (its n hypotheses are the first
  binders):\") and the goal printed by rainbow.render with its legend lines. For
  :tactic/not-a-tactic it names the value given and, for a keyword or symbol naming a public
  constructor or for a constructor passed without calling it (detail :constructor), says how to
  call it; for a function that returned a function (detail :returned) it says so; for a nil
  STATE it says the proof state is nil.

  Example (state: a fresh proof/start state for equality/substitution, as in
  tactic_failure_message_test; reflexivity fails on it):
    (tactic/failure-message state (:failure (tactic/run* state (tactic/reflexivity))))
    ;; => \"reflexivity failed (:tactic/target-not-equality): the goal is not an equation equality/Eq A x y.\nGoal g-0:\n...\""
  [state {:failure/keys [category tactic detail]}]
  (let [value (:value detail)
        uncalled (:constructor detail)
        constructor-name (or uncalled (when (or (keyword? value) (symbol? value)) (symbol (name value))))
        constructor (when constructor-name (get (ns-publics 'rainbow.tactic) constructor-name))
        reason (cond
                 (= :tactic/not-a-tactic category)
                 (str "tactic/run was given "
                      (cond uncalled (str "tactic/" uncalled ", a constructor that was not called")
                            (:returned detail) (str "a function that returned a function (a " (:returned detail)
                                                    "), not a result map")
                            :else (str (pr-str value)
                                       (when (some? value) (str " (a " (.getName ^Class (class value)) ")"))))
                      ", not a tactic; " (failure-reasons category)
                      (when constructor (str "; call " (call-forms constructor-name constructor))))

                 (and (= :tactic/no-goal category) (nil? state))
                 "the proof state is nil; pass the :state of a proof/start or tactic/run result"

                 :else
                 (str (or (failure-reasons category) (str "failure " (pr-str category)))
                      (when (= :tactic/no-rewrite-occurrence category)
                        (if (:other-direction-occurs? detail)
                          "; the other side does occur: try the other :direction"
                          "; neither side occurs"))))
        kernel-message (or (get-in detail [:kernel :message]) (get-in detail [:cause :message]))
        goal (when (map? state) (proof/current-goal state))
        context-size (count (:goal/context goal))]
    (str (name (or tactic :tactic)) " failed (" (pr-str category) "): " reason "."
         (when kernel-message (str " Kernel: " kernel-message "."))
         (when goal
           (str "\nGoal " (:goal/id goal)
                (if (pos? context-size)
                  (str " (its " context-size (if (= 1 context-size) " hypothesis is the first binder" " hypotheses are the first binders") "):\n")
                  ":\n")
                (or (goal-text state goal) "  (the goal could not be rendered)"))))))

(def ^:private public-functions
  "Each public function of this namespace (the tactic constructors and their helpers), mapped to
  its name. Given to run as a tactic, such a value is a constructor that was not called:
  tactic/reflexivity instead of (tactic/reflexivity). Built on first use, once the namespace is loaded."
  (delay (into {} (keep (fn [[name v]] (when (and (:arglists (meta v)) (fn? @v)) [@v name])))
               (ns-publics 'rainbow.tactic))))

(defn run*
  "Runs `tactic` on `state` and returns its result as data, without :failure/message. A value
  that is not a function, or a public function of rainbow.tactic itself (a constructor passed
  without calling it, such as tactic/reflexivity), is refused with :tactic/not-a-tactic, and so is
  a function that returns a function instead of a result. For loops that count failures rather
  than read them (the search); everyone else calls `run`.

  Returns the tactic's result map ({:status :progress|:proved|:failure|:no-progress ...}) or, when
  TACTIC is not a function (fn?), {:status :failure :state state :failure {:failure/category
  :tactic/not-a-tactic :failure/tactic :run :failure/detail {:value tactic :class <its class name,
  or nil>}}}; the detail also has :constructor (the constructor's name, e.g. reflexivity) for an
  uncalled constructor, or :returned (the returned function's class name). The combinators (then,
  choice, repeat, focus, all-goals) run their tactics through it.

  Example (state: any proof state):
    (:failure (tactic/run* state :intro))
    ;; => {:failure/category :tactic/not-a-tactic :failure/tactic :run :failure/detail {:value :intro :class \"clojure.lang.Keyword\"}}"
  [state tactic]
  (let [refuse (fn [detail]
                 (proof/fail-result state :run :tactic/not-a-tactic
                                    (merge {:value tactic :class (when (some? tactic) (.getName ^Class (class tactic)))}
                                           detail)))]
    (cond
      (not (fn? tactic)) (refuse {})
      (contains? @public-functions tactic) (refuse {:constructor (get @public-functions tactic)})
      :else (let [result (tactic state)]
              (if (fn? result)
                (refuse {:returned (.getName ^Class (class result))})
                result)))))

(defn run
  "Runs `tactic`, a function of a proof state such as (intro) or (exact term), on `state`. A
  failure carries, besides :failure/category :failure/tactic :failure/detail, a
  :failure/message naming the focused goal by alias.

  Returns run*'s result map ({:status :progress|:proved|:failure|:no-progress ...}); a :failure
  result whose failure map has no message yet gets one from failure-message (only the outermost
  failure: those collected inside a combinator stay data). A value that is not a tactic, such as
  :intro or nil, is refused with :tactic/not-a-tactic (its message says to call (tactic/intro)), and
  STATE is returned unchanged. With a nil STATE the goal tactics fail with :tactic/no-goal and the
  message says the proof state is nil.

  Example (state: a fresh proof/start state whose target is a Pi):
    (tactic/run state (tactic/intro 'A))
    ;; => {:status :progress ...}"
  [state tactic]
  (let [result (run* state tactic)
        failure (:failure result)]
    (if (and (= :failure (:status result)) (map? failure) (not (contains? failure :failure/message)))
      (assoc-in result [:failure :failure/message] (failure-message (:state result) failure))
      result)))

(defn then
  "Combinator: run FIRST-TACTIC, then SECOND-TACTIC on the state it produced. Returns a function of
  a proof state; that function returns SECOND-TACTIC's result when FIRST-TACTIC made :progress
  (a failure then carries the intermediate state), otherwise FIRST-TACTIC's result unchanged
  (:proved or a failure).

  Example (state: the polymorphic identity Pi (A : Sort u), A -> A, fresh):
    (tactic/run state (tactic/then (tactic/intro 'A) (tactic/intro 'x)))
    ;; => {:status :progress ...}"
  [first-tactic second-tactic]
  (fn [state]
    (let [first-result (run* state first-tactic)]
      (if (= :progress (:status first-result))
        (run* (:state first-result) second-tactic)
        first-result))))

(defn choice
  "Combinator: try TACTICS in order on the same state and return the first result whose status is
  :progress or :proved. Returns a function of a proof state; when none succeeds it returns
  {:status :failure :state state :failure {:failure/category :tactic/no-choice-succeeded
  :failure/tactic :choice :failure/detail {:failures [each result's :failure, in order]}}}
  (a :no-progress result counts as a failure and contributes nil).

  Example (state: the polymorphic identity after intro 'A and intro 'x):
    (tactic/run state (tactic/choice (tactic/exact [:bound 1]) (tactic/assumption)))
    ;; => {:status :proved ...}"
  [& tactics]
  (fn [state]
    (loop [remaining tactics
           failures []]
      (if-let [candidate (first remaining)]
        (let [result (run* state candidate)]
          (if (contains? #{:progress :proved} (:status result))
            result
            (recur (next remaining) (conj failures (:failure result)))))
        {:status :failure
         :state state
         :failure {:failure/category :tactic/no-choice-succeeded
                   :failure/tactic :choice
                   :failure/detail {:failures failures}}}))))

(defn first-success
  "Like choice, but takes the tactics as one collection: (first-success [t1 t2]) is (choice t1 t2).
  Returns a function of a proof state with choice's results.

  Example (state: the polymorphic identity after intro 'A and intro 'x):
    (tactic/run state (tactic/first-success [(tactic/exact [:bound 1]) (tactic/assumption)]))
    ;; => {:status :proved ...}"
  [tactics]
  (clojure.core/apply choice tactics))

(defn repeat
  "Combinator: run TACTIC again and again on the state it produced until it stops making
  :progress or :max steps (default 100) have run. Returns a function of a proof state; that
  function returns a :proved result as is, otherwise {:status :progress|:no-progress :state
  last-state :steps n} (:no-progress when n is 0) plus :last-failure (the stopping result's
  :failure) or :reason :repeat/max-reached. The map has no :goals key.

  Example (state: the polymorphic identity Pi (A : Sort u), A -> A, fresh):
    (tactic/run state (tactic/repeat (tactic/intro) {:max 10}))
    ;; => {:status :progress :steps 2 ...}"
  ([tactic] (repeat tactic {:max 100}))
  ([tactic {:keys [max] :or {max 100}}]
   (fn [state]
     (loop [current state
            steps 0]
       (if (>= steps max)
         {:status (if (zero? steps) :no-progress :progress)
          :state current
          :steps steps
          :reason :repeat/max-reached}
         (let [result (run* current tactic)]
           (case (:status result)
             :proved result
             :progress (recur (:state result) (inc steps))
             {:status (if (zero? steps) :no-progress :progress)
              :state current
              :steps steps
              :last-failure (:failure result)})))))))

(defn- focus-id [state goal-id]
  (let [goals (:proof/goals state)
        selected (first (filter #(= goal-id (:goal/id %)) goals))]
    (when selected
      (assoc state :proof/goals
             (into [selected] (remove #(= goal-id (:goal/id %)) goals))))))

(defn focus
  "Combinator: move one goal to the front and run TACTIC on it. SELECTOR is a goal id string, an
  integer index into :proof/goals, or any other function used as a predicate on goal maps (first
  match). Returns a function of a proof state; that function returns TACTIC's result (its state
  keeps the new goal order), or a failure with :tactic/goal-not-found (detail {:selector ...}).

  Example (state: a fresh proof/start state whose target is a Pi, goal \"g-0\"):
    (tactic/run state (tactic/focus \"g-0\" (tactic/intro 'A)))
    ;; => {:status :progress ...}"
  [selector tactic]
  (fn [state]
    (let [goals (:proof/goals state)
          selected (cond
                     (string? selector) (some #(when (= selector (:goal/id %)) %) goals)
                     (integer? selector) (nth goals selector nil)
                     (ifn? selector) (some #(when (selector %) %) goals))]
      (if selected
        (run* (focus-id state (:goal/id selected)) tactic)
        (proof/fail-result state :focus :tactic/goal-not-found {:selector selector})))))

(defn all-goals
  "Combinator: run TACTIC once on each goal present when it starts (new subgoals are not visited;
  goals already gone are skipped). Returns a function of a proof state; that function returns a
  :proved result as soon as one occurs, the first result that is neither :progress nor :proved
  (its state includes the progress made on earlier goals), or {:status :progress|:no-progress
  :state ... :goals ...} after the last goal.

  Example (state: two premise goals A and B left by apply, both in the context):
    (tactic/run state (tactic/all-goals (tactic/assumption)))
    ;; => {:status :proved ...}"
  [tactic]
  (fn [state]
    (let [original-ids (mapv :goal/id (:proof/goals state))]
      (loop [current state
             remaining original-ids
             progressed? false]
        (if-let [goal-id (first remaining)]
          (if-let [focused-state (focus-id current goal-id)]
            (let [result (run* focused-state tactic)]
              (case (:status result)
                :proved result
                :progress (recur (:state result) (next remaining) true)
                result))
            (recur current (next remaining) progressed?))
          {:status (if progressed? :progress :no-progress)
           :state current
           :goals (:proof/goals current)})))))

(defn simplify
  "Tactic: repeat (choice (reflexivity) (rewrite e1) (rewrite e2) ...) over the equality proof
  terms EQUALITIES (forward rewrites), at most :max times (default 100). Returns a function of a
  proof state with repeat's results: :proved, or {:status :progress|:no-progress :steps n ...}
  with :last-failure or :reason :repeat/max-reached (a rewrite cycle stops there).

  Example (state: Pi (A : Sort u) (x : A), Eq A x x after two intros):
    (tactic/run state (tactic/simplify []))
    ;; => {:status :proved ...}"
  ([equalities] (simplify equalities {:max 100}))
  ([equalities {:keys [max] :or {max 100}}]
   (repeat (clojure.core/apply choice
                               (concat [(reflexivity)]
                                       (map rewrite equalities)))
           {:max max})))

(defn calc
  "Tactic: chain the equality proofs EQUALITY-PROOFS (a = b, b = c, ...) with equality/transitive
  and close the focused goal with the result. Each step must be an Eq proof whose left side is
  convertible with the previous right side; the chain's endpoints are not compared with the goal
  here, only by the terminal kernel check. Returns a function of a proof state; that function
  returns {:status :progress|:proved ...}, or a failure with :tactic/empty-calc,
  :tactic/calc-step-not-equality, :tactic/calc-endpoint-mismatch or :tactic/no-goal.

  Example (state: equality/transitive after six intros, the two equalities at [:bound 1], [:bound 0]):
    (tactic/run state (tactic/calc [[:bound 1] [:bound 0]]))
    ;; => {:status :proved ...}"
  [equality-proofs]
  (fn [state]
    (focused
     state :calc
     (fn [goal]
       (if (empty? equality-proofs)
         (proof/fail-result state :calc :tactic/empty-calc {})
         (let [environment (:proof/environment state)
               equality-id (environment/resolve-id environment 'equality/Eq)
               transitive-id (environment/resolve-id environment 'equality/transitive)
               parsed (mapv (fn [expression]
                              (let [inferred (proof/infer-in-context
                                              environment (:goal/context goal) expression
                                              (:proof/universes state))
                                    [head arguments] (when (= :checked (:status inferred))
                                                       (equality-view
                                                        environment (:goal/context goal)
                                                        (:proof/universes state)
                                                        (:type inferred) equality-id))]
                                {:expression expression :inferred inferred
                                 :head head :arguments arguments}))
                            equality-proofs)]
           (if-not (every? #(and (= :checked (get-in % [:inferred :status]))
                                 (= :const (first (:head %)))
                                 (= equality-id (second (:head %)))
                                 (= 3 (count (:arguments %))))
                           parsed)
             (proof/fail-result state :calc :tactic/calc-step-not-equality
                                {:steps parsed})
             (let [{first-head :head [carrier left first-right] :arguments
                    first-expression :expression} (first parsed)
                   combined
                   (reduce
                    (fn [{:keys [proof right] :as accumulator}
                         {next-head :head [next-carrier next-left next-right] :arguments
                          next-proof :expression}]
                      (if (and (proof/convertible? environment carrier next-carrier nil)
                               (proof/convertible? environment right next-left carrier))
                        {:proof (-> [:const transitive-id (nth first-head 2)]
                                    (term/application carrier)
                                    (term/application left)
                                    (term/application right)
                                    (term/application next-right)
                                    (term/application proof)
                                    (term/application next-proof))
                         :right next-right}
                        (reduced (assoc accumulator :failure
                                        {:left-right right :next-left next-left
                                         :next-head next-head}))))
                    {:proof first-expression :right first-right}
                    (next parsed))]
               (if-let [failure (:failure combined)]
                 (proof/fail-result state :calc :tactic/calc-endpoint-mismatch failure)
                 (proof/progress state (:proof combined) []
                                 {:event/tactic :calc
                                  :event/steps (count equality-proofs)}))))))))))
