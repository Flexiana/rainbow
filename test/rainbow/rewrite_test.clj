(ns rainbow.rewrite-test
  (:require [clojure.string :as string]
            [clojure.test :refer :all]
            [rainbow.algebra.finite :as finite]
            [rainbow.data.inductive :as inductive]
            [rainbow.elaborate :as elaborate]
            [rainbow.environment :as environment]
            [rainbow.kernel :as kernel]
            [rainbow.math.logic.equality :as equality]
            [rainbow.math.logic.function :as function]
            [rainbow.proof :as proof]
            [rainbow.search :as search]
            [rainbow.tactic :as tactic]))

(defn theorem-target [environment alias]
  (:rainbow/type (environment/declaration environment
                                          (environment/resolve-id environment alias))))

(defn introduce [environment target count]
  (tactic/run (:state (proof/start environment target {:universes ['u]}))
              (tactic/repeat (tactic/intro) {:max count})))

(deftest forward-rewrite-proves-substitution
  (let [environment (equality/build-environment)
        introduced (introduce environment
                              (theorem-target environment 'equality/substitution) 6)
        rewritten (tactic/run (:state introduced) (tactic/rewrite [:bound 2]))
        result (tactic/run (:state rewritten) (tactic/assumption))]
    (is (= :progress (:status rewritten)))
    (is (= :proved (:status result)))
    (is (= :checked (get-in result [:kernel :status])))
    (is (= :rewrite (get-in result [:proof :proof/history 6 :event/tactic])))))

(deftest backward-rewrite-proves-reverse-substitution
  (let [environment (equality/build-environment)
        introduced (introduce environment
                              (theorem-target environment 'equality/reverse-substitution) 6)
        rewritten (tactic/run (:state introduced)
                              (tactic/rewrite [:bound 2] {:direction :backward}))
        result (tactic/run (:state rewritten) (tactic/assumption))]
    (is (= :progress (:status rewritten)))
    (is (= :proved (:status result)))
    (is (= :checked (get-in result [:kernel :status])))))

(deftest missing-rewrite-occurrence-fails-without-changing-state
  (let [environment (equality/build-environment)
        introduced (introduce environment
                              (theorem-target environment 'equality/substitution) 6)
        state (:state introduced)
        ;; h proves x = y, while this target is changed to P A's type and contains neither.
        unrelated (assoc-in state [:proof/goals 0 :goal/target] '[:sort [:zero]])
        result (tactic/run unrelated (tactic/rewrite [:bound 2]))]
    (is (= :failure (:status result)))
    (is (= :tactic/no-rewrite-occurrence
           (get-in result [:failure :failure/category])))
    (is (= unrelated (:state result)))))

(deftest simplification-closes-reflexivity-and-bounds-rewrite-cycles
  (let [environment (equality/build-environment)
        reflexive-surface (equality/forall
                           [['A equality/sort-u] ['x 'A]]
                           (equality/eq 'A 'x 'x))
        reflexive-target (:term (elaborate/core-expression environment reflexive-surface))
        reflexive-intros (introduce environment reflexive-target 2)
        reflexive-result (tactic/run (:state reflexive-intros) (tactic/simplify []))
        cycle-surface (equality/forall
                       [['A equality/sort-u] ['x 'A] ['y 'A]
                        ['h (equality/eq 'A 'x 'y)]
                        ['hs (equality/eq 'A 'y 'x)]
                        ['P (equality/arrow 'A 'Prop)]]
                       (equality/app 'P 'y))
        cycle-target (:term (elaborate/core-expression environment cycle-surface))
        cycle-intros (introduce environment cycle-target 6)
        cycled (tactic/run (:state cycle-intros)
                           (tactic/simplify [[:bound 2] [:bound 1]] {:max 4}))]
    (is (= :proved (:status reflexive-result)))
    (is (= :checked (get-in reflexive-result [:kernel :status])))
    (is (= :progress (:status cycled)))
    (is (= 4 (:steps cycled)))
    (is (= :repeat/max-reached (:reason cycled)))))

(deftest calc-chains-checked-equality-evidence
  (let [environment (equality/build-environment)
        target (theorem-target environment 'equality/transitive)
        introduced (introduce environment target 6)
        result (tactic/run (:state introduced)
                           (tactic/calc [[:bound 1] [:bound 0]]))]
    (is (= :proved (:status result)))
    (is (= :checked (get-in result [:kernel :status])))
    (is (= :calc (get-in result [:proof :proof/history 6 :event/tactic])))))

(deftest rewrite-direction-convention-and-the-other-direction-hint
  ;; chain : start (succ i) = end i. :forward replaces the RIGHT side (end i) by the left;
  ;; :backward replaces the LEFT side, start (succ i), by end i.
  (let [environment (equality/build-environment)
        surface (equality/forall
                 [['A equality/sort-u] ['start (equality/arrow 'A 'A)] ['end (equality/arrow 'A 'A)]
                  ['succ (equality/arrow 'A 'A)] ['i 'A]
                  ['chain (equality/eq 'A (equality/app 'start (equality/app 'succ 'i))
                                       (equality/app 'end 'i))]
                  ['R (equality/arrow 'A 'A 'Prop)]
                  ['r (equality/app 'R (equality/app 'start 'i) (equality/app 'end 'i))]]
                 (equality/app 'R (equality/app 'start 'i) (equality/app 'start (equality/app 'succ 'i))))
        introduced (introduce environment (:term (elaborate/core-expression environment surface)) 8)
        forward (tactic/run (:state introduced) (tactic/rewrite [:bound 2]))
        backward (tactic/run (:state introduced) (tactic/rewrite [:bound 2] {:direction :backward}))
        result (tactic/run (:state backward) (tactic/assumption))]
    (is (= :tactic/no-rewrite-occurrence (get-in forward [:failure :failure/category])))
    (is (true? (get-in forward [:failure :failure/detail :other-direction-occurs?])))
    (is (= :progress (:status backward)))
    (is (= :proved (:status result)))
    (is (= :checked (get-in result [:kernel :status])))
    (is (re-find #":forward, the\s+default, replaces occurrences of r in the goal by l"
                 (:doc (meta #'tactic/rewrite))))))

(deftest rewrite-sees-equality-through-beta-and-its-unfolded-leibniz-body
  ;; Normalizing a statement unfolds Eq A x y to its Leibniz body
  ;; Pi (P : A -> Prop), P x -> P y; apply produces such subgoals, and a hypothesis
  ;; introduced from one is still an equality.
  (let [environment (equality/build-environment)
        target (:term (kernel/normalize environment (theorem-target environment 'equality/substitution)))
        introduced (introduce environment target 6)
        rewritten (tactic/run (:state introduced) (tactic/rewrite [:bound 2]))
        result (tactic/run (:state rewritten) (tactic/assumption))
        redex-surface (equality/forall
                       [['A equality/sort-u] ['a 'A] ['b 'A]
                        ['he (equality/app (equality/lam [['e 'A]] (equality/eq 'A 'e 'b)) 'a)]
                        ['P (equality/arrow 'A 'Prop)] ['pa (equality/app 'P 'a)]]
                       (equality/app 'P 'b))
        redex (introduce environment (:term (elaborate/core-expression environment redex-surface)) 6)
        redex-result (tactic/run (:state redex) (tactic/then (tactic/rewrite [:bound 2]) (tactic/assumption)))]
    (is (= :pi (first (get-in introduced [:state :proof/goals 0 :goal/context 2 :goal/type]))))
    (is (= :progress (:status rewritten)) (pr-str (:failure rewritten)))
    (is (= :proved (:status result)))
    (is (= :checked (get-in result [:kernel :status])))
    (is (= :proved (:status redex-result)))
    (is (= :checked (get-in redex-result [:kernel :status])))))

(def ^:private nat (function/const* 'data/Nat []))
(defn- nat-eq [left right] (function/equality [:succ [:zero]] nat left right))

(defn- nat-state
  "The state after introducing the first COUNT binders of SURFACE, elaborated in the inductive
  environment (data/Nat with numeral literals, equality/Eq)."
  [surface count]
  (let [environment (inductive/build-environment)
        target (:term (elaborate/core-expression environment surface))]
    (:state (tactic/run (:state (proof/start environment target))
                        (tactic/repeat (tactic/intro) {:max count})))))

(deftest rewrite-with-a-side-over-the-normalization-budget-fails-with-a-category
  ;; B-20261116-6: h : x = 1000001. The unary normal form of 1000001 exceeds the kernel's
  ;; 1,000,000 :max-unary-nodes, so proof/normal gives nil for that side, and rewrite threw a raw
  ;; IllegalArgumentException (term/shift of nil) out of tactic/run and search/prove.
  (let [state (nat-state (function/forall [['x nat] ['h (nat-eq 'x [:nat 1000001])]] (nat-eq 'x 'x)) 2)]
    (is (nil? (proof/normal (:proof/environment state) [:nat 1000001])) "precondition")
    (doseq [direction [:forward :backward]]
      (let [result (tactic/run state (tactic/rewrite [:bound 0] {:direction direction}))]
        (is (= :failure (:status result)) (pr-str direction))
        (is (= :tactic/normalization-failed (get-in result [:failure :failure/category])))
        (is (= {:role :right :term [:nat 1000001]} (get-in result [:failure :failure/detail])))
        (is (= state (:state result)) "the state is returned unchanged")
        (is (string/includes? (get-in result [:failure :failure/message] "") "budget"))))))

(deftest rewrite-induction-and-case-search-walk-numeral-literals
  ;; Found 2026-11-17 in the B-20261116-6 window: the subterm walkers of rewrite and induction
  ;; (tactic/replace-subterm) and of the search's local case steps (contains-free-bound?) had no
  ;; clause for a [:nat n] literal, so a goal holding a numeral threw a raw IllegalArgumentException
  ;; "No matching clause: :nat" out of tactic/run and search/prove.
  (let [goal (function/forall [['x nat] ['h (nat-eq 'x [:nat 3])]] (nat-eq 'x [:nat 5]))
        rewritten (tactic/run (nat-state goal 2) (tactic/rewrite [:bound 0] {:direction :backward}))
        inducted (tactic/run (nat-state goal 1) (tactic/induction [:bound 0]))
        environment (inductive/build-environment)
        searched (search/prove (:state (proof/start environment (:term (elaborate/core-expression environment goal))))
                               {:states 8 :native-inductive-cases? true})]
    (is (= :progress (:status rewritten)) (pr-str (:failure rewritten)))
    (is (= :progress (:status inducted)) (pr-str (:failure inducted)))
    (is (= 2 (count (:goals inducted))) "zero and successor cases")
    (is (= :blocked (:status searched)) "x = 3 -> x = 5 is false; the search ends without throwing")))

(def ^:private finite-algebra (delay (:environment (finite/build))))

(deftest rewrite-with-nat-add-zero-right-on-goals-holding-literals-on-each-side
  ;; B-20261126-ux-1 (public v1.5.5): the documented first-proof goal 2 + 0 = 2, rewritten with the
  ;; correct step algebra/nat-add-zero-right 2, threw "No matching clause: :nat" out of
  ;; tactic/rewrite, as did 2 + 0 = 1 + 1. A literal on the left, on the right and on both sides
  ;; must give :progress, and the rewritten goal must close with reflexivity (kernel-checked).
  (let [environment @finite-algebra
        core (fn [surface] (:term (elaborate/core-expression environment surface)))
        add (fn [left right] (finite/app finite/add left right))
        lemma (core (finite/app '[:const algebra/nat-add-zero-right []] [:nat 2]))
        goals {"2 + 0 = 2" (finite/eq (add [:nat 2] finite/zero) [:nat 2])
               "2 + 0 = 1 + 1" (finite/eq (add [:nat 2] finite/zero) (add [:nat 1] [:nat 1]))
               "2 = 2 + 0" (finite/eq [:nat 2] (add [:nat 2] finite/zero))}]
    (doseq [[label surface] goals
            direction [:forward :backward]]
      (let [state (:state (proof/start environment (core surface)))
            rewritten (try (tactic/run state (tactic/rewrite lemma {:direction direction}))
                           (catch Exception error {:threw (str (class error) ": " (.getMessage error))}))
            closed (when (= :progress (:status rewritten))
                     (tactic/run (:state rewritten) (tactic/reflexivity)))]
        (is (= :progress (:status rewritten))
            (str label " " direction ": " (pr-str (or (:threw rewritten) (:failure rewritten)))))
        (is (= :proved (:status closed)) (str label " " direction ": " (pr-str (:failure closed))))
        (is (= :checked (get-in closed [:kernel :status])) (str label " " direction))))))
