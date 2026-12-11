(ns rainbow.proof-test
  (:require [clojure.test :refer :all]
            [rainbow.history.direct-term-corpus :as direct-term-corpus]
            [rainbow.history.first-tactic-program :as first-tactic-program]
            [rainbow.data.inductive :as inductive]
            [rainbow.elaborate :as elaborate]
            [rainbow.math.logic.function :as function]
            [rainbow.proof :as proof]
            [rainbow.tactic :as tactic]
            [rainbow.term :as term]))

(deftest implication-transitivity-is-constructed-by-tactics
  (let [result (first-tactic-program/prove)]
    (is (= :proved (:status result)))
    (is (= :checked (get-in result [:kernel :status])))
    (is (= 9 (count (get-in result [:proof :proof/history]))))
    (is (false? (proof/contains-holes? (get-in result [:proof :proof/term]))))
    (is (= #{} (get-in result [:proof :proof/axioms])))))

(deftest proof-states-are-immutable-and-failure-is-nondestructive
  (let [started (proof/start (direct-term-corpus/build-environment) first-tactic-program/target)
        state (:state started)
        failed (tactic/run state (tactic/exact (term/bound 0)))
        progressed (tactic/run state (tactic/intro 'A))]
    (is (= :failure (:status failed)))
    (is (= state (:state failed)))
    (is (= :progress (:status progressed)))
    (is (= 1 (count (:proof/goals state))))
    (is (= "g-0" (get-in state [:proof/goals 0 :goal/id])))
    (is (= "g-1" (get-in progressed [:state :proof/goals 0 :goal/id])))))

(deftest intro-and-assumption-prove-polymorphic-identity
  (let [identity-type (:type (first direct-term-corpus/proofs))
        started (proof/start (direct-term-corpus/build-environment) identity-type {:universes ['u]})
        after-a (tactic/run (:state started) (tactic/intro 'A))
        after-x (tactic/run (:state after-a) (tactic/intro 'x))
        result (tactic/run (:state after-x) (tactic/assumption))]
    (is (= :proved (:status result)))
    (is (= :checked (get-in result [:kernel :status])))
    (is (= (:value (first direct-term-corpus/proofs))
           (get-in result [:proof :proof/term])))))

(deftest intro-and-apply-read-a-pi-past-a-normal-form-over-the-budget
  ;; B-20261116-23 (and apply, the same class): x = 1000001 unfolds by whnf to Eq's Leibniz body
  ;; Pi (P : Nat -> Prop), P x -> P 1000001, but its full normal form is over the kernel's
  ;; 1,000,000 :max-unary-nodes, so proof/normal gives nil. intro reported :tactic/target-not-pi
  ;; and apply :tactic/conclusion-mismatch with a nil conclusion; both now read the whnf.
  (let [environment (inductive/build-environment)
        nat (function/const* 'data/Nat [])
        nat-eq #(function/equality [:succ [:zero]] nat %1 %2)
        state (fn [count surface]
                (:state (tactic/run (:state (proof/start environment (:term (elaborate/core-expression environment surface))))
                                    (tactic/repeat (tactic/intro) {:max count}))))
        intro-state (state 1 (function/forall [['x nat]] (nat-eq 'x [:nat 1000001])))
        introduced (tactic/run intro-state (tactic/intro 'P))
        not-pi-state (state 2 (function/forall [['x nat] ['P (function/arrow nat 'Prop)]] (function/app 'P [:nat 1000001])))
        not-pi (tactic/run not-pi-state (tactic/intro))
        apply-state (state 3 (function/forall [['x nat] ['Q 'Prop] ['g (function/arrow (nat-eq 'x [:nat 1000001]) 'Q)]] 'Q))
        applied (tactic/run apply-state (tactic/apply [:bound 0]))]
    (is (nil? (proof/normal environment (:goal/target (proof/current-goal intro-state)))) "precondition")
    (is (= :progress (:status introduced)) (pr-str (:failure introduced)))
    (is (= :pi (first (get-in introduced [:state :proof/goals 0 :goal/context 0 :goal/type])))
        "P : Nat -> Prop, the Leibniz body's first binder")
    (is (= :tactic/target-not-pi (get-in not-pi [:failure :failure/category]))
        "a target whose whnf is no Pi is still reported as not a Pi")
    (is (= :progress (:status applied)) (pr-str (:failure applied)))
    (is (= 1 (count (:goals applied))) "one premise: x = 1000001")))
