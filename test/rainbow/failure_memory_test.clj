(ns rainbow.failure-memory-test
  (:require [clojure.test :refer :all]
            [rainbow.history.direct-term-corpus :as direct-term-corpus]
            [rainbow.history.first-tactic-program :as first-tactic-program]
            [rainbow.history.failure-memory :as failure-memory]
            [rainbow.data.inductive :as inductive]
            [rainbow.elaborate :as elaborate]
            [rainbow.math.logic.function :as function]
            [rainbow.proof :as proof]
            [rainbow.search :as search]
            [rainbow.tactic :as tactic]))

(deftest persisted-failures-eliminate-exact-cross-run-retries
  (let [report (failure-memory/report)]
    (is (= :passed (:status report)))
    (is (= 10 (:known-failures report)))
    (is (= 10 (get-in report [:baseline :failed-attempts])))
    (is (= 0 (get-in report [:cached :failed-attempts])))
    (is (= 10 (get-in report [:cached :cache-hits])))
    (is (= 1 (get-in report [:cached :remaining])))
    (is (< (get-in report [:cached :attempts])
           (get-in report [:baseline :attempts])))))

(deftest alpha-equivalent-surface-names-share-a-goal-hash
  (let [environment (direct-term-corpus/build-environment)
        first-target failure-memory/target
        second-target (:term (elaborate/type-expression
                              (first-tactic-program/forall '[X Y] [:-> 'X 'Y])))
        first-state (:state (proof/start environment first-target))
        second-state (:state (proof/start environment second-target))]
    (is (= first-target second-target))
    (is (= (search/goal-hash environment (proof/current-goal first-state))
           (search/goal-hash environment (proof/current-goal second-state))))))

(deftest compressed-blocker-reconstructs-a-valid-unresolved-frontier
  (let [environment (direct-term-corpus/build-environment)
        keys (search/failure-keys (:attempts (failure-memory/stored-blocked-run)))
        result (failure-memory/search-once keys)
        remaining (first (:remaining result))
        reconstructed (proof/start environment (:target remaining)
                                   {:context (:context remaining)})]
    (is (= :blocked (:status result)))
    (is (map? remaining))
    (is (= :ready (:status reconstructed)))
    (is (= (:target remaining)
           (get-in reconstructed [:state :proof/goals 0 :goal/target])))))

(deftest goals-whose-normalization-fails-keep-distinct-hashes
  ;; B-20261116-7: goal-hash digested proof/normal's nil for every target over the normalization
  ;; budget, so siblings a = 2000000 and b = 3000000 (context a b : Nat, h1 : a = 2000000,
  ;; h2 : b = 3000000) hashed alike. A step that failed on the first was skipped on the second
  ;; without being tried, and the search returned :blocked on a goal one assumption closes.
  (let [environment (inductive/build-environment)
        nat (function/const* 'data/Nat [])
        nat-eq #(function/equality [:succ [:zero]] nat %1 %2)
        state (fn [conclusion]
                (let [surface (function/forall [['a nat] ['b nat]
                                                ['h1 (nat-eq 'a [:nat 2000000])] ['h2 (nat-eq 'b [:nat 3000000])]]
                                               conclusion)
                      started (proof/start environment (:term (elaborate/core-expression environment surface)))]
                  (:state (tactic/run (:state started) (tactic/repeat (tactic/intro) {:max 4})))))
        first-state (state (nat-eq 'a [:nat 2000000]))
        second-state (state (nat-eq 'b [:nat 3000000]))
        first-hash (search/goal-hash environment (proof/current-goal first-state))
        ;; every step the search offers on these goals, recorded as failed on the FIRST goal
        known (into #{} (map #(search/attempt-key first-hash %))
                    (cons {:tactic :assumption} (for [index (range 4)] {:tactic :apply :term [:bound index]})))
        result (search/prove second-state {:states 8 :known-failures known})]
    (is (nil? (proof/normal environment (:goal/target (proof/current-goal second-state)))) "precondition")
    (is (not= first-hash (search/goal-hash environment (proof/current-goal second-state))))
    (is (= first-hash (search/goal-hash environment (proof/current-goal (state (nat-eq 'a [:nat 2000000])))))
        "the fallback hash is still a function of the goal")
    (is (= :proved (:status result)) (pr-str (select-keys result [:status :reason :dominant-failures])))
    (is (= :checked (get-in result [:kernel :status])))))
