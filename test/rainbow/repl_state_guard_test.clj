(ns rainbow.repl-state-guard-test
  "B-20261126-ux-2: repl/search! and repl/try! given something that is not a proof state (a goal
  rejection, a result map, nil) answered as if a proof had run: search! returned :blocked
  :frontier-exhausted with :tactic/no-goal, try! returned :tactic/no-goal \"there is no open goal\",
  and the rejection's real cause was lost. They must refuse with an actionable message instead."
  (:require [clojure.string :as string]
            [clojure.test :refer [deftest is testing]]
            [rainbow.environment :as environment]
            [rainbow.repl :as repl]
            [rainbow.tactic :as tactic]))

(def ^:private env (environment/empty-environment))

;; Pi (A : Prop), A -> A as a core term
(def ^:private identity-target [:pi [:sort [:zero]] [:pi [:bound 0] [:bound 1] :explicit] :explicit])

(defn- refused? [result operation]
  (and (= :rejected (:status result))
       (= :repl/not-a-proof-state (get-in result [:error :error/category]))
       (string? (:message result))
       (string/includes? (:message result) operation)
       (not (contains? result :telemetry))))

(deftest search-and-try-refuse-a-rejected-goal-and-pass-its-cause-on
  ;; the documented idiom with surface data given to repl/goal, which takes a core term
  (let [rejected (repl/goal env '[:forall [[A Prop]] [:-> A A]])
        searched (repl/search! (repl/proof-state rejected) {:wall-ms 2000})
        tried (repl/try! (repl/proof-state rejected) (tactic/intro 'A))]
    (is (= :proof/invalid-target (get-in rejected [:error :error/category])) "precondition")
    (doseq [[operation result] [["repl/search!" searched] ["repl/try!" tried]]]
      (testing operation
        (is (refused? result operation) (pr-str (dissoc result :state)))
        (is (= (:error rejected) (get-in result [:error :cause])) "the rejection is passed on")
        (is (string/includes? (str (:message result)) ":proof/invalid-target"))
        (is (string/includes? (str (:message result)) "Malformed core term")
            "the kernel's reason is in the message")
        (is (string/includes? (str (:message result)) "core-expression")
            "the message says how to make a core term")))))

(deftest search-and-try-refuse-a-result-map-and-name-proof-state
  (let [started (repl/goal env identity-target)]
    (is (= :ready (:status started)) "precondition")
    (doseq [[operation result] [["repl/search!" (repl/search! started {:wall-ms 2000})]
                                ["repl/try!" (repl/try! started (tactic/intro 'A))]]]
      (testing operation
        (is (refused? result operation) (pr-str (dissoc result :state)))
        (is (string/includes? (str (:message result)) "repl/proof-state"))))))

(deftest search-and-try-refuse-nil-and-other-values
  (doseq [value [nil 42 {:proof/goals []}]
          [operation run] [["repl/search!" #(repl/search! % {:wall-ms 2000})]
                           ["repl/try!" #(repl/try! % (tactic/intro 'A))]]]
    (testing (str operation " " (pr-str value))
      (let [result (run value)]
        (is (refused? result operation) (pr-str result))
        (is (string/includes? (str (:message result)) "repl/proof-state"))
        (is (string/includes? (str (:message result)) (if (nil? value) "nil" (pr-str value))))))))

(deftest a-real-proof-state-still-runs
  (let [state (repl/proof-state (repl/goal env identity-target))
        tried (repl/try! state (tactic/intro 'A))
        searched (repl/search! state {:wall-ms 10000})]
    (is (= :progress (:status tried)))
    (is (= :proved (:status searched)))
    (is (= :checked (get-in searched [:kernel :status])))))
