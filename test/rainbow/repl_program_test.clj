(ns rainbow.repl-program-test
  "B-20261126-ux-4: repl/run-program and repl/declare-theorem threw a raw ex-info \"Unsupported
  tactic program step\" for an unknown step such as [:intros]; declare-theorem's docstring says it
  returns a result or a rejection map. Both must return {:status :rejected :error
  {:error/category :repl/unsupported-step :step ...} :message ...} naming the supported steps."
  (:require [clojure.string :as string]
            [clojure.test :refer [deftest is testing]]
            [rainbow.environment :as environment]
            [rainbow.repl :as repl]))

(def ^:private env (environment/empty-environment))

;; Pi (A : Prop), A -> A as a core term, and as surface data
(def ^:private identity-target [:pi [:sort [:zero]] [:pi [:bound 0] [:bound 1] :explicit] :explicit])
(def ^:private identity-surface '[:forall [[A Prop]] [:-> A A]])

(defn- outcome [f]
  (try (f) (catch Throwable error {:threw (str (class error) ": " (.getMessage error))})))

(defn- rejects-step? [result step]
  (and (= :rejected (:status result))
       (= :repl/unsupported-step (get-in result [:error :error/category]))
       (= step (get-in result [:error :step]))
       (string? (:message result))))

(deftest run-program-and-declare-theorem-reject-an-unknown-step
  (let [program (outcome #(repl/run-program (repl/goal env identity-target) [[:intros]]))
        declared (outcome #(repl/declare-theorem env 'ux/t {:universes []} identity-surface [:by [[:intros]]]))]
    (doseq [[label result] [["run-program" program] ["declare-theorem" declared]]]
      (testing label
        (is (rejects-step? result [:intros]) (pr-str (dissoc result :state)))
        (is (= 0 (get-in result [:error :index])) "the step's position in the program")
        (let [message (str (:message result))]
          (is (string/includes? message "[:intros]") message)
          (doseq [supported [":intro" ":exact" ":apply" ":assumption" ":refine" ":rewrite" ":simplify"
                             ":calc" ":induction" ":search"]]
            (is (string/includes? message supported) (str "the message lists " supported))))))))

(deftest an-unknown-step-after-a-valid-prefix-and-a-step-that-is-not-a-vector
  (let [after-prefix (outcome #(repl/run-program (repl/goal env identity-target) [[:intro 'A] [:bogus 1]]))
        keyword-step (outcome #(repl/run-program (repl/goal env identity-target) [:intro]))
        nil-step (outcome #(repl/declare-theorem env 'ux/t {:universes []} identity-surface [:by [nil]]))]
    (is (rejects-step? after-prefix [:bogus 1]) (pr-str (dissoc after-prefix :state)))
    (is (= 1 (get-in after-prefix [:error :index])))
    (is (rejects-step? keyword-step :intro) (pr-str (dissoc keyword-step :state)))
    (is (string/includes? (str (:message keyword-step)) "[:intro name]") "a step is a vector such as [:intro name]")
    (is (rejects-step? nil-step nil) (pr-str (dissoc nil-step :state)))))

(deftest an-unknown-step-that-is-not-reached-and-known-programs-are-unchanged
  (let [failed (repl/run-program (repl/goal env identity-target) [[:intro 'A] [:intro 'x] [:intro 'y] [:intros]])
        proved (repl/run-program (repl/goal env identity-target) [[:intro 'A] [:intro 'x] [:assumption]])
        declared (repl/declare-theorem env 'ux/t {:universes []} identity-surface
                                       '[:by [[:intro A] [:intro x] [:assumption]]])]
    (is (= :failure (:status failed)) "the program stops at the failing intro; the unknown step is not reached")
    (is (= :tactic/target-not-pi (get-in failed [:failure :failure/category])))
    (is (= :proved (:status proved)))
    (is (= :accepted (:status declared)))))
