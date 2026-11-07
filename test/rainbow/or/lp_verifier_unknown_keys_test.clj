(ns rainbow.or.lp-verifier-unknown-keys-test
  "B-20261104-1 for the LP report verifiers, the original-plan verifier and the proof-value wire. Their
  contract keeps extra keys as metadata outside the verified projection (a :private-note, a solver
  :status), so they refuse only a key that looks like a misspelling of an LP field: `:sence
  :minimize` was read as a maximization report and verified. Each refusal names the key and the
  nearest field; each test has the correctly spelt control."
  (:require [clojure.string :as string]
            [clojure.test :refer [deftest is testing]]
            [rainbow.checkpoint :as checkpoint]
            [rainbow.math.rational.signed.lp-report-bridge :as producer]
            [rainbow.or.lp-certificate-wire :as wire]
            [rainbow.or.lp-original-plan-verifier :as original-plan]
            [rainbow.or.lp-report-verifier :as verifier]))

(def ^:private instance
  {:matrix [[1 0] [0 1]] :capacities [1 1] :margins [1 1] :plan [1/2 1/2] :prices [1 1]})
(def ^:private report {:achieved 1 :bound 2 :gap 1 :direction :upper})
(def ^:private proofs
  (delay (into {} (map (fn [[k spec]] [k (:value spec)])) (:specs (producer/report-specs instance report)))))
(def ^:private env
  (delay (let [r (checkpoint/load-checkpoint "artifacts/ahof/d63-eligibility-traces/checkpoint.edn.gz")]
           (when-not (= :replayed (:status r)) (throw (ex-info "Checkpoint failed" {})))
           (producer/extend-environment (:environment r)))))

(defn- refused? [r category k nearest]
  (is (= {:status :refused :error/category category :key k :nearest nearest}
         (select-keys r [:status :error/category :key :nearest])) (pr-str r))
  (is (string/includes? (str (:message r)) (str "key " k)) (pr-str r))
  (is (string/includes? (str (:message r)) (str "; did you mean " nearest "?")) (pr-str r)))

(deftest verify-report-refuses-a-misspelt-instance-or-report-key
  (testing ":sence :minimize was ignored, so a maximization report verified"
    (refused? (verifier/verify-report @env (assoc instance :sence :minimize) report @proofs)
              :lp-report/unknown-key :sence :sense))
  (testing "a misspelt equality key, :equalities key and report key"
    (refused? (verifier/verify-report @env (assoc instance :equality [{:row [1 1] :value 1}]) report @proofs)
              :lp-report/unknown-key :equality :equalities)
    (refused? (verifier/verify-report @env (assoc instance :equalities [{:row [1 1] :vaule 1}] :equality-prices [0]) report @proofs)
              :lp-report/unknown-key :vaule :value)
    (refused? (verifier/verify-report @env instance (assoc report :directon :upper) @proofs)
              :lp-report/unknown-key :directon :direction))
  (testing "controls: spelt right it verifies, and metadata is still outside the projection"
    (is (= :report-verified (:status (verifier/verify-report @env instance report @proofs))))
    (is (= :report-verified (:status (verifier/verify-report @env (assoc instance :sense :maximize) report @proofs))))
    (is (= :report-verified (:status (verifier/verify-report @env (assoc instance :private-note "x") (assoc report :status :optimal) @proofs))))))

(deftest the-witnessed-and-minimization-verifiers-refuse-a-misspelt-key
  (let [nine (zipmap verifier/all-obligations (repeat nil))]
    (refused? (verifier/verify-witnessed-report nil (assoc instance :sence :minimize) report 2 nine)
              :lp-report/unknown-key :sence :sense))
  (let [one-col {:matrix [[1]] :capacities [1] :margins [-1] :plan [1/2] :prices [1]}]
    (testing "before, :sence :minimize was refused as a maximization instance, which named the wrong cause"
      (refused? (verifier/verify-minimization-lower-bound nil (assoc one-col :sence :minimize) -1 nil)
                :lp-report/unknown-key :sence :sense))
    (testing "control: spelt right, it is not an unknown-key refusal"
      (is (not= :lp-report/unknown-key
                (:error/category (verifier/verify-minimization-lower-bound nil (assoc one-col :sense :minimize) 1/10001 nil))))
      (is (= :lp-minimization/wrong-sense
             (:error/category (verifier/verify-minimization-lower-bound nil (assoc one-col :sense :maximize) -1 nil)))))))

(def ^:private maximum {:matrix [[1]] :capacities [2] :margins [1] :prices [1] :plan [2]})
(def ^:private actual {:matrix [[1]] :capacities [2] :margins [1] :prices [1] :plan [2]})
(def ^:private exact-report {:achieved 2 :bound 2 :gap 0 :direction :upper})

(deftest the-original-plan-verifier-and-the-wire-refuse-a-misspelt-key
  (testing ":sence :minimize in the original was read as a maximization request"
    (let [e (try (original-plan/request-id (assoc maximum :sence :minimize) actual exact-report) nil
                 (catch clojure.lang.ExceptionInfo e e))]
      (is (= [:lp-original-plan/unknown-key :sence :sense] ((juxt :error/category :key :nearest) (ex-data e))))
      (is (string/includes? (str (some-> e .getMessage)) "unknown original key :sence; did you mean :sense?")))
    (refused? (original-plan/verify nil (assoc maximum :sence :minimize) actual exact-report
                                    (zipmap original-plan/report-obligations (repeat nil)))
              :lp-original-plan/unknown-key :sence :sense)
    (refused? (original-plan/verify nil maximum (assoc actual :capacites [2]) exact-report
                                    (zipmap original-plan/report-obligations (repeat nil)))
              :lp-original-plan/unknown-key :capacites :capacities)
    (is (thrown-with-msg? clojure.lang.ExceptionInfo #"did you mean :equalities\?"
                          (wire/encode (assoc maximum :equality [{:row [1] :value 2}]) actual exact-report {}))))
  (testing "controls: spelt right, and with metadata, the request is identified, and identically"
    (let [id (original-plan/request-id maximum actual exact-report)]
      (is (string? id))
      (is (= id (original-plan/request-id (assoc maximum :private-note "not certified" :sense :maximize) actual exact-report))))))
