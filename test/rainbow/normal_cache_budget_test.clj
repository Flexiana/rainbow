(ns rainbow.normal-cache-budget-test
  (:require [clojure.test :refer :all]
            [rainbow.history.direct-term-corpus :as direct-term-corpus]
            [rainbow.kernel :as kernel]
            [rainbow.proof :as proof]))

(defmacro with-node-budget [limit & body]
  ;; Also runs against the pre-fix library, which has no retained-node budget.
  `(if-let [v# (ns-resolve 'rainbow.proof (symbol "normal-cache-node-limit"))]
     (with-redefs-fn {v# ~limit} (fn [] ~@body))
     (do ~@body)))

(defn environment [] {:test-instance (Object.)})
(defn chain [n leaf]
  (nth (iterate #(vector :app [:bound 0] %) leaf) n))

(deftest repeated-medium-results-cannot-all-remain-cached
  (with-node-budget 32
    (let [env (environment) calls (atom 0)
          expressions (mapv #(vector :bound %) (range 12))
          normalize (fn [_ e] (swap! calls inc) {:term (chain 4 e)})]
      (with-redefs [kernel/normalize normalize]
        (doseq [e expressions] (is (= (chain 4 e) (proof/normal env e))))
        (is (= 12 @calls))
        (is (= (chain 4 (first expressions)) (proof/normal env (first expressions)))))
      (is (= 13 @calls) "The retained-node budget must evict older results before 256 entries"))))

(deftest an-oversized-result-is-returned-but-not-retained
  (with-node-budget 32
    (let [env (environment) calls (atom 0) value (chain 40 [:bound 1])]
      (with-redefs [kernel/normalize (fn [_ _] (swap! calls inc) {:term value})]
        (dotimes [_ 3] (is (identical? value (proof/normal env [:bound 1])))))
      (is (= 3 @calls)))))

(deftest oversized-inputs-are-not-retained-even-when-normalization-fails
  (with-node-budget 32
    (let [env (environment) calls (atom 0) expression (chain 40 [:bound 1])]
      (with-redefs [kernel/normalize (fn [_ _] (swap! calls inc) {:status :rejected})]
        (dotimes [_ 3] (is (nil? (proof/normal env expression)))))
      (is (= 3 @calls) "The key is retained memory too; nil values do not make large inputs free"))))

(deftest shared-results-are-counted-without-expanding-their-tree
  (with-node-budget 100
    (let [env (environment) calls (atom 0)
          ;; 46 distinct vectors, more than 2^45 occurrences if expanded.
          value (nth (iterate #(vector :app % %) [:bound 0]) 45)]
      (with-redefs [kernel/normalize (fn [_ _] (swap! calls inc) {:term value})]
        (dotimes [_ 2] (is (identical? value (proof/normal env [:bound 1])))))
      (is (= 1 @calls) "Shared subtrees must be visited once, not expanded"))))

(deftest small-nil-results-are-cached-and-environment-changes-invalidate
  (with-node-budget 32
    (let [env (environment) next-env (environment) calls (atom 0)]
      (with-redefs [kernel/normalize (fn [_ _] (swap! calls inc) {:status :rejected})]
        (is (nil? (proof/normal env [:bound 0])))
        (is (nil? (proof/normal env [:bound 0])))
        (is (= 1 @calls))
        (is (nil? (proof/normal next-env [:bound 0])))
        (is (= 2 @calls))))))

(deftest concurrent-insertions-share-the-same-budget
  (with-node-budget 12
    (let [env (environment) calls (atom 0)
          ready (promise)
          normalize (fn [_ e]
                      (let [n (swap! calls inc)]
                        (when (= 2 n) (deliver ready true))
                        (when (<= n 2)
                          (assert (= true (deref ready 5000 ::timeout)))))
                      {:term (chain 5 e)})]
      (with-redefs [kernel/normalize normalize]
        (let [a (future (proof/normal env [:bound 1]))
              b (future (proof/normal env [:bound 2]))]
          (try
            (is (= (chain 5 [:bound 1]) (deref a 10000 ::timeout)))
            (is (= (chain 5 [:bound 2]) (deref b 10000 ::timeout)))
            (finally (future-cancel a) (future-cancel b))))
        (proof/normal env [:bound 1])
        (proof/normal env [:bound 2]))
      (is (> @calls 2) "Both entries fit alone, but retaining both would exceed the budget"))))

(deftest direct-normal-cache-writers-have-the-budget-too
  ;; normal-within on the separate goal-hash branch writes this cache directly.
  (with-node-budget 32
    (let [env (environment) normal-calls (atom 0) other-calls (atom 0)
          value (chain 40 [:bound 1])]
      (dotimes [_ 3]
        (is (identical? value (proof/memoized :rainbow.proof/normal env [:bound 1]
                                            #(do (swap! normal-calls inc) value))))
        (proof/memoized ::other env [:bound 1] #(do (swap! other-calls inc) value)))
      (is (= 3 @normal-calls))
      (is (= 1 @other-calls) "Other memo kinds retain their existing policy"))))

(deftest ^:native-jvm real-normalization-values-and-kernel-checks-are-unchanged
  (let [env (direct-term-corpus/build-environment)
        declaration (first direct-term-corpus/proofs)
        expression (:type declaration)
        checked (kernel/check env (:value declaration) expression (set (:universes declaration)))]
    (with-node-budget 1
      (is (= (:term (kernel/normalize env expression)) (proof/normal env expression))))
    (is (= :checked (:status checked)))))
