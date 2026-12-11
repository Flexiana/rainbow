(ns rainbow.or.lp-model-test
  "The derivation must reproduce a hand-written instance EXACTLY, or it is not a
  substitute for one -- it is a second thing to keep in sync."
  (:require [clojure.string :as string]
            [clojure.test :refer [deftest is testing]]
            [rainbow.checkpoint :as checkpoint]
            [rainbow.math.rational.signed.decide-order :as decide-order]
            [rainbow.math.rational.signed.lp-duality-on :as lp-on]
            [rainbow.or.lp-model :as model]))

;; the order-acceptance instance from lp_certificate_test, stated as the
;; business facts it came from rather than as a grid
(def order-acceptance-description
  {:activities [{:name "order-A" :margin 8}
                {:name "order-B" :margin 6}
                {:name "rush-job" :margin 9}
                {:name "setup"    :margin -2}]
   :resources [{:name "machine-hours" :capacity 10
                :consumption {"order-A" 4 "order-B" 5}}
               {:name "finishing-hours" :capacity 8
                :consumption {"rush-job" 6}}
               {:name "order-A-limit" :capacity 1 :consumption {"order-A" 1}}
               {:name "order-B-limit" :capacity 1 :consumption {"order-B" 1}}
               {:name "rush-job-limit" :capacity 1 :consumption {"rush-job" 1}}
               {:name "rush-needs-setup" :capacity 0
                :consumption {"rush-job" 1 "setup" -1}}
               {:name "setup-limit" :capacity 1 :consumption {"setup" 1}}]
   :plan {"order-A" 1 "order-B" 1 "rush-job" 1 "setup" 1}
   :prices {"rush-job-limit" 8 "order-A-limit" 6 "order-B-limit" 9}})

(deftest the-derivation-reproduces-the-hand-written-instance
  (testing "matrix, capacities and margins come out exactly as written by hand"
    (let [derived (model/derive-instance order-acceptance-description)]
      (is (= [[4 5 0 0] [0 0 6 0] [1 0 0 0] [0 1 0 0]
              [0 0 1 0] [0 0 1 -1] [0 0 0 1]]
             (:matrix derived)))
      (is (= [10 8 1 1 1 0 1] (:capacities derived)))
      (is (= [8 6 9 -2] (:margins derived)))
      (is (= [1 1 1 1] (:plan derived)))))
  (testing "undeclared consumption is zero, and that is stated not stumbled into"
    ;; 'setup' consumes nothing from machine-hours, so column 4 of row 0 is 0
    (is (= 0 (get-in (model/derive-instance order-acceptance-description)
                     [:matrix 0 3])))))

(deftest every-coefficient-traces-back-to-a-named-fact
  (testing "the explanation names each activity's worth and each resource's use"
    (let [lines (model/explain order-acceptance-description)]
      (is (= 11 (count lines)) "four activities and seven resources")
      (is (some #(string/includes? % "activity 'order-A' is worth 8") lines))
      (is (some #(and (string/includes? % "resource 'machine-hours'")
                      (string/includes? % "capacity 10")
                      (string/includes? % "order-A x4")) lines))
      ;; the batch-linking row is the one a reader most needs rendered in words
      (is (some #(and (string/includes? % "rush-needs-setup")
                      (string/includes? % "setup x-1")) lines)))))

(deftest typos-that-would-vanish-into-a-zero-column-are-caught
  (testing "consumption naming an activity that does not exist"
    (let [faults (model/check-description
                  (update-in order-acceptance-description [:resources 0 :consumption]
                             assoc "order-C" 3))]
      (is (= [:consumption-names-unknown-activity] (mapv :fault faults)))
      (is (= [{:resource "machine-hours" :unknown-activity "order-C"}]
             (:detail (first faults))))))
  (testing "a plan naming an activity that does not exist"
    (let [faults (model/check-description
                  (assoc-in order-acceptance-description [:plan "order-Z"] 1))]
      (is (= [:plan-names-unknown-activity] (mapv :fault faults)))))
  (testing "a well-formed description has no faults"
    (is (= [] (model/check-description order-acceptance-description)))))

;; ---- the description reaching the kernel ------------------------------------

(def base
  (delay
    (let [checkpoint (checkpoint/load-checkpoint
                      "artifacts/ahof/d63-eligibility-traces/checkpoint.edn.gz")]
      (when-not (= :replayed (:status checkpoint))
        (throw (ex-info "D63 checkpoint rejected" {:checkpoint checkpoint})))
      (-> (:environment checkpoint)
          lp-on/extend-environment
          decide-order/extend-environment))))

(deftest a-description-is-certified-and-carries-its-own-explanation
  (testing "business facts in, kernel-checked bound out"
    (let [result (model/bound-described
                  @base
                  (assoc order-acceptance-description
                         ;; read off the source instance, not retyped from
                         ;; memory: prices [0 0 8 6 9 0 0] over resources in
                         ;; declared order maps order-A-limit 8, order-B-limit
                         ;; 6, rush-job-limit 9
                         :prices {"machine-hours" 0 "finishing-hours" 0
                                  "order-A-limit" 8 "order-B-limit" 6
                                  "rush-job-limit" 9 "rush-needs-setup" 0
                                  "setup-limit" 0})
                  {:alias 'optimization/described-bound})]
      (is (= :bounded (:status result)))
      ;; the audit trail carries the facts, not just the numbers
      (is (= (:activities order-acceptance-description)
             (:activities (:description result))))
      (is (= (:resources order-acceptance-description)
             (:resources (:description result))))
      (is (some #(re-find #"machine-hours" %) (:explanation result)))
      (is (contains? result :audit/id)))))

(deftest a-malformed-description-is-refused-before-any-kernel-work
  (testing "a misspelled activity is a refusal, not a silent zero column"
    (let [result (model/bound-described
                  @base
                  (update-in order-acceptance-description [:resources 0 :consumption]
                             assoc "order-C" 3)
                  {:alias 'optimization/malformed-described})]
      (is (= :rejected (:status result)))
      (is (= :lp-model/malformed-description (:error/category result)))
      (is (= [:consumption-names-unknown-activity] (mapv :fault (:faults result)))))))

(deftest a-key-the-derivation-does-not-read-is-a-fault
  ;; B-20261104-1: a misspelt :plan, :margin or :consumption was dropped by derive-instance, leaving a
  ;; zero plan, a missing margin or a zero column
  (doseq [[label description detail]
          [["misspelt :plan" (-> order-acceptance-description (dissoc :plan) (assoc :plna {"order-A" 1}))
            "unknown description key :plna; did you mean :plan?"]
           ["misspelt :margin" (assoc-in order-acceptance-description [:activities 1] {:name "order-B" :margn 6})
            "unknown key :margn in activity 1; did you mean :margin?"]
           ["misspelt :consumption" (update-in order-acceptance-description [:resources 0] #(-> % (dissoc :consumption) (assoc :consumtion {"order-A" 4})))
            "unknown key :consumtion in resource 0; did you mean :consumption?"]]]
    (testing label
      (let [faults (model/check-description description)
            result (model/bound-described nil description {:alias 'optimization/unknown-key-described})]
        (is (= [:unknown-key] (mapv :fault faults)))
        (is (= :lp-model/malformed-description (:error/category result)))
        (is (string/includes? (:message result) detail) (:message result)))))
  (testing "control: the description spelt right has no fault"
    (is (= [] (model/check-description order-acceptance-description)))))

(deftest a-field-of-the-wrong-type-is-a-fault-not-an-exception
  ;; B-20261116-3 (W47 review, slice A): check-description called keys on a vector :plan, :prices or
  ;; :consumption and threw a raw ClassCastException; bound-described has no try
  (doseq [[label description fault message]
          [["the reviewer's scenario: a vector :plan"
            {:activities [{:name "a" :margin 1}]
             :resources [{:name "r" :capacity 4 :consumption {"a" 1}}]
             :plan [3]}
            :plan-not-a-map ":plan must be a map from activity name to units, such as {\"a\" 1}, not [3]; the vector :plan in column order is what derive-instance returns"]
           ["the derived vector :plan handed back" (assoc order-acceptance-description :plan [1 1 1 1])
            :plan-not-a-map ":plan must be a map from activity name to units, such as {\"order-A\" 1}, not [1 1 1 1]"]
           ["a vector :prices" (assoc order-acceptance-description :prices [0 0 8 6 9 0 0])
            :prices-not-a-map ":prices must be a map from resource name to price, such as {\"machine-hours\" 1}, not [0 0 8 6 9 0 0]."]
           ["a vector :consumption" (assoc-in order-acceptance-description [:resources 1 :consumption] [1 2])
            :consumption-not-a-map ":consumption of resource 1 (\"finishing-hours\") must be a map from activity name to units used, such as {\"order-A\" 1}, not [1 2]."]
           ["a number for :activities" (assoc order-acceptance-description :activities 5)
            :activities-not-a-vector ":activities must be a vector of maps {:name :margin}, not 5."]
           ["a map for :resources" (assoc order-acceptance-description :resources {:name "machine-hours" :capacity 10})
            :resources-not-a-vector ":resources must be a vector of maps {:name :capacity :consumption}, not "]
           ["a string activity" (assoc-in order-acceptance-description [:activities 2] "rush-job")
            :activity-not-a-map "activity 2 must be a map {:name :margin}, not \"rush-job\"."]
           ["a number resource" (assoc-in order-acceptance-description [:resources 0] 10)
            :resource-not-a-map "resource 0 must be a map {:name :capacity :consumption}, not 10."]
           ["a vector description" [order-acceptance-description]
            :description-not-a-map "A description is a map {:activities [..] :resources [..] :plan {..} :prices {..}}, not ["]
           ["an odd-length list description" '(:activities [] :resources)
            :description-not-a-map "A description is a map"]]]
    (testing label
      (let [faults (model/check-description description)
            result (model/bound-described nil description {:alias 'optimization/wrong-type-described})]
        (is (= [fault] (mapv :fault faults)))
        (is (= [:rejected :lp-model/malformed-description [fault]]
               [(:status result) (:error/category result) (mapv :fault (:faults result))]))
        (is (string/includes? (:message result) message) (:message result)))))
  (testing "a misspelt key is still reported, before the type fault"
    (is (= [:unknown-key :plan-not-a-map]
           (mapv :fault (model/check-description (assoc order-acceptance-description :plan [1] :prics {}))))))
  (testing "control: an absent :plan, :prices or :consumption is not a fault (it reads as zero)"
    (is (= [] (model/check-description (dissoc order-acceptance-description :plan :prices))))
    (is (= [] (model/check-description (update-in order-acceptance-description [:resources 6] dissoc :consumption))))))

;; B-20261116-4 (W47 review, slice A): two activities named "chairs" made two columns that the one plan
;; entry and the one consumption entry both filled, and the bound was reported for that derived plan
(def ^:private two-chairs
  {:activities [{:name "chairs" :margin 3} {:name "chairs" :margin 5}]
   :resources [{:name "wood" :capacity 10 :consumption {"chairs" 1}}]
   :plan {"chairs" 5}})

(deftest a-name-declared-twice-is-a-fault
  (testing "the reviewer's scenario: one plan entry for two columns"
    (is (= {:matrix [[1 1]] :margins [3 5] :plan [5 5]}
           (select-keys (model/derive-instance two-chairs) [:matrix :margins :plan]))
        "what the derivation makes of it: a plan of 5 + 5 chairs, stated as 5")
    (let [faults (model/check-description two-chairs)
          result (model/bound-described nil two-chairs {:alias 'optimization/duplicate-described})]
      (is (= [{:fault :duplicate-activity-name :detail ["chairs"]}] (mapv #(dissoc % :message) faults)))
      (is (= [:rejected :lp-model/malformed-description] ((juxt :status :error/category) result)))
      (is (string/includes? (:message result) "activity names must be distinct, but \"chairs\" names more than one activity") (:message result))))
  (testing "two resources with one name: one price for both rows"
    (let [description (update order-acceptance-description :resources conj
                              {:name "machine-hours" :capacity 3 :consumption {"setup" 1}})
          faults (model/check-description description)]
      (is (= [{:fault :duplicate-resource-name :detail ["machine-hours"]}] (mapv #(dissoc % :message) faults)))
      (is (string/includes? (:message (model/bound-described nil description {:alias 'optimization/duplicate-resource}))
                            "a price for it applies to every one of their rows"))))
  (testing "both, each name reported once however often it repeats"
    (is (= [[:duplicate-activity-name ["chairs"]] [:duplicate-resource-name ["wood"]]]
           (mapv (juxt :fault :detail)
                 (model/check-description (-> two-chairs
                                              (update :activities conj {:name "chairs" :margin 1})
                                              (update :resources conj {:name "wood" :capacity 1})))))))
  (testing "control: distinct names have no fault"
    (is (= [] (model/check-description (assoc-in two-chairs [:activities 1 :name] "tables"))))
    (is (= [] (model/check-description order-acceptance-description)))))
