(ns rainbow.or.lp-model
  "Derive an LP instance from a named description of the decision.

  `rainbow.or.lp-certificate` proves a statement about THE MATRIX IT IS GIVEN. If
  that matrix does not encode the customer's actual problem, the proof is
  immaculate and irrelevant. That gap -- assurance level R4 -- is the thing
  standing between a kernel-checked certificate and a decision anyone should act
  on, and it is not closed by proving more theorems about matrices.

  What can be closed is the TRANSCRIPTION half of it. Today a caller hands over
  `[[4 5 0 0 0] ...]`, and nobody can audit that: an auditor knows their business
  rules, not their coefficient layout. Here the caller instead declares

    activities  -- what may be chosen, and what each is worth
    resources   -- what is consumed, how much of it exists, and by what

  and the matrix is DERIVED. The derivation is total and mechanical, so the step
  that used to be a person typing numbers becomes a function anyone can re-run.

  BE CLEAR ABOUT WHAT THIS DOES NOT DO. It does not prove the declaration is
  true of the world. No software can. It proves the matrix says what the
  declaration says -- and `explain` renders every coefficient back to the named
  fact it came from, so the remaining human judgement is made against sentences
  about resources and activities rather than against a grid of numbers. That is
  a smaller and far more checkable gap than the one it replaces."
  (:require [clojure.string :as string]
            [rainbow.or.lp-certificate :as certificate]))

(defn- activity-names [{:keys [activities]}] (mapv :name activities))
(defn- resource-names [{:keys [resources]}] (mapv :name resources))

(defn- consumption
  "How much of `resource` one unit of `activity` uses. Undeclared means none --
  stated here rather than left to a nil-punning accident downstream."
  [resource activity-name]
  (get (:consumption resource) activity-name 0))

(defn derive-instance
  "The LP instance this description denotes.

  One row per resource, one column per activity, in declared order. The order is
  part of the derivation and is preserved in `explain`, so a reader never has to
  infer which row is which."
  [{:keys [activities resources plan prices] :as description}]
  (let [names (activity-names description)]
    {:matrix (mapv (fn [resource] (mapv #(consumption resource %) names)) resources)
     :capacities (mapv :capacity resources)
     :margins (mapv :margin activities)
     :plan (mapv #(get plan % 0) names)
     :prices (mapv #(get prices (:name %) 0) resources)}))

(defn explain
  "Every derived number rendered back to the declaration it came from.

  This is the artifact an auditor reads. It is deliberately prose about named
  resources and activities, because that is what a person can be wrong about in
  a way they will notice."
  [{:keys [activities resources] :as description}]
  (let [names (activity-names description)]
    (concat
     (for [a activities]
       (str "activity '" (:name a) "' is worth " (:margin a) " per unit"))
     (for [r resources]
       (str "resource '" (:name r) "' has capacity " (:capacity r)
            ", consumed per unit by "
            (string/join ", "
                         (for [n names]
                           (str n " x" (consumption r n)))))))))

(defn- undeclared-activities
  "Consumption entries naming an activity that does not exist. A typo here would
  otherwise vanish silently into a zero column."
  [{:keys [resources] :as description}]
  (let [known (set (activity-names description))]
    (for [r resources
          n (keys (:consumption r))
          :when (not (known n))]
      {:resource (:name r) :unknown-activity n})))

(def ^:private description-keys #{:activities :resources :plan :prices})
(def ^:private activity-keys #{:name :margin})
(def ^:private resource-keys #{:name :capacity :consumption})

(defn- unknown-keys
  "B-20261104-1: a key the derivation does not read (a misspelt :plan, :margin or
  :consumption) would be dropped, leaving a zero plan, a missing margin or a zero
  column. Each is {:key :nearest :message}."
  [{:keys [activities resources] :as description}]
  (let [entries (fn [xs label known]
                  (when (sequential? xs)
                    (keep (fn [[i x]] (when (map? x) (certificate/unknown-key x known "key" (str label " " i))))
                          (map-indexed vector xs))))]
    (vec (concat (when (map? description)
                   (some-> (certificate/unknown-key description description-keys "description key") vector))
                 (entries activities "activity" activity-keys)
                 (entries resources "resource" resource-keys)))))

(defn- type-faults
  "B-20261116-3: a field of the wrong type made check-description throw a raw
  ClassCastException (keys of a vector :plan, :prices or :consumption) or
  IllegalArgumentException (empty? of a number) instead of refusing. Each fault is
  {:fault :detail :message}; the checks that read these fields run only when there is
  none."
  [description]
  (if-not (map? description)
    [{:fault :description-not-a-map
      :message (str "A description is a map {:activities [..] :resources [..] :plan {..} :prices {..}}, not "
                    (pr-str description) ".")}]
    (let [{:keys [activities resources plan prices]} description
          sequence-fault (fn [fault field value shape]
                           (when-not (or (nil? value) (sequential? value))
                             {:fault fault :detail [field]
                              :message (str (pr-str field) " must be a vector of maps " shape ", not "
                                            (pr-str value) ".")}))
          entry-fault (fn [fault label xs shape]
                        (when (sequential? xs)
                          (let [bad (vec (keep-indexed (fn [i x] (when-not (map? x) i)) xs))]
                            (when (seq bad)
                              {:fault fault :detail bad
                               :message (str label " " (string/join ", " bad) " must be a map " shape
                                             ", not " (pr-str (nth xs (first bad))) ".")}))))
          map-fault (fn [fault field value example]
                      (when-not (or (nil? value) (map? value))
                        {:fault fault :detail [field]
                         :message (str (pr-str field) " must be a map " example ", not " (pr-str value)
                                       (when (and (= :plan field) (sequential? value))
                                         "; the vector :plan in column order is what derive-instance returns, while a description names each activity")
                                       ".")}))
          first-name (fn [xs fallback]
                       (pr-str (or (when (sequential? xs) (some #(when (map? %) (:name %)) xs)) fallback)))
          bad-consumption (when (sequential? resources)
                            (vec (keep-indexed (fn [i r]
                                                 (when (and (map? r) (some? (:consumption r))
                                                            (not (map? (:consumption r))))
                                                   i))
                                               resources)))]
      (vec (remove nil?
                   [(sequence-fault :activities-not-a-vector :activities activities "{:name :margin}")
                    (sequence-fault :resources-not-a-vector :resources resources "{:name :capacity :consumption}")
                    (entry-fault :activity-not-a-map "activity" activities "{:name :margin}")
                    (entry-fault :resource-not-a-map "resource" resources "{:name :capacity :consumption}")
                    (when (seq bad-consumption)
                      (let [i (first bad-consumption)]
                        {:fault :consumption-not-a-map :detail bad-consumption
                         :message (str ":consumption of resource " i " (" (pr-str (:name (nth resources i)))
                                       ") must be a map from activity name to units used, such as {"
                                       (first-name activities "a") " 1}, not "
                                       (pr-str (:consumption (nth resources i))) ".")}))
                    (map-fault :plan-not-a-map :plan plan
                               (str "from activity name to units, such as {" (first-name activities "a") " 1}"))
                    (map-fault :prices-not-a-map :prices prices
                               (str "from resource name to price, such as {" (first-name resources "r") " 1}"))])))))

(defn- duplicate-name-faults
  "B-20261116-4: two activities (or resources) with one name are two columns (rows)
  that every plan, consumption (price) entry naming it fills alike, so the bound is
  reported for a plan the description does not state."
  [description]
  (let [repeated (fn [names] (vec (distinct (filter (comp #(< 1 %) (frequencies names)) names))))
        activities (repeated (activity-names description))
        resources (repeated (resource-names description))]
    (cond-> []
      (seq activities)
      (conj {:fault :duplicate-activity-name :detail activities
             :message (str "activity names must be distinct, but " (string/join ", " (map pr-str activities))
                           " names more than one activity, so a plan or consumption entry for it fills every one of their columns.")})
      (seq resources)
      (conj {:fault :duplicate-resource-name :detail resources
             :message (str "resource names must be distinct, but " (string/join ", " (map pr-str resources))
                           " names more than one resource, so a price for it applies to every one of their rows.")}))))

(defn check-description
  "Structural faults a derivation would otherwise absorb without complaint, or
  could not read at all.

  Returns a vector of {:fault <keyword> ...}, empty when there is none. A field of the
  wrong type (:description-not-a-map, :activities-not-a-vector, :resources-not-a-vector,
  :activity-not-a-map, :resource-not-a-map, :consumption-not-a-map, :plan-not-a-map,
  :prices-not-a-map) is reported with its :message and stops the other checks;
  otherwise :no-activities, :no-resources, :duplicate-activity-name,
  :duplicate-resource-name, :consumption-names-unknown-activity,
  :plan-names-unknown-activity and :price-names-unknown-resource. An :unknown-key fault
  comes first whenever there is one.

  Example:
    (check-description {:activities [{:name \"a\" :margin 1}]
                        :resources [{:name \"r\" :capacity 4 :consumption {\"a\" 1}}]
                        :plan [3]})
    ;; => [{:fault :plan-not-a-map :detail [:plan] :message \":plan must be a map ...\"}]"
  [description]
  (let [;; destructuring reads a list as key-value pairs, and an odd-length one throws
        unknown (when (map? description) (unknown-keys description))
        unknown-fault (when (seq unknown) [{:fault :unknown-key :detail unknown}])
        types (type-faults description)]
    (if (seq types)
      (into (vec unknown-fault) types)
      (let [{:keys [activities resources plan prices]} description
            known (set (activity-names description))
            stray (undeclared-activities description)]
        (cond-> (vec unknown-fault)
          (empty? activities) (conj {:fault :no-activities})
          (empty? resources) (conj {:fault :no-resources})
          true (into (duplicate-name-faults description))
          (seq stray) (conj {:fault :consumption-names-unknown-activity :detail (vec stray)})
          (seq (remove known (keys plan)))
          (conj {:fault :plan-names-unknown-activity
                 :detail (vec (remove known (keys plan)))})
          (seq (remove (set (resource-names description)) (keys prices)))
          (conj {:fault :price-names-unknown-resource
                 :detail (vec (remove (set (resource-names description)) (keys prices)))}))))))

(defn bound-described
  "Prove a bound for a DESCRIPTION rather than for a matrix.

  Refuses a malformed description before any kernel work, because a fault there
  -- a consumption entry naming an activity that does not exist, say -- would
  otherwise be absorbed into a zero column and certified as if intended.

  The result carries `:description` and `:explanation` beside the usual
  certificate fields. That is the point: the audit trail then contains the
  business facts the matrix was derived from, so a reader checks sentences about
  resources rather than a grid, and can re-run the derivation themselves."
  ([checked-environment description] (bound-described checked-environment description nil))
  ([checked-environment description options]
   (let [faults (check-description description)]
     (if (seq faults)
       {:status :rejected
        :error/category :lp-model/malformed-description
        :message (str "The description has faults that would silently change the "
                      "derived instance: " (pr-str (mapv :fault faults))
                      (apply str (for [{:keys [message]} (:detail (first (filter #(= :unknown-key (:fault %)) faults)))]
                                   (str " " message)))
                      ;; B-20261116-3, -4: a type or duplicate-name fault says what to write
                      (apply str (for [{:keys [message]} faults :when message]
                                   (str " " message))))
        :faults faults}
       (let [instance (derive-instance description)
             result (certificate/bound checked-environment instance options)]
         (assoc result
                :description description
                :explanation (vec (explain description))))))))
