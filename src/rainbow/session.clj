(ns rainbow.session
  "Validated persistence and cheap immutable checkpoints for proof sessions."
  (:require [clojure.edn :as edn]
            [rainbow.kernel :as kernel]
            [rainbow.persistence :as persistence]
            [rainbow.proof :as proof]
            [rainbow.term :as term]))

(def schema-version 1)

(defn checkpoint
  "Wraps the proof STATE (an immutable value, so this copies nothing) under LABEL, so it can be
  restored after trying other tactics. Returns {:rainbow/kind :proof-checkpoint
  :checkpoint/schema-version 1 :checkpoint/label label :checkpoint/session-id id
  :checkpoint/state state}.

  Example:
    (session/checkpoint state :after-intros)
    ;; => {:rainbow/kind :proof-checkpoint :checkpoint/label :after-intros :checkpoint/state state ...}"
  [state label]
  {:rainbow/kind :proof-checkpoint
   :checkpoint/schema-version schema-version
   :checkpoint/label label
   :checkpoint/session-id (:proof/session-id state)
   :checkpoint/state state})

(defn restore
  "The proof state stored in CHECKPOINT (a session/checkpoint result), exactly as it was saved;
  nil when CHECKPOINT holds none.

  Example:
    (= state (session/restore (session/checkpoint state :after-intros)))
    ;; => true"
  [checkpoint]
  (:checkpoint/state checkpoint))

(defn- partial-term? [value]
  (cond
    (proof/hole? value) (string? (second value))
    (not (vector? value)) false
    :else
    (case (first value)
      (:sort :bound :const) (term/term? value)
      :app (and (= 3 (count value))
                (partial-term? (second value))
                (partial-term? (nth value 2)))
      (:lam :pi) (and (= 4 (count value))
                      (term/term? (second value))
                      (partial-term? (nth value 2))
                      (contains? #{:explicit :implicit} (nth value 3)))
      :let (and (= 4 (count value))
                (term/term? (second value))
                (partial-term? (nth value 2))
                (partial-term? (nth value 3)))
      false)))

(defn- hole-ids [value]
  (cond
    (proof/hole? value) [(second value)]
    (vector? value) (mapcat hole-ids (rest value))
    :else []))

(defn- goal-well-formed? [environment universes goal]
  (let [context (:goal/context goal)
        target (:goal/target goal)]
    (and (string? (:goal/id goal))
         (vector? context)
         (every? #(and (symbol? (:goal/name %))
                       (term/term? (:goal/type %))
                       (contains? #{:explicit :implicit} (:goal/mode %)))
                 context)
         (term/term? target)
         (= :checked
            (:status
             (kernel/infer environment
                           (proof/close-over-context context target term/pi-term)
                           universes))))))

(defn validate-state
  "Checks that STATE is a well-formed proof state for ENVIRONMENT before it is trusted (used when
  a session is loaded): its kind and schema version, its :proof/session-id recomputed from the
  root goal, root context, universes and ENVIRONMENT, a well-formed partial term whose holes match
  the open goals one to one, unique goal ids, and every goal's context and target type-checking.
  Returns {:status :valid :state state-with-environment}, or {:status :rejected :error
  {:error/category ...}} with :session/not-proof-state, :session/state-schema,
  :session/identity-mismatch, :session/malformed-partial-term, :session/hole-goal-mismatch,
  :session/duplicate-goal-id or :session/invalid-goal.

  Example:
    (:status (session/validate-state env (:state (proof/start env target))))
    ;; => :valid"
  [environment state]
  (let [goals (:proof/goals state)
        goal-ids (mapv :goal/id goals)
        holes (vec (hole-ids (:proof/partial-term state)))
        universes (:proof/universes state)
        expected-session-id (proof/session-id environment
                                              (:proof/root-goal state)
                                              (:proof/root-context state)
                                              universes)]
    (cond
      (not= :proof-state (:rainbow/kind state))
      {:status :rejected :error {:error/category :session/not-proof-state}}

      (not= 1 (:proof/schema-version state))
      {:status :rejected :error {:error/category :session/state-schema}}

      (not= expected-session-id (:proof/session-id state))
      {:status :rejected :error {:error/category :session/identity-mismatch}}

      (not (partial-term? (:proof/partial-term state)))
      {:status :rejected :error {:error/category :session/malformed-partial-term}}

      (not= (frequencies goal-ids) (frequencies holes))
      {:status :rejected
       :error {:error/category :session/hole-goal-mismatch
               :goals goal-ids :holes holes}}

      (not= (count goal-ids) (count (distinct goal-ids)))
      {:status :rejected :error {:error/category :session/duplicate-goal-id}}

      (not-every? #(goal-well-formed? environment universes %) goals)
      {:status :rejected :error {:error/category :session/invalid-goal}}

      :else {:status :valid :state (assoc state :proof/environment environment)})))

(defn artifact
  "The serializable form of a proof session: {:rainbow.session/schema-version 1
  :rainbow.session/environment environment-artifact :rainbow.session/state state}, where the
  environment is replaced by its persistence artifact and removed from the state. session/save!
  writes this value; session/replay-artifact reads it back.

  Example:
    (:rainbow.session/schema-version (session/artifact state))
    ;; => 1"
  [state]
  {:rainbow.session/schema-version schema-version
   :rainbow.session/environment (persistence/environment-artifact
                                 (:proof/environment state))
   :rainbow.session/state (dissoc state :proof/environment)})

(defn save!
  "Writes the session/artifact of STATE as EDN to the file PATH (overwriting it). Returns
  {:status :saved :path path-string :session-id id :goals open-goal-count}; an I/O error is
  thrown, not returned.

  Example:
    (session/save! state \"/tmp/session.edn\")
    ;; => {:status :saved :path \"/tmp/session.edn\" ...}"
  [state path]
  (let [value (artifact state)]
    (spit path (str (pr-str value) "\n"))
    {:status :saved
     :path (str path)
     :session-id (:proof/session-id state)
     :goals (count (:proof/goals state))}))

(defn replay-artifact
  "Rebuilds a proof session from VALUE, a session/artifact map: checks the schema version,
  replays the environment artifact through the kernel, then runs session/validate-state on the
  stored state. Returns {:status :valid :state state}, or {:status :rejected :error
  {:error/category ...}} with :session/artifact-schema, :session/environment-rejected (with
  :cause) or a validate-state category.

  Example:
    (session/replay-artifact (assoc-in (session/artifact state) [:rainbow.session/state :proof/partial-term] [:hole \"not-a-goal\"]))
    ;; => {:status :rejected :error {:error/category :session/hole-goal-mismatch ...}}"
  [value]
  (if-not (= schema-version (:rainbow.session/schema-version value))
    {:status :rejected :error {:error/category :session/artifact-schema}}
    (let [environment-result (persistence/replay-artifact
                              (:rainbow.session/environment value))]
      (if-not (= :replayed (:status environment-result))
        {:status :rejected
         :error {:error/category :session/environment-rejected
                 :cause environment-result}}
        (validate-state (:environment environment-result)
                        (:rainbow.session/state value))))))

(defn load!
  "Reads a session saved by session/save! from the file PATH and replays it with
  session/replay-artifact, so the proof can continue in a fresh process. Returns
  {:status :valid :state state}, a replay-artifact rejection, or {:status :rejected :error
  {:error/category :session/malformed-artifact :class ...} :message ...} when reading, parsing
  or replaying the file throws.

  Example:
    (session/load! \"/tmp/session.edn\")
    ;; => {:status :valid :state {...}}"
  [path]
  (try
    (replay-artifact (edn/read-string (slurp path)))
    (catch Exception exception
      {:status :rejected
       :error {:error/category :session/malformed-artifact
               :class (str (class exception))}
       :message (.getMessage exception)})))
