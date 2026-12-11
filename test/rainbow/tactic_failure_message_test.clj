(ns rainbow.tactic-failure-message-test
  "B-20261105-6: a tactic failure explains itself. tactic/run adds :failure/message naming the
  focused goal by alias (printed by rainbow.render) next to the unchanged data keys, and refuses
  a value that is not a tactic instead of returning nil."
  (:require [clojure.string :as string]
            [clojure.test :refer :all]
            [rainbow.environment :as environment]
            [rainbow.math.logic.equality :as equality]
            [rainbow.proof :as proof]
            [rainbow.tactic :as tactic]))

(defn- substitution-state []
  (let [environment (equality/build-environment)
        target (:rainbow/type (environment/declaration
                               environment (environment/resolve-id environment 'equality/substitution)))]
    (:state (proof/start environment target {:universes ['u]}))))

(defn- unreadable? [message]
  (or (string/includes? message "sha256:") (string/includes? message "[:bound")))

(deftest failure-message-names-the-root-goal-by-alias
  (let [state (substitution-state)
        result (tactic/run state (tactic/reflexivity))
        {:failure/keys [message] :as failure} (:failure result)]
    (is (= :failure (:status result)))
    (is (= {:failure/category :tactic/target-not-equality
            :failure/tactic :reflexivity
            :failure/detail {:target (:goal/target (proof/current-goal state))}}
           (dissoc failure :failure/message))
        "the data keys existing callers read are unchanged")
    (is (string? message))
    (is (string/includes? message "reflexivity failed (:tactic/target-not-equality)"))
    (is (string/includes? message "Goal g-0"))
    (is (string/includes? message "x₂ = x₃") "equality/Eq is printed by its notation, not its content id")
    (is (string/includes? message "Sort u"))
    (is (not (unreadable? message)) message)))

(deftest failure-message-names-context-hypotheses
  (let [introduced (:state (tactic/run (substitution-state) (tactic/repeat (tactic/intro) {:max 6})))
        result (tactic/run introduced (tactic/intro))
        {:failure/keys [message] :as failure} (:failure result)]
    (is (= {:failure/category :tactic/target-not-pi
            :failure/tactic :intro
            :failure/detail {:target [:app [:bound 1] [:bound 3]]}}
           (dissoc failure :failure/message)))
    (is (string/includes? message "intro failed (:tactic/target-not-pi)"))
    (is (string/includes? message "Goal g-6 (its 6 hypotheses are the first binders)"))
    (is (string/includes? message "h2 = h3") "the hypothesis h4 : x = y, by its names")
    (is (string/includes? message "→ h5 h3") "the goal P y, by its hypothesis names")
    (is (not (unreadable? message)) message)))

(deftest run-refuses-a-value-that-is-not-a-tactic
  (let [state (substitution-state)]
    (doseq [value [:intro 'intro nil {:tactic :intro}]]
      (let [result (tactic/run state value)]
        (is (= :failure (:status result)) (pr-str value))
        (is (= :tactic/not-a-tactic (get-in result [:failure :failure/category])) (pr-str value))
        (is (= :run (get-in result [:failure :failure/tactic])))
        (is (= state (:state result)) "the state is returned unchanged")
        (is (string/includes? (get-in result [:failure :failure/message]) "not a tactic"))))
    (is (string/includes? (get-in (tactic/run state :intro) [:failure :failure/message]) "call (tactic/intro)"))
    (testing "inside a combinator"
      (let [result (tactic/run state (tactic/then (tactic/intro) :intro))]
        (is (= :tactic/not-a-tactic (get-in result [:failure :failure/category])))
        (is (string/includes? (get-in result [:failure :failure/message]) "Goal g-1"))))))

(deftest run-refuses-an-uncalled-tactic-constructor
  ;; B-20261126-ux-3: a constructor passed without calling it (tactic/reflexivity, not
  ;; (tactic/reflexivity)) passed the fn? guard and was called with the state: reflexivity and
  ;; assumption threw a raw ArityException, and intro (whose one-argument arity is the name)
  ;; returned a bare function with no :status.
  (let [state (substitution-state)]
    (doseq [[constructor call] [[tactic/reflexivity "(tactic/reflexivity)"]
                                [tactic/assumption "(tactic/assumption)"]
                                [tactic/intro "(tactic/intro)"]
                                [tactic/exact "(tactic/exact expression)"]]]
      (let [result (try (tactic/run state constructor)
                        (catch Throwable error {:threw (str (class error) ": " (.getMessage error))}))
            message (str (get-in result [:failure :failure/message]))]
        (is (= :failure (:status result)) (pr-str (if (map? result) (dissoc result :state) result)))
        (is (= :tactic/not-a-tactic (get-in result [:failure :failure/category])) call)
        (is (= :run (get-in result [:failure :failure/tactic])) call)
        (is (= state (:state result)) "the state is returned unchanged")
        (is (string/includes? message (str "call " call)) message)
        (is (string/includes? message "not called") message)
        (is (not (string/includes? message "#object")) "the constructor is named, not printed as an object")))
    (testing "inside a combinator and through run*"
      (is (= :tactic/not-a-tactic
             (get-in (tactic/run state (tactic/then (tactic/intro) tactic/intro)) [:failure :failure/category])))
      (is (= :tactic/not-a-tactic (get-in (tactic/run* state tactic/reflexivity) [:failure :failure/category]))))
    (testing "a function that returns a function instead of a result"
      (let [result (tactic/run state (fn [_] (fn [_] nil)))]
        (is (= :tactic/not-a-tactic (get-in result [:failure :failure/category])))
        (is (= state (:state result)))
        (is (string/includes? (str (get-in result [:failure :failure/message])) "returned a function"))))
    (testing "a hand-written tactic, a function of a proof state, still runs"
      (is (= :progress (:status (tactic/run state (fn [s] (tactic/run* s (tactic/intro 'A))))))))))

(deftest run-on-a-nil-state-says-so
  (let [failure (:failure (tactic/run nil (tactic/intro)))]
    (is (= :tactic/no-goal (:failure/category failure)) "the category existing callers read is unchanged")
    (is (string/includes? (:failure/message failure) "the proof state is nil"))))

(deftest only-the-outermost-failure-is-rendered
  (let [state (substitution-state)
        chosen (tactic/run state (tactic/choice (tactic/reflexivity) (tactic/assumption)))]
    (is (string? (get-in chosen [:failure :failure/message])))
    (is (= 2 (count (get-in chosen [:failure :failure/detail :failures]))))
    (is (not-any? :failure/message (get-in chosen [:failure :failure/detail :failures]))))
  (testing "run* (the search's entry) returns the failure as data only"
    (let [result (tactic/run* (substitution-state) (tactic/reflexivity))]
      (is (= :tactic/target-not-equality (get-in result [:failure :failure/category])))
      (is (not (contains? (:failure result) :failure/message))))))
