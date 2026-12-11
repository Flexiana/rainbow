(ns rainbow.math.milestone-support-refusal-aliases-test
  "B-20261110-4: when the kernel refuses a spec, add-spec's ex-data names (:aliases) every constant
  of the refusal by its alias in the environment the spec was checked in. lein verify's FAIL line has
  only the environment the module was installed INTO, which lacks the declarations the module added
  itself; before the fix their content ids were printed (expected [:const \"sha256:d79b...\" []])."
  (:require [clojure.test :refer [deftest is testing]]
            [rainbow.environment :as environment]
            [rainbow.kernel :as kernel]
            [rainbow.math.milestone-support :as support]
            [rainbow.term :as term]))

(defn- add! [env declaration]
  (let [r (kernel/add-declaration env (assoc declaration :rainbow/dependencies
                                             (into (term/constants (:rainbow/type declaration))
                                                   (some-> (:rainbow/value declaration) term/constants))))]
    (assert (= :accepted (:status r)) (pr-str (dissoc r :environment)))
    (:environment r)))

(defn- module-base
  "What a module's extend-environment adds before its specs (the E2E probe rainbow.e2e-probe.refused):
  the axiom fixture/A : Prop, the opaque definition fixture/B := A -> A and the axiom fixture/b : B."
  [env]
  (let [prop (term/sort-term term/zero-level)
        env (add! env {:rainbow/kind :axiom :rainbow/aliases #{'fixture/A} :rainbow/type prop})
        a (term/constant (environment/resolve-id env 'fixture/A) [])
        env (add! env {:rainbow/kind :definition :rainbow/aliases #{'fixture/B} :rainbow/type prop
                       :rainbow/value (term/pi-term a a) :rainbow/transparency :opaque})]
    (add! env {:rainbow/kind :axiom :rainbow/aliases #{'fixture/b}
               :rainbow/type (term/constant (environment/resolve-id env 'fixture/B) [])})))

(defn- extend-module
  "A module's extend-environment: its own declarations, then the specs."
  [base specs]
  (support/extend-with (module-base base) :refusal-aliases-test specs))

(defn- thrown-data [f]
  (try (f) nil (catch clojure.lang.ExceptionInfo e (assoc (ex-data e) ::message (ex-message e)))))

(deftest a-refusal-names-the-declarations-the-module-installed-itself
  (let [base (environment/empty-environment)
        env (module-base base)
        a-id (environment/resolve-id env 'fixture/A)
        b-id (environment/resolve-id env 'fixture/B)
        data (thrown-data #(extend-module base [{:name 'fixture/a-holds :type [:const 'fixture/A []]
                                                 :value [:const 'fixture/b []]}]))]
    (testing "the fixture: the module's declarations are not in the base it was installed into"
      (is (and a-id b-id (not= a-id b-id)))
      (is (nil? (environment/declaration base a-id)))
      (is (nil? (environment/declaration base b-id))))
    (is (= "Milestone declaration rejected" (::message data)) (pr-str data))
    (is (= 'fixture/a-holds (:name data)))
    (is (= :kernel/invalid-declaration-value (get-in data [:result :error :error/category])))
    (is (= [:const a-id []] (get-in data [:result :error :cause :error :expected])) (pr-str (:result data)))
    (is (= [:const b-id []] (get-in data [:result :error :cause :error :actual])) (pr-str (:result data)))
    (testing "every constant of the refusal is named by its alias where the spec was checked"
      (is (= 'fixture/A (get (:aliases data) a-id)) (pr-str (:aliases data)))
      (is (= 'fixture/B (get (:aliases data) b-id)) (pr-str (:aliases data))))))

(deftest a-refusal-in-a-later-spec-names-an-earlier-spec-of-the-same-module
  (let [base (module-base (environment/empty-environment))
        specs [{:name 'fixture/b-holds :type [:const 'fixture/B []] :value [:const 'fixture/b []]}
               {:name 'fixture/a-holds-too :type [:const 'fixture/A []] :value [:const 'fixture/b-holds []]}]
        held-id (environment/resolve-id (support/extend-with base :refusal-aliases-test (take 1 specs)) 'fixture/b-holds)
        data (thrown-data #(support/extend-with base :refusal-aliases-test specs))]
    (is (= 'fixture/a-holds-too (:name data)) (pr-str data))
    (is (string? held-id))
    (is (nil? (environment/declaration base held-id)) "fixture/b-holds is installed by the specs, not the base")
    (is (= 'fixture/b-holds (get (:aliases data) held-id)) (pr-str (:aliases data)))
    (is (= 'fixture/A (get (:aliases data) (environment/resolve-id base 'fixture/A))) (pr-str (:aliases data)))))

(deftest an-elaboration-refusal-carries-aliases-too
  (let [data (thrown-data #(extend-module (environment/empty-environment)
                                          [{:name 'fixture/a-implies-a :type [:-> [:const 'fixture/A []] [:const 'fixture/A []]]
                                            :value [:fn [['p [:const 'fixture/A []]]] 'fixture-unbound-name]}]))]
    (is (= "Milestone expression failed elaboration" (::message data)) (pr-str data))
    (is (map? (:aliases data)) (pr-str data))))

(deftest an-accepted-spec-is-unchanged
  (let [env (extend-module (environment/empty-environment)
                           [{:name 'fixture/b-holds :type [:const 'fixture/B []] :value [:const 'fixture/b []]}])]
    (is (string? (environment/resolve-id env 'fixture/b-holds)))))
