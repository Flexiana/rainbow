(ns rainbow.verify-messages-test
  "lein verify, show and reproduce say what went wrong (B-20261105-2, B-20261105-7): verify names the
  declaration the kernel refused, with the kernel's reason and the expected and actual types by
  alias, and the theorem whose proof does not elaborate, with the unbound name; show reports a
  refused module as an install failure, not a classpath problem; a file path or a namespace spelt
  with underscores is answered with the namespace to name; a module with no theorems says why it
  fails."
  (:require [clojure.string :as string]
            [clojure.test :refer [deftest is testing]]
            [rainbow.checkpoint :as checkpoint]
            [rainbow.environment :as environment]
            [rainbow.fixtures.verify-refusals :as fixture]
            [rainbow.kernel :as kernel]
            [rainbow.main :as main]
            [rainbow.term :as term]))

(defn- add! [env declaration]
  (let [r (kernel/add-declaration env (assoc declaration :rainbow/dependencies
                                             (into (term/constants (:rainbow/type declaration))
                                                   (some-> (:rainbow/value declaration) term/constants))))]
    (assert (= :accepted (:status r)) (pr-str r))
    (:environment r)))

(defn- add-fixture-declarations
  "Two different propositions and a proof of the second: the axiom fixture/A : Prop, the opaque
  definition fixture/B := A -> A, and the axiom fixture/b : B. Ids are content addresses and aliases
  are not content, so two axioms A B : Prop would be ONE declaration with two aliases, and b would
  prove A as well."
  [env]
  (let [prop (term/sort-term term/zero-level)
        env (add! env {:rainbow/kind :axiom :rainbow/aliases #{'fixture/A} :rainbow/type prop})
        a (term/constant (environment/resolve-id env 'fixture/A) [])
        env (add! env {:rainbow/kind :definition :rainbow/aliases #{'fixture/B} :rainbow/type prop
                       :rainbow/value (term/pi-term a a) :rainbow/transparency :opaque})]
    (add! env {:rainbow/kind :axiom :rainbow/aliases #{'fixture/b}
               :rainbow/type (term/constant (environment/resolve-id env 'fixture/B) [])})))

(def ^:private base
  "The fixture declarations in the environment the module is installed into."
  (delay (add-fixture-declarations (environment/empty-environment))))

(def ^:private A [:const 'fixture/A []])

(def ^:private good
  [{:name 'fixture/b-holds :type [:const 'fixture/B []] :value [:const 'fixture/b []]}])

(def ^:private refused
  "Stated as A, proved by a proof of B."
  [{:name 'fixture/a-holds :type A :value [:const 'fixture/b []]}])

(def ^:private unbound
  "A proof that names a variable nothing binds."
  [{:name 'fixture/a-implies-a :type [:-> A A] :value [:fn [['p A]] 'fixture-unbound-name]}])

(defn- verify
  "lein verify's result and FAIL/OK text for the fixture module with these specs."
  [specs]
  (binding [fixture/*specs* specs]
    (let [r (main/verify-namespace @base 'rainbow.fixtures.verify-refusals)]
      [r (with-out-str (#'main/print-result r))])))

(deftest the-fixture-verifies-a-correct-theorem
  (is (= 3 (count (set (keep #(environment/resolve-id @base %) '[fixture/A fixture/B fixture/b]))))
      "fixture/A, fixture/B and fixture/b must be three different declarations")
  (let [[r text] (verify good)]
    (is (#'main/ok? r) text)
    (is (re-find #"^OK +rainbow\.fixtures\.verify-refusals \(1 theorems" text) text)))

(deftest a-refused-theorem-is-named-with-the-kernel-reason
  (let [[r text] (verify refused)]
    (is (not (#'main/ok? r)))
    (is (re-find #"^FAIL  rainbow\.fixtures\.verify-refusals -- fixture/a-holds is refused by the kernel: " text) text)
    (is (string/includes? text "Declaration value does not inhabit its type (:kernel/invalid-declaration-value)") text)
    (is (string/includes? text (str "Term does not inhabit expected type (:kernel/type-mismatch),"
                                    " expected fixture/A, actual fixture/B")) text)
    (is (string/includes? text "-- The module did not install; fix the error above or name another module.") text)
    (is (not (string/includes? text "Milestone")) text)
    (is (not (string/includes? text "sha256:")) text)))

(deftest a-refused-theorem-names-the-declarations-the-module-installed-itself
  ;; B-20261110-4: fixture/A and fixture/B are the module's own declarations, not the base's (E2E T-U71,
  ;; T-U73, rainbow.e2e-probe.refused); the FAIL line printed their content ids
  (binding [fixture/*declarations* add-fixture-declarations
            fixture/*specs* refused]
    (let [r (main/verify-namespace (environment/empty-environment) 'rainbow.fixtures.verify-refusals)
          text (with-out-str (#'main/print-result r))]
      (is (not (#'main/ok? r)))
      (is (re-find #"^FAIL  rainbow\.fixtures\.verify-refusals -- fixture/a-holds is refused by the kernel: " text) text)
      (is (string/includes? text (str "Term does not inhabit expected type (:kernel/type-mismatch),"
                                      " expected fixture/A, actual fixture/B")) text)
      (is (not (string/includes? text "sha256:")) text))
    (with-redefs [checkpoint/load-checkpoint (constantly {:status :replayed :environment (environment/empty-environment)})]
      (let [text (with-out-str (#'main/show-main ["fixture/a-holds" "rainbow.fixtures.verify-refusals"]))]
        (is (re-find #"^FAIL show fixture/a-holds -- rainbow\.fixtures\.verify-refusals did not install:" text) text)
        (is (string/includes? text "expected fixture/A, actual fixture/B") text)
        (is (not (string/includes? text "sha256:")) text)))))

(deftest a-proof-that-does-not-elaborate-names-the-theorem-and-the-unbound-name
  (let [[r text] (verify unbound)]
    (is (not (#'main/ok? r)))
    (is (re-find (re-pattern (str "^FAIL  rainbow\\.fixtures\\.verify-refusals -- the proof of fixture/a-implies-a"
                                  " does not elaborate: Unknown term name \\(:elaborate/unknown-name\\),"
                                  " name fixture-unbound-name -- The module did not install"))
                 text)
        text)
    (is (not (string/includes? text "Milestone")) text)))

(deftest show-reports-a-refused-module-as-an-install-failure
  (with-redefs [checkpoint/load-checkpoint (constantly {:status :replayed :environment @base})]
    (binding [fixture/*specs* refused]
      (let [result (atom nil)
            text (with-out-str (reset! result (#'main/show-main ["fixture/a-holds" "rainbow.fixtures.verify-refusals"])))]
        (is (false? @result))
        (is (re-find (re-pattern (str "^FAIL show fixture/a-holds -- rainbow\\.fixtures\\.verify-refusals did not install:"
                                      " fixture/a-holds is refused by the kernel: "))
                     text)
            text)
        (is (string/includes? text "expected fixture/A, actual fixture/B") text)
        (is (string/includes? text "-- Fix the declaration named above, or name another module.") text)
        (is (not (string/includes? text "classpath")) text)
        (is (not (string/includes? text "Milestone")) text)))))

(deftest a-file-path-is-answered-with-its-namespace
  (doseq [[path ns] [["src/rainbow/math/finite/rational_argmax.clj" "rainbow.math.finite.rational-argmax"]
                     ["src/rainbow/milestones/ahof_bisection.clj" "rainbow.milestones.ahof-bisection"]
                     ["test/rainbow/fixtures/verify_refusals.clj" "rainbow.fixtures.verify-refusals"]
                     ["src/rainbow/no/such_module.clj" "rainbow.no.such-module"]]]
    (testing path
      (let [expected (str "a file path, not a namespace -- Name its namespace instead: " ns)]
        (is (= expected (:error (main/verify-namespace (environment/empty-environment) (symbol path)))))
        (is (= expected (:error (main/reproduce-milestone (symbol path)))))))))

(deftest an-underscored-namespace-is-answered-with-the-hyphenated-one
  (let [expected (str "no namespace is named rainbow.fixtures.verify_refusals; namespace names use hyphens where"
                      " file names use underscores -- Name rainbow.fixtures.verify-refusals instead.")]
    (is (= expected (:error (main/verify-namespace (environment/empty-environment) 'rainbow.fixtures.verify_refusals))))
    (is (= expected (:error (main/reproduce-milestone 'rainbow.fixtures.verify_refusals))))))

(deftest a-module-with-no-theorems-says-why-it-fails
  (let [[r text] (verify [])]
    (is (not (#'main/ok? r)))
    (is (= (str "FAIL  rainbow.fixtures.verify-refusals -- installed, but its theorem-ids names no theorems, so"
                " there is nothing to re-check -- List the module's theorems in theorem-ids, or name another module.\n")
           text))))
