(ns rainbow.bundle-claim-errors-test
  "A claim that names no declaration (B-20261102-10): proof-bundle refuses it, naming the alias,
  instead of recording {:id nil :axioms nil}; verify --bundle refuses a bundle that carries one
  instead of printing `null ... axiom-free`; and lein verify's row for a theorem id that is nil does
  not call it axiom-free."
  (:require [clojure.string :as string]
            [clojure.test :refer [deftest is testing]]
            [rainbow.checkpoint :as checkpoint]
            [rainbow.environment :as environment]
            [rainbow.history.direct-term-corpus :as corpus]
            [rainbow.main :as main]))

(def ^:private empty-env (environment/empty-environment))
(def ^:private checked-env (delay (corpus/build-environment)))
(def ^:private typo 'nnrat/add-zero-rigth)

(defn- bundle []
  (main/proof-bundle {:checkpoint "test-base" :modules []
                      :base-env empty-env :env @checked-env
                      :claims (map :name corpus/proofs)}))

(defn- replay-base [path]
  (assert (= "test-base" path))
  {:status :replayed :environment empty-env})

(defn- verify-text [b]
  (let [f (doto (java.io.File/createTempFile "bundle-claim" ".edn") .deleteOnExit)]
    (main/write-bundle! (str f) b)
    (with-redefs [checkpoint/load-checkpoint replay-base]
      (let [result (atom nil)
            text (with-out-str (reset! result (#'main/verify-bundles-main [(str f)])))]
        [@result text]))))

(deftest a-claim-that-names-nothing-is-refused-when-the-bundle-is-made
  (let [e (try (main/proof-bundle {:checkpoint "test-base" :modules []
                                   :base-env empty-env :env @checked-env
                                   :claims (concat (map :name corpus/proofs) [typo])})
               nil
               (catch clojure.lang.ExceptionInfo e e))]
    (is (some? e) "proof-bundle must refuse, not record {:id nil :axioms nil}")
    (when e
      (is (string/includes? (.getMessage e) (str typo)) (.getMessage e))
      (is (re-find #" -- Check the spelling" (.getMessage e)) (.getMessage e))
      (is (= [typo] (:claims (ex-data e))))))
  (testing "an id string that is not a declaration is refused the same way"
    (is (thrown-with-msg? clojure.lang.ExceptionInfo #"names no declaration"
                          (main/proof-bundle {:checkpoint "test-base" :modules []
                                              :base-env empty-env :env @checked-env
                                              :claims ["0000"]}))))
  (testing "claims that all resolve still make a bundle"
    (is (= (set (map :name corpus/proofs)) (set (keys (:claims (bundle))))))))

(deftest verify-refuses-a-bundle-that-records-a-claim-with-no-id
  ;; the shape a bundle made before the fix carries
  (let [b (assoc-in (bundle) [:claims typo] {:id nil :axioms nil})
        [ok text] (verify-text b)]
    (with-redefs [checkpoint/load-checkpoint replay-base]
      (is (false? (:ok? (main/check-bundle b)))))
    (is (false? ok))
    (is (re-find #"FAIL .* -- claim nnrat/add-zero-rigth records no declaration id" text) text)
    (is (not (re-find #"null" text)) text)
    (is (not (re-find #"add-zero-rigth +axiom-free" text)) text)))

(deftest verify-reports-a-claim-that-resolves-to-nothing-without-null
  ;; a recorded id, but the alias is not in the replayed environment (a hand-edited bundle)
  (let [id (environment/resolve-id @checked-env (:name (first corpus/proofs)))
        b (assoc-in (bundle) [:claims typo] {:id id :axioms #{}})
        [ok text] (verify-text b)]
    (is (false? ok))
    (is (not (re-find #"null" text)) text)
    (is (not (re-find #"add-zero-rigth +axiom-free" text)) text)
    (is (re-find #"unresolved nnrat/add-zero-rigth .*-- names no declaration in the replayed environment" text) text)))

;; A proof-module fixture whose theorem-ids names an alias it did not install.
(defn extend-environment [env] env)
(defn theorem-ids [_env] {typo nil})

(deftest a-nil-theorem-id-is-not-called-axiom-free
  (let [result (main/verify-namespace @checked-env 'rainbow.bundle-claim-errors-test)
        text (with-out-str (#'main/print-result result))]
    (is (= :alias-mismatch (-> result :theorems first :status)))
    (is (re-find #"FAIL" text) text)
    (is (not (re-find #"axiom-free" text)) text)
    (is (re-find #"add-zero-rigth +-- names no declaration" text) text)))
