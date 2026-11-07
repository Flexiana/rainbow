(ns rainbow.or.lp-unknown-keys-test
  "B-20261104-1 (nightly E2E 2026-11-04, T-N24 and T-N28). Every reader of an LP instance or
  certificate took the keys it knew and dropped the rest without a word, so a misspelt optional key
  changed the LP that was certified: `lein lp-view` with `:sence :minimize` printed `certified 6` for
  the maximize problem, and with `:equality` for :equalities it dropped the row x1 + x2 = 10 and
  certified plan [0 0] optimal. Each entry point now refuses a key it does not read, naming it and
  the nearest known key; each test pairs the misspelling with the correctly spelt control."
  (:require [clojure.java.io :as io]
            [clojure.string :as string]
            [clojure.test :refer [deftest is testing]]
            [rainbow.checkpoint :as checkpoint]
            [rainbow.math.rational.signed.decide-order :as decide-order]
            [rainbow.math.rational.signed.lp-duality-on :as lp-on]
            [rainbow.or.lp-certificate :as lp]
            [rainbow.view.lp :as lp-view]))

(def ^:private env
  (delay (-> (:environment (checkpoint/load-checkpoint "artifacts/ahof/d63-eligibility-traces/checkpoint.edn.gz"))
             lp-on/extend-environment decide-order/extend-environment)))

;; E06: maximize 2*x0 - x1 s.t. x0 + x1 <= 4, x0 <= 3; optimum x = (3, 0), y = (0, 2), objective 6
(def ^:private good {:matrix [[1 1] [1 0]] :capacities [4 3] :margins [2 -1] :plan [3 0] :prices [0 2]})
;; minimize 2*x1 + 5*x2 s.t. x1 <= 6, x1 + x2 = 10; optimum (6, 4), cost 32
(def ^:private blend
  {:sense :minimize :matrix [[1 0]] :capacities [6] :equalities [{:row [1 1] :value 10}]
   :equality-prices [-5] :margins [2 5] :plan [6 4] :prices [3]})
;; T-N28: the blend with :equality for :equalities and a plan that breaks x1 + x2 = 10
(def ^:private dropped-row
  {:sense :minimize :matrix [[1 0]] :capacities [6] :equality [{:row [1 1] :value 10}] :margins [2 5]
   :plan [0 0] :prices [0]})

(defn- unknown [r] (select-keys r [:status :error/category :field :key :nearest]))

;; ---- rainbow.or.lp-certificate: shape-problem, certify, bound, preflight, standard-form ----------

(deftest shape-problem-refuses-a-key-it-does-not-read
  (doseq [[label data field k nearest]
          [["misspelt :sense (T-N24)" (assoc good :sence :minimize) :instance :sence :sense]
           ["misspelt :equalities (T-N28)" dropped-row :instance :equality :equalities]
           ["misspelt certificate key" (-> good (dissoc :prices) (assoc :price [0 2])) :instance :price :prices]
           ["misspelt :equality-prices" (-> blend (dissoc :equality-prices) (assoc :equality-price [-5])) :instance :equality-price :equality-prices]
           ["misspelt key in an equality" (assoc blend :equalities [{:row [1 1] :vaule 10}]) :equalities :vaule :value]]]
    (testing label
      (let [r (lp/shape-problem data)]
        (is (= {:status :rejected :error/category :lp-certificate/unknown-key :field field :key k :nearest nearest}
               (unknown r)))
        (is (string/includes? (str (:message r)) (str "unknown key " k)) (:message r))
        (is (string/includes? (str (:message r)) (str "did you mean " nearest "?")) (:message r)))))
  (testing "controls: the documented keys, spelt right, have no shape problem"
    (doseq [data [good blend (assoc good :sense :maximize) (assoc good :sense :minimize)]]
      (is (nil? (lp/shape-problem data)) (pr-str data)))))

(deftest certify-and-bound-refuse-a-misspelt-key-before-any-kernel-work
  (testing "T-N28: :equality dropped the row, so plan [0 0] was certified optimal at cost 0"
    (let [before (with-redefs [lp/shape-problem (constantly nil)]
                   (lp/certify @env (dissoc dropped-row :equality) {:alias 'optimization/unknown-keys-dropped}))]
      (is (= :certified (:status before)) "the LP without its equality row certifies plan [0 0]"))
    (doseq [r [(lp/certify @env dropped-row {:alias 'optimization/unknown-keys-certify})
               (lp/bound @env dropped-row {:alias 'optimization/unknown-keys-bound})
               (lp/bound @env dropped-row {:alias 'optimization/unknown-keys-bound-int :integerize? true})
               (lp/certify @env dropped-row {:alias 'optimization/unknown-keys-reflect :proof :reflection})]]
      (is (= {:status :rejected :error/category :lp-certificate/unknown-key :field :instance :key :equality :nearest :equalities}
             (unknown r)))
      (is (not (contains? r :declarations)) "nothing reached the kernel")))
  (testing "T-N24: :sence :minimize is refused, not certified as the maximize problem"
    (let [r (lp/certify @env (assoc good :sence :minimize) {:alias 'optimization/unknown-keys-sence})]
      (is (= [:rejected :lp-certificate/unknown-key :sence :sense] ((juxt :status :error/category :key :nearest) r)))))
  (testing "controls: spelt right, the same data certifies, or is refused by the kernel, as before"
    (is (= [:certified 6] ((juxt :status :objective) (lp/certify @env good {:alias 'optimization/unknown-keys-good}))))
    (is (= [:certified 32] ((juxt :status :objective) (lp/certify @env blend {:alias 'optimization/unknown-keys-blend}))))
    (is (= :bounded (:status (lp/bound @env blend {:alias 'optimization/unknown-keys-blend-bound}))))
    (let [r (lp/certify @env (assoc good :sense :minimize) {:alias 'optimization/unknown-keys-good-min})]
      (is (= :rejected (:status r)))
      (is (not= :lp-certificate/unknown-key (:error/category r))))
    (let [r (lp/certify @env (-> blend (assoc :plan [0 0] :prices [0] :equality-prices [0])) {:alias 'optimization/unknown-keys-row-kept})]
      (is (= :rejected (:status r)) "with :equalities spelt right, plan [0 0] breaks the row and is refused"))))

(deftest preflight-and-standard-form-refuse-a-misspelt-key
  (doseq [data [(assoc good :sence :minimize) dropped-row]]
    (doseq [f [#(lp/preflight data) #(#'lp/standard-form data)]]
      (let [e (try (f) nil (catch clojure.lang.ExceptionInfo e e))]
        (is (some? e) (pr-str data))
        (is (= :lp-certificate/unknown-key (:error/category (ex-data e))))
        (is (re-find #"did you mean :(sense|equalities)\?" (str (some-> e .getMessage)))))))
  (testing "controls"
    (is (= :fits (:verdict (lp/preflight good 1000000))))
    (is (= [-2 -5] (:margins (#'lp/standard-form blend))))))

;; ---- lein lp-view ------------------------------------------------------------------------------

(defn- lp-view
  "Runs lein lp-view's entry point on files holding the given texts; [exit output out-dir-written?]."
  [instance-text certificate-text]
  (let [dir (doto (java.io.File/createTempFile "rainbow-lp-view-keys" "") (.delete) (.mkdirs))
        write (fn [name text] (let [f (io/file dir name)] (spit f text) (str f)))
        out (str (io/file dir "out"))
        code (atom nil)
        output (with-out-str
                 (reset! code (lp-view/run [(write "instance.edn" instance-text) (write "certificate.edn" certificate-text) out])))]
    [@code output (.exists (io/file out "lp-view.json"))]))

(def ^:private e06 "{:matrix [[1 1] [1 0]] :capacities [4 3] :margins [2 -1]}")
(def ^:private e06-certificate "{:plan [3 0] :prices [0 2]}")

(deftest lp-view-refuses-a-key-it-does-not-read-with-one-fail-line
  (doseq [[label instance-text certificate-text expected]
          [["T-N24: :sence for :sense" "{:sence :minimize :matrix [[1 1] [1 0]] :capacities [4 3] :margins [2 -1]}" e06-certificate
            "unknown instance key :sence; did you mean :sense?"]
           ["T-N28: :equality for :equalities" "{:sense :minimize :matrix [[1 0]] :capacities [6] :equality [{:row [1 1] :value 10}] :margins [2 5]}"
            "{:plan [0 0] :prices [0]}" "unknown instance key :equality; did you mean :equalities?"]
           ["a misspelt page key" "{:matrix [[1 1] [1 0]] :capacities [4 3] :margins [2 -1] :titel \"E06\"}" e06-certificate
            "unknown instance key :titel; did you mean :title?"]
           ["a misspelt certificate key" e06 "{:plan [3 0] :price [0 2]}" "unknown certificate key :price; did you mean :prices?"]
           ["a misspelt :equality-prices" "{:sense :minimize :matrix [[1 0]] :capacities [6] :equalities [{:row [1 1] :value 10}] :margins [2 5]}"
            "{:plan [6 4] :prices [3] :equality-price [-5]}" "unknown certificate key :equality-price; did you mean :equality-prices?"]
           ["an instance key in the certificate file" e06 "{:plan [3 0] :prices [0 2] :sense :minimize}"
            "unknown certificate key :sense; :sense belongs in the instance file"]
           ["a certificate key in the instance file" "{:matrix [[1 1] [1 0]] :capacities [4 3] :margins [2 -1] :plan [3 0]}" "{:plan [3 0] :prices [0 2]}"
            "unknown instance key :plan; :plan belongs in the certificate file"]
           ["a misspelt key in an equality" "{:sense :minimize :matrix [[1 0]] :capacities [6] :equalities [{:row [1 1] :vaule 10}] :margins [2 5]}"
            "{:plan [6 4] :prices [3] :equality-prices [-5]}" "unknown key :vaule in equality 0; did you mean :value?"]
           ["a misspelt key in a :variables entry" "{:matrix [[1 1] [1 0]] :capacities [4 3] :margins [2 -1] :variables [{:name \"chairs\" :lable \"made\"}]}"
            e06-certificate "unknown key :lable in :variables entry 0; did you mean :label?"]]]
    (testing label
      (let [[code output written?] (lp-view instance-text certificate-text)
            lines (remove string/blank? (string/split-lines output))]
        (is (= 1 code) output)
        (is (= 1 (count lines)) output)
        (is (string/starts-with? (first lines) "FAIL lp-view ") output)
        (is (string/includes? output expected) output)
        (is (string/includes? output ":lp-certificate/unknown-key") output)
        (is (= 2 (count (re-seq #" -- " output))) "says what failed and what to check")
        (is (not (string/includes? output "certify:")) output)
        (is (not written?) "nothing is written")))))

(deftest lp-view-still-reads-every-documented-key
  (testing "the cost problem with every page key, spelt right: certified"
    (let [[code output written?] (lp-view (str "{:sense :minimize :matrix [[-1 -1]] :capacities [-4] :margins [2 3]"
                                               " :title \"Mix\" :story \"s\" :source \"here\" :objective-label \"cost\""
                                               " :variables [{:name \"a\" :label \"first\"} {:name \"b\"}] :constraints [\"demand\"]}")
                                          "{:plan [4 0] :prices [2]}")]
      (is (= [0 true] [code written?]) output)
      (is (string/includes? output "certify: certified 8") output)))
  (testing "the equality row, spelt right: the optimum is certified and plan [0 0] is refused"
    (let [instance "{:sense :minimize :matrix [[1 0]] :capacities [6] :equalities [{:row [1 1] :value 10}] :margins [2 5]}"
          [code output] (lp-view instance "{:plan [6 4] :prices [3] :equality-prices [-5]}")]
      (is (= 0 code) output)
      (is (string/includes? output "certify: certified 32") output)
      (let [[code output written?] (lp-view instance "{:plan [0 0] :prices [0] :equality-prices [0]}")]
        (is (= [1 true] [code written?]) output)
        (is (string/includes? output "certify: rejected") output))))
  (testing "T-N24's control: E06 spelt right is certified 6"
    (let [[code output] (lp-view e06 e06-certificate)]
      (is (= 0 code) output)
      (is (string/includes? output "certify: certified 6") output))))
