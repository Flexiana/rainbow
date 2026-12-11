(ns rainbow.or.lp-view-messages-test
  "Two lp-view messages (nightly E2E 2026-11-08 and 2026-11-10).

  B-20261108-1: the unknown-key refusal proposed the nearest known key however far it was: an
  instance with `:zzz 1` got `did you mean :sense?` (E2E T-R01) and a certificate with `:qqq 1` got
  `did you mean :plan?` (T-S01). misspelt-key? already decides what counts as a misspelling; the
  refusal now suggests a key only then, says any other key is not one lp-view reads, and tells a
  string key that keys are keywords. A real misspelling (`:capacites`, T-S02) keeps its suggestion.

  B-20261110-2: the line for a refused certificate ended with milestone-support's internal
  `(Milestone declaration rejected)` (E2E T-E07, T-U61), also in lp-view.json. It now ends with the
  kernel's own reason for the refusal."
  (:require [clojure.java.io :as io]
            [clojure.string :as string]
            [clojure.test :refer [deftest is testing]]
            [rainbow.checkpoint :as checkpoint]
            [rainbow.math.rational.signed.decide-order :as decide-order]
            [rainbow.math.rational.signed.lp-duality-on :as lp-on]
            [rainbow.or.lp-certificate :as lp]
            [rainbow.view.lp :as lp-view]))

(defn- lp-view
  "Runs lein lp-view's entry point on files holding the given texts; [exit output out-dir]."
  [instance-text certificate-text]
  (let [dir (doto (java.io.File/createTempFile "rainbow-lp-view-messages" "") (.delete) (.mkdirs))
        write (fn [name text] (let [f (io/file dir name)] (spit f text) (str f)))
        out (str (io/file dir "out"))
        code (atom nil)
        output (with-out-str
                 (reset! code (lp-view/run [(write "instance.edn" instance-text) (write "certificate.edn" certificate-text) out])))]
    [@code output out]))

(def ^:private e06 "{:matrix [[1 1] [1 0]] :capacities [4 3] :margins [2 -1]}")
(def ^:private e06-certificate "{:plan [3 0] :prices [0 2]}")

;; ---- B-20261108-1 ------------------------------------------------------------------------------

(deftest a-key-like-no-known-key-gets-no-suggestion
  (testing "misspelt-key? decides; a swap of two adjacent letters is one edit, so :plna is still a misspelling of :plan"
    (is (true? (lp/misspelt-key? :plna #{:plan :prices})))
    (is (true? (lp/misspelt-key? :capacites lp/instance-keys)))
    (is (false? (lp/misspelt-key? :zzz lp/instance-keys)))
    (is (false? (lp/misspelt-key? :qqq lp/certificate-keys))))
  (testing "the library: lp/unknown-key and the refusal certify and shape-problem give"
    (let [r (lp/unknown-key {:zzz 1 :matrix [[1]]} lp/instance-keys "instance key")]
      (is (= {:key :zzz :nearest nil :message "unknown instance key :zzz; it is not a key that is read here"} r)))
    (let [r (lp/unknown-key {:row [1] :qqq 1} lp/equality-keys "key" "equality 0")]
      (is (= "unknown key :qqq in equality 0; it is not a key that is read here" (:message r))))
    (let [r (lp/shape-problem {:zzz 1 :matrix [[1 1] [1 0]] :capacities [4 3] :margins [2 -1] :plan [3 0] :prices [0 2]})]
      (is (= [:rejected :lp-certificate/unknown-key :zzz nil] ((juxt :status :error/category :key :nearest) r)))
      (is (string/starts-with? (:message r) "unknown key :zzz; it is not a key that is read here. The keys are ") (:message r))
      (is (not (string/includes? (:message r) "did you mean")) (:message r))))
  (testing "lp-view's refusal (unknown-key-problem)"
    (doseq [[label instance certificate expected]
            [["T-R01 instance :zzz" {:zzz 1 :matrix [[1 1] [1 0]] :capacities [4 3] :margins [2 -1]} {:plan [3 0] :prices [0 2]}
              {:key :zzz :nearest nil :message "unknown instance key :zzz; it is not a key lp-view reads"}]
             ["T-S01 certificate :qqq" {:matrix [[1 1] [1 0]] :capacities [4 3] :margins [2 -1]} {:plan [3 0] :prices [0 2] :qqq 1}
              {:key :qqq :nearest nil :message "unknown certificate key :qqq; it is not a key lp-view reads"}]
             ["a far key in a :variables entry" {:matrix [[1 1] [1 0]] :capacities [4 3] :margins [2 -1] :variables [{:name "a" :colour "red"}]}
              {:plan [3 0] :prices [0 2]}
              {:key :colour :nearest nil :message "unknown key :colour in :variables entry 0; it is not a key lp-view reads"}]
             ["T-R06 a string key that names a key" {"sense" :minimize :matrix [[1 1] [1 0]] :capacities [4 3] :margins [2 -1]} {:plan [3 0] :prices [0 2]}
              {:key "sense" :nearest :sense :message "unknown instance key \"sense\"; keys are keywords: did you mean :sense?"}]
             ["a string key like no key" {"zzz" 1 :matrix [[1 1] [1 0]] :capacities [4 3] :margins [2 -1]} {:plan [3 0] :prices [0 2]}
              {:key "zzz" :nearest nil :message "unknown instance key \"zzz\"; keys are keywords, such as :capacities"}]
             ["control, T-S02: a real misspelling keeps its suggestion" {:matrix [[1 1] [1 0]] :capacites [4 3] :margins [2 -1]} {:plan [3 0] :prices [0 2]}
              {:key :capacites :nearest :capacities :message "unknown instance key :capacites; did you mean :capacities?"}]
             ["control: :sence" {:sence :minimize :matrix [[1 1] [1 0]] :capacities [4 3] :margins [2 -1]} {:plan [3 0] :prices [0 2]}
              {:key :sence :nearest :sense :message "unknown instance key :sence; did you mean :sense?"}]]]
      (testing label
        (is (= expected (select-keys (lp-view/unknown-key-problem instance certificate) [:key :nearest :message])))))))

(deftest lp-view-says-a-far-key-is-not-read-on-its-fail-line
  (doseq [[label instance-text certificate-text expected]
          [["T-R01" "{:zzz 1 :matrix [[1 1] [1 0]] :capacities [4 3] :margins [2 -1]}" e06-certificate
            "-- unknown instance key :zzz; it is not a key lp-view reads (:lp-certificate/unknown-key) -- Check the spelling:"]
           ["T-S01" e06 "{:plan [3 0] :prices [0 2] :qqq 1}"
            "-- unknown certificate key :qqq; it is not a key lp-view reads (:lp-certificate/unknown-key) -- Check the spelling:"]
           ["T-R06" "{\"sense\" :minimize :matrix [[1 1] [1 0]] :capacities [4 3] :margins [2 -1]}" e06-certificate
            "-- unknown instance key \"sense\"; keys are keywords: did you mean :sense? (:lp-certificate/unknown-key) -- Check the spelling:"]
           ["T-S02 (control)" "{:matrix [[1 1] [1 0]] :capacites [4 3] :margins [2 -1]}" e06-certificate
            "-- unknown instance key :capacites; did you mean :capacities? (:lp-certificate/unknown-key) -- Check the spelling:"]]]
    (testing label
      (let [[code output] (lp-view instance-text certificate-text)
            lines (remove string/blank? (string/split-lines output))]
        (is (= 1 code) output)
        (is (= 1 (count lines)) output)
        (is (string/starts-with? (first lines) "FAIL lp-view ") output)
        (is (string/includes? output expected) output)))))

;; ---- B-20261110-2 ------------------------------------------------------------------------------

(def ^:private env
  (delay (-> (:environment (checkpoint/load-checkpoint "artifacts/ahof/d63-eligibility-traces/checkpoint.edn.gz"))
             lp-on/extend-environment decide-order/extend-environment)))

(defn- innermost-kernel-message
  "The message of the deepest kernel refusal under add-spec's ex-data, found independently of
  construction-rejected: follow :error :cause while it is a refusal."
  [data]
  (loop [r (:result data) message nil]
    (if (and (map? r) (= :rejected (:status r)))
      (recur (get-in r [:error :cause]) (:message r))
      message)))

(deftest a-kernel-refusal-gives-the-kernels-reason-not-add-specs
  (testing "the library result"
    (let [r (lp/certify @env {:matrix [[1 1] [1 0]] :capacities [4 3] :margins [2 -1] :plan [3 0] :prices [0 1]}
                        {:alias 'optimization/lp-view-messages-wrong})]
      (is (= [:rejected :kernel/type-mismatch] ((juxt :status :kernel/category) r)))
      (is (not= "Milestone declaration rejected" (:message r)) (:message r))
      (is (= (innermost-kernel-message (:data r)) (:message r)))
      (is (= "Term does not inhabit expected type" (:message r)))))
  (testing "T-U61 / T-E07: the CLI line and lp-view.json"
    (let [[code output out] (lp-view e06 "{:plan [3 0] :prices [0 1]}")
          lines (remove string/blank? (string/split-lines output))
          page (slurp (io/file out "lp-view.json"))]
      (is (= 1 code) output)
      (is (= 1 (count lines)) output)
      (is (string/ends-with? (first lines)
                             (str "certify: rejected -- first failing step: x1, column price 1 >= margin 2"
                                  " -- kernel category :kernel/type-mismatch (Term does not inhabit expected type)"))
          output)
      (is (not (string/includes? output "Milestone")) output)
      (is (string/includes? page "\"message\":\"Term does not inhabit expected type\"") "lp-view.json")
      (is (not (string/includes? page "Milestone")) "lp-view.json")))
  (testing "other kernel refusals: an infeasible plan, a negative price"
    (doseq [certificate ["{:plan [5 0] :prices [0 2]}" "{:plan [3 0] :prices [-1 2]}"]]
      (let [[code output] (lp-view e06 certificate)]
        (is (= 1 code) output)
        (is (string/includes? output "certify: rejected -- first failing step: ") output)
        (is (not (string/includes? output "Milestone")) output))))
  (testing "control: the right certificate is certified 6"
    (let [[code output] (lp-view e06 e06-certificate)]
      (is (= 0 code) output)
      (is (string/includes? output "certify: certified 6") output))))
