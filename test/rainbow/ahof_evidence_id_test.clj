(ns rainbow.ahof-evidence-id-test
  "B-20261104-4: an AHoF milestone's :evidence/id must not change with wall-clock time.

  The report packet records how long the build and the evaluation took. Those values differ from run to
  run, so an id that hashed them gave a new :evidence/id for the same command on the same commit. Each
  milestone's `report` is called here on two builds that differ only in their timings; the ids must be
  equal, the timings must still be in the packet, and the id must still cover everything else. The
  recorded reports (artifacts/ahof/*/report.edn) and their ledger rows must carry the timing-free id."
  (:require [clojure.test :refer [deftest is testing]]
            [rainbow.curriculum.applied-higher-order-functions :as ahof]
            [rainbow.milestones.ahof-async-value-iteration]
            [rainbow.milestones.ahof-bayesian-learning]
            [rainbow.milestones.ahof-bisection]
            [rainbow.milestones.ahof-branch-and-bound]
            [rainbow.milestones.ahof-composite-metric]
            [rainbow.milestones.ahof-conjugate-gradient]
            [rainbow.milestones.ahof-coordinate-search]
            [rainbow.milestones.ahof-cross-validation]
            [rainbow.milestones.ahof-decision-network]
            [rainbow.milestones.ahof-eligibility-traces]
            [rainbow.milestones.ahof-exact-inference]
            [rainbow.milestones.ahof-failure-probability-monitor]
            [rainbow.milestones.ahof-fibonacci-search]
            [rainbow.milestones.ahof-general-descent]
            [rainbow.milestones.ahof-golden-section-search]
            [rainbow.milestones.ahof-gradient-ascent]
            [rainbow.milestones.ahof-gradient-descent]
            [rainbow.milestones.ahof-importance-sampling]
            [rainbow.milestones.ahof-interval-arithmetic]
            [rainbow.milestones.ahof-levenberg-marquardt]
            [rainbow.milestones.ahof-local-search]
            [rainbow.milestones.ahof-maximum-expected-utility]
            [rainbow.milestones.ahof-maximum-likelihood]
            [rainbow.milestones.ahof-momentum]
            [rainbow.milestones.ahof-monte-carlo]
            [rainbow.milestones.ahof-nearest-neighbor]
            [rainbow.milestones.ahof-nesterov]
            [rainbow.milestones.ahof-network-scoring]
            [rainbow.milestones.ahof-newton]
            [rainbow.milestones.ahof-odd-monitor]
            [rainbow.milestones.ahof-pattern-search]
            [rainbow.milestones.ahof-policy-evaluation]
            [rainbow.milestones.ahof-policy-iteration]
            [rainbow.milestones.ahof-q-learning]
            [rainbow.milestones.ahof-robustness-objective]
            [rainbow.milestones.ahof-sarsa]
            [rainbow.milestones.ahof-stl-robustness]
            [rainbow.milestones.ahof-trust-region]
            [rainbow.milestones.ahof-value-iteration]
            [rainbow.milestones.ahof-value-of-information]))

(def ^:private milestones
  '[rainbow.milestones.ahof-async-value-iteration
    rainbow.milestones.ahof-bayesian-learning
    rainbow.milestones.ahof-bisection
    rainbow.milestones.ahof-branch-and-bound
    rainbow.milestones.ahof-composite-metric
    rainbow.milestones.ahof-conjugate-gradient
    rainbow.milestones.ahof-coordinate-search
    rainbow.milestones.ahof-cross-validation
    rainbow.milestones.ahof-decision-network
    rainbow.milestones.ahof-eligibility-traces
    rainbow.milestones.ahof-exact-inference
    rainbow.milestones.ahof-failure-probability-monitor
    rainbow.milestones.ahof-fibonacci-search
    rainbow.milestones.ahof-general-descent
    rainbow.milestones.ahof-golden-section-search
    rainbow.milestones.ahof-gradient-ascent
    rainbow.milestones.ahof-gradient-descent
    rainbow.milestones.ahof-importance-sampling
    rainbow.milestones.ahof-interval-arithmetic
    rainbow.milestones.ahof-levenberg-marquardt
    rainbow.milestones.ahof-local-search
    rainbow.milestones.ahof-maximum-expected-utility
    rainbow.milestones.ahof-maximum-likelihood
    rainbow.milestones.ahof-momentum
    rainbow.milestones.ahof-monte-carlo
    rainbow.milestones.ahof-nearest-neighbor
    rainbow.milestones.ahof-nesterov
    rainbow.milestones.ahof-network-scoring
    rainbow.milestones.ahof-newton
    rainbow.milestones.ahof-odd-monitor
    rainbow.milestones.ahof-pattern-search
    rainbow.milestones.ahof-policy-evaluation
    rainbow.milestones.ahof-policy-iteration
    rainbow.milestones.ahof-q-learning
    rainbow.milestones.ahof-robustness-objective
    rainbow.milestones.ahof-sarsa
    rainbow.milestones.ahof-stl-robustness
    rainbow.milestones.ahof-trust-region
    rainbow.milestones.ahof-value-iteration
    rainbow.milestones.ahof-value-of-information])

(defn- build-taking
  "A build value with no targets and no new declarations, so `report` needs no environment; only the
  wall-clock fields depend on `ms`."
  [ms]
  {:precommit {:precommit/id "sha256:precommit"}
   :prior {:checkpoint/id "sha256:input-checkpoint"}
   :environment nil
   :targets []
   :definition-ids {}
   :theorem-ids {}
   :evaluation {:status :normalized}
   :build-wall-ms ms
   :candidate-build-wall-ms ms
   :evaluation-wall-ms (* 2 ms)})

(def ^:private checkpoint-value {:rainbow.checkpoint/id "sha256:checkpoint" :mappings []})
(def ^:private replay {:status :replayed})

(defn- written-and-loaded [load-report packet]
  (let [file (java.io.File/createTempFile "ahof-evidence-id" ".edn")]
    (try
      (spit file (str (pr-str packet) "\n"))
      (load-report (.getPath file))
      (finally (.delete file)))))

(deftest evidence-id-is-the-same-when-only-the-timings-differ
  (is (= 40 (count milestones)))
  (doseq [milestone milestones]
    (testing milestone
      (let [report @(ns-resolve milestone 'report)
            load-report @(ns-resolve milestone 'load-report)
            fast (report (build-taking 5) checkpoint-value replay)
            slow (report (build-taking 6) checkpoint-value replay)]
        ;; the timings are still reported
        (is (= 5 (get-in fast [:results :wall-time :rainbow-build-ms])))
        (is (= 6 (get-in slow [:results :wall-time :rainbow-build-ms])))
        (is (= 12 (get-in slow [:results :wall-time :rainbow-evaluation-ms])))
        (is (= 6 (get-in slow [:results :lemma-leverage :introduction-cost-ms])))
        ;; the packet says which values its id leaves out
        (is (= [[:results :wall-time] [:results :lemma-leverage :introduction-cost-ms]]
               (:evidence/id-excludes slow)))
        ;; and the id does not depend on them
        (is (string? (:evidence/id slow)))
        (is (= (:evidence/id fast) (:evidence/id slow)))
        ;; a written report replays under the same id
        (is (= {:status :replayed :evidence/id (:evidence/id slow)}
               (select-keys (written-and-loaded load-report slow) [:status :evidence/id])))
        ;; the id still covers the result: a failed report relabelled as passed is refused
        (is (= :failed (:status slow)))
        (is (= :rejected
               (:status (written-and-loaded load-report (assoc slow :status :passed)))))
        ;; and so does the declaration of what it leaves out
        (is (= :rejected
               (:status (written-and-loaded load-report (assoc slow :evidence/id-excludes [])))))))))

(deftest recorded-reports-and-ledger-rows-carry-the-timing-free-id
  (let [ledger (:ledger (ahof/load-ledger ahof/ledger-path))
        rows (into {} (map (juxt :ahof/id identity)) (:ahof-ledger/algorithms ledger))]
    (is (some? ledger))
    (doseq [milestone milestones]
      (testing milestone
        (let [load-report @(ns-resolve milestone 'load-report)
              report-path @(ns-resolve milestone 'report-path)
              ledger-entry @(ns-resolve milestone 'ledger-entry)
              loaded (load-report report-path)
              report (:report loaded)
              row (get rows (:ahof/id (ledger-entry report)))]
          (is (= :replayed (:status loaded)))
          (is (= [[:results :wall-time] [:results :lemma-leverage :introduction-cost-ms]]
                 (:evidence/id-excludes report)))
          (is (some? row))
          (is (= (:evidence/id report) (get-in row [:ahof/evidence 0 :evidence/id]))))))))
