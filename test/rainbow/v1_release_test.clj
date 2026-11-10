(ns rainbow.v1-release-test
  (:require [clojure.test :refer :all]
            [rainbow.history.release-gate :as v1]))

(def live-report (delay (v1/report)))

(deftest every-v1-release-gate-passes
  (let [report @live-report]
    (is (= :passed (:status report)))
    (is (= #{:A :B :C :D :E :F} (set (keys (:gates report)))))
    (doseq [[gate result] (:gates report)]
      (is (= :passed (:status result)) (str "Gate " gate))
      (is (seq (:evidence result))))))

(deftest both-required-v1-demonstrations-pass
  (is (= {:independent-lean-cross-checked-reproving :passed
          :executable-decision-application :passed}
         (:required-demonstrations @live-report))))

(deftest formerly-missing-v1-capabilities-have-replayable-evidence
  (is (every? true? (vals (:v1-capabilities @live-report))))
  (is (= 11 (get-in @live-report [:replay :content-addressed-reports])))
  (is (= 9 (get-in @live-report [:replay :checked-environments])))
  (is (true? (get-in @live-report [:replay :proof-graph]))))

(deftest compactness-reports-audited-machinery-and-pins-the-trusted-base
  (let [compactness (:compactness @live-report)]
    (is (pos? (:audited-machinery-lines compactness)))
    (is (= :none (:audited-machinery-cap compactness)) "machinery is reported, not capped (Jiri, 2026-10-27)")
    (is (pos? (:proof-corpus-lines compactness)))
    (is (= :none (:proof-corpus-cap compactness)))
    (is (= 1712 (:trusted-base-lines compactness)))
    (testing "the split is exhaustive, so nothing escapes both buckets"
      (is (= (:production-source-lines compactness)
             (+ (:audited-machinery-lines compactness)
                (:proof-corpus-lines compactness)))))))

;; B-20261102-8: the two demonstrations were the constant :passed even when the gate failed.
;; The repository evidence is replaced in memory (the expensive replays are stubbed as passing),
;; so each case breaks exactly one demonstration's evidence and nothing else.
;; `paths` replaces report paths (B-20261102-8, a missing report).
(defn- report-with-evidence
  ([edits] (report-with-evidence edits {}))
  ([edits paths]
   (let [read-report @#'v1/read-report]
     (with-redefs [v1/report-paths (merge v1/report-paths paths)
                   rainbow.history.direct-term-corpus/report (constantly {:status :passed})
                   rainbow.history.first-tactic-program/report (constantly {:status :passed :seed-proofs 22})
                   rainbow.persistence/load-environment (constantly {:status :replayed})
                   rainbow.graph/load! (constantly {:status :replayed})
                   v1/read-report
                   (fn [path]
                     (let [key (some (fn [[key report-path]] (when (= path report-path) key))
                                     v1/report-paths)
                           edit (get edits key identity)]
                       (update (read-report path) :value edit)))]
       (v1/report)))))

(deftest required-demonstrations-are-derived-from-the-checked-evidence
  (testing "untouched evidence: both demonstrations pass"
    (is (= {:independent-lean-cross-checked-reproving :passed
            :executable-decision-application :passed}
           (:required-demonstrations (report-with-evidence {})))))
  (testing "a failed Lean round trip fails the Lean demonstration only"
    (let [report (report-with-evidence {:lean-roundtrip #(assoc % :status :failed)})]
      (is (= :failed (:status report)))
      (is (= {:independent-lean-cross-checked-reproving :failed
              :executable-decision-application :passed}
             (:required-demonstrations report)))))
  (testing "a generated service that disagrees fails the decision demonstration only"
    (let [report (report-with-evidence
                  {:decision #(assoc-in % [:generated-service :same-decision?] false)})]
      (is (= :failed (:status report)))
      (is (= {:independent-lean-cross-checked-reproving :passed
              :executable-decision-application :failed}
             (:required-demonstrations report))))))

;; B-20261102-8, the parts left open by the demonstrations fix.

;; Gate F listed :no-custom-parser-editor-runtime, but its only checks are a positive corpus
;; line count and no empty source file. Checking for a parser, an editor or a runtime would be
;; new work, so the label is gone and Gate F lists only what it checks.
(deftest gate-f-lists-only-what-it-checks
  (is (= :passed (get-in @live-report [:gates :F :status])))
  (is (= [:no-empty-namespaces :audited-machinery-reported :kernel-checked-corpus-uncapped]
         (get-in @live-report [:gates :F :evidence]))))

(defn- outcome [f]
  (try (f) (catch Throwable throwable {:thrown (str (class throwable))})))

(deftest a-missing-report-or-evidence-key-fails-the-gate-without-throwing
  (testing "untouched evidence: the gate passes and names no rejected report"
    (let [report (outcome #(report-with-evidence {}))]
      (is (= :passed (:status report)))
      (is (not (contains? (:replay report) :rejected-reports)))))
  (testing "a missing report file is a rejected report with its path, not a stack trace"
    (let [path "artifacts/day16/missing-report.edn"
          report (outcome #(report-with-evidence {} {:transactions path}))]
      (is (nil? (:thrown report)) (str "threw " (:thrown report)))
      (is (= :failed (:status report)))
      (is (= [:transactions] (keys (get-in report [:replay :rejected-reports]))))
      (is (= path (get-in report [:replay :rejected-reports :transactions :path])))
      (is (= :v1/report-read-failed
             (get-in report [:replay :rejected-reports :transactions :error/category])))
      (is (nil? (get-in report [:gates :C])) "the gate that reads the missing report fails")))
  (testing "a missing evidence key fails the gate that reads it, not the run"
    (let [report (outcome #(report-with-evidence
                            {:transactions (fn [value] (dissoc value :strategic-round-trips))}))]
      (is (nil? (:thrown report)) (str "threw " (:thrown report)))
      (is (= :failed (:status report)))
      (is (nil? (get-in report [:gates :C])))
      (is (= :passed (get-in report [:gates :D :status])) "the other gates are unaffected")))
  (testing "a missing :axioms key is not an empty axiom set"
    (let [report (outcome #(report-with-evidence
                            {:lean-roundtrip (fn [value] (update value :round-trip dissoc :axioms))}))]
      (is (nil? (:thrown report)) (str "threw " (:thrown report)))
      (is (= :failed (:status report)))
      (is (nil? (get-in report [:gates :A])))
      (is (= :failed (get-in report [:required-demonstrations
                                     :independent-lean-cross-checked-reproving]))))))
