(ns rainbow.v1-main-test
  "B-20261102-8: `lein v1 hsh` ran the full release gate instead of refusing with usage."
  (:require [clojure.test :refer :all]
            [rainbow.history.release-gate :as v1]))

;; The gate and System/exit are stubbed, so the test sees whether the gate ran, the exit code
;; and both output streams. Before the fix this namespace does not compile (no v1/exit!), which
;; keeps the before-run from reaching System/exit.
(defn- run-main [report-value & args]
  (let [ran? (atom false)
        exit (atom nil)
        err (java.io.StringWriter.)
        out (with-redefs [v1/report (fn [] (reset! ran? true) report-value)
                          v1/exit! (fn [code] (reset! exit code))]
              (with-out-str (binding [*err* err] (apply v1/-main args))))]
    {:ran? @ran? :exit @exit :out out :err (str err)}))

(deftest an-unknown-subcommand-refuses-with-usage
  (testing "an unknown subcommand does not run the gate and exits 2 with usage on stderr"
    (let [{:keys [ran? exit out err]} (run-main {:status :passed :report/id "sha256:x"} "hsh")]
      (is (false? ran?))
      (is (= 2 exit))
      (is (= "" out))
      (is (re-find #"unknown command \"hsh\"" err))
      (is (re-find #"Usage: lein v1" err))))
  (testing "no subcommand still runs the gate, and a failed gate exits 1"
    (let [{:keys [ran? exit]} (run-main {:status :failed})]
      (is (true? ran?))
      (is (= 1 exit))))
  (testing "hash still prints the report id"
    (let [{:keys [ran? exit out]} (run-main {:status :passed :report/id "sha256:x"} "hash")]
      (is (true? ran?))
      (is (nil? exit))
      (is (= "sha256:x\n" out)))))
