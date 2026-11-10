(ns rainbow.evidence-test
  "B-20261102-20: the evidence bundle's fixed text had gone stale. It told a reader to run the suite
  in chunks of 40 (the runner's default is 5, B-20261031-4), said Gate F caps the machinery number
  while the same map records :audited-machinery-cap :none, and pointed at corpus/v1.clj, a path the
  public tree does not have. `lein cli report` prints these fields. The bundle is built from the
  working tree, so these tests compare its text with the tree it describes."
  (:require [clojure.string :as string]
            [clojure.test :refer [deftest is testing]]
            [rainbow.evidence :as evidence]))

(def ^:private bundle (delay (evidence/build)))

(deftest the-suite-command-uses-the-runners-chunk-size
  (let [[script chunk results] (get-in @bundle [:reproduce :full-suite])
        default (second (re-find #"chunk_size=\"\$\{1:-([0-9]+)\}\"" (slurp script)))]
    (is (= "scripts/run-suite-chunked.sh" script))
    (is (some? default) "the runner still declares a default chunk size")
    (is (= default chunk) "the bundle's command runs the suite the way the runner does by default")
    (is (string/starts-with? results "target/"))))

(deftest the-compactness-note-agrees-with-the-caps-it-sits-beside
  (let [{:keys [note audited-machinery-cap proof-corpus-cap]} (:compactness @bundle)]
    (testing "no cap is recorded"
      (is (= :none audited-machinery-cap))
      (is (= :none proof-corpus-cap)))
    (is (not (re-find #"(?i)\bcaps?\b" note))
        (str "the note claims a cap the map does not record: " (pr-str note)))))

(deftest the-trusted-base-note-names-a-namespace-that-exists
  (let [note (get-in @bundle [:trusted-base :note])
        cited (second (re-find #"see ([a-z][a-z0-9.\-]*[a-z0-9])" note))]
    (is (some? cited) (str "the note names the namespace that pins the trusted base: " (pr-str note)))
    (is (not (string/includes? note ".clj")) "a file path breaks when the public tree renames the file")
    (when cited
      (is (find-ns (symbol cited)) (str cited " is loaded with rainbow.evidence")))))
