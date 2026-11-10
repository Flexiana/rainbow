(ns rainbow.reproduce-errors-test
  "lein reproduce says what to check when a namespace does not exist or is not a milestone
  (B-20261030-11: an unknown namespace printed only the bare \"Could not locate ...\").

  B-20261102-17: a run that rebuilt nothing -- every milestone named NEEDS an input file, or --all
  found no milestone because it was not run from the Rainbow directory -- exited 0 (\"0 of 0 rebuilt
  checkpoints match\") or 2 with only the usage line, although exit code 0 means everything checked.
  Both exit 1 with a line that says what to do; a run that rebuilt at least one checkpoint and found
  every rebuilt one equal still exits 0 when other milestones NEEDS an input (the release gate's
  `lein reproduce --all` without the Mathlib catalog: 53 of 53 match, 4 not rebuilt)."
  (:require [clojure.string :as string]
            [clojure.test :refer [deftest is testing]]
            [rainbow.main :as main]))

(defn- reproduce [& args]
  (let [result (atom nil) text (with-out-str (reset! result (#'main/reproduce-main args)))] [@result text]))

(deftest an-unknown-namespace-says-what-to-check
  (let [[ok text] (reproduce "rainbow.no.such.ns")]
    (is (false? ok))
    (is (re-find #"FAIL +rainbow.no.such.ns -- Could not locate rainbow/no/such/ns" text) text)
    (is (re-find #" -- Check the namespace name \(such as rainbow.milestones.ahof-bisection" text) text)
    (is (= 1 (main/exit-code ok)))))

(deftest a-namespace-that-is-not-a-milestone-names-what-to-give
  (testing "a namespace without run"
    (is (re-find #"not a reproducible milestone .* -- Name a milestone namespace, such as rainbow.milestones.ahof-bisection, or run lein reproduce --all"
                 (:error (main/reproduce-milestone 'clojure.string)))))
  (testing "any other error says the milestone did not rebuild"
    (with-redefs [require (fn [& _] (throw (IllegalStateException. "boom")))]
      (is (= "boom -- The milestone did not rebuild; fix the error above or name another milestone."
             (:error (main/reproduce-milestone 'rainbow.anything)))))))

(defn- run-with
  "[exit code, printed text] of `lein reproduce args` with each milestone's result taken from
  `results` (namespace symbol -> what reproduce-milestone returns) instead of rebuilt."
  [results & args]
  (let [code (atom nil)
        text (with-redefs [main/reproduce-milestone (fn [n] (merge {:namespace n} (get results n)))]
               (with-out-str (reset! code (main/run (cons "reproduce" args)))))]
    [@code text]))

(def ^:private needs {:needs "/tmp/rainbow-mathlib-v4.30.0-catalog.edn.gz"})
(def ^:private same {:match? true :recorded-id "sha256:00" :recorded-status :replayed :rebuilt-id "sha256:00"})

(deftest a-run-where-every-milestone-needs-an-input-rebuilt-nothing-and-exits-1
  ;; B-20261102-17: `lein reproduce rainbow.milestones.finite-nat` without the Mathlib catalog
  (doseq [nss [['rainbow.milestones.finite-nat]
               ['rainbow.milestones.finite-nat 'rainbow.milestones.nat-distance]]]
    (testing (pr-str nss)
      (let [[code text] (apply run-with (zipmap nss (repeat needs)) (map str nss))]
        (is (= 1 code) text)
        (is (re-find #"(?m)^NEEDS rainbow.milestones.finite-nat -- /tmp/rainbow-mathlib-v4.30.0-catalog.edn.gz not found" text) text)
        (is (re-find #"(?m)^FAIL  nothing was rebuilt: every milestone named needs an input file that is missing -- " text) text)
        (is (not (string/includes? text "0 of 0 rebuilt checkpoints match")) text))))
  (testing "--all where every milestone needs an input"
    (with-redefs [main/reproducible-milestones (constantly ['rainbow.milestones.finite-nat])]
      (let [[code text] (run-with {'rainbow.milestones.finite-nat needs} "--all")]
        (is (= 1 code) text)
        (is (string/includes? text "FAIL  nothing was rebuilt") text)))))

(deftest reproduce-all-that-finds-no-milestone-says-where-it-looked-and-exits-1
  ;; B-20261102-17: --all outside the Rainbow directory exited 2 with only the usage line
  (with-redefs [main/reproducible-milestones (constantly [])]
    (let [[code text] (run-with {} "--all")]
      (is (= 1 code) text)
      (is (re-find #"(?m)^FAIL  --all -- no reproducible milestone found in src/rainbow/milestones under .+ -- Run lein reproduce --all from the Rainbow directory" text) text)
      (is (not (string/includes? text "usage:")) text)))
  (testing "reproducible-milestones reads the directory the JVM was started in"
    (is (seq (main/reproducible-milestones)) "the tests run from the Rainbow directory")))

(deftest a-run-that-rebuilt-and-matched-still-exits-0
  ;; the release gate's shape: every rebuilt checkpoint matches, some milestones NEEDS an input
  (doseq [[label results summary]
          [["every milestone rebuilt" {'m.a same 'm.b same}
            "2 of 2 rebuilt checkpoints match their recorded content id"]
           ["some milestones need an input" {'m.a same 'm.b needs 'm.c same}
            "2 of 2 rebuilt checkpoints match their recorded content id (1 not rebuilt: an input file is missing)"]]]
    (testing label
      (let [[code text] (apply run-with results (map str (keys results)))]
        (is (= 0 code) text)
        (is (string/includes? text summary) text)
        (is (not (re-find #"FAIL" text)) text))))
  (testing "a rebuilt checkpoint that differs still exits 1"
    (let [[code text] (run-with {'m.a (assoc same :match? false :rebuilt-id "sha256:11") 'm.b needs} "m.a" "m.b")]
      (is (= 1 code) text)
      (is (re-find #"(?m)^DIFF  m.a " text) text))))
