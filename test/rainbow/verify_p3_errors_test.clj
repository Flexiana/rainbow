(ns rainbow.verify-p3-errors-test
  "lein verify says what an input is and names axioms (B-20261102-15, B-20261102-21, B-20261103-4,
  B-20261103-5, B-20261103-6):
  - a bundle whose :base :modules names a namespace that is not a proof module is refused by name,
    not by a NullPointerException message;
  - a bundle file with more than one EDN form is refused, as the binary reader refuses one;
  - verify --bundle on an empty file, random bytes or a checkpoint says what the file is (the same
    reason share-bundle gives), not that its schema-version is nil;
  - verify --checkpoint on a proof bundle or an empty file says what the file is;
  - a theorem's axioms are printed by alias, each with its id;
  - a UTF-8 byte order mark before a bundle is skipped, and a read error that is not a file cut short
    names the reader's message and line, not the cut-short advice (B-20261110-1, B-20261109-1)."
  (:require [clojure.string :as string]
            [clojure.test :refer [deftest is testing]]
            [rainbow.checkpoint :as checkpoint]
            [rainbow.environment :as environment]
            [rainbow.history.direct-term-corpus :as corpus]
            [rainbow.kernel :as kernel]
            [rainbow.main :as main]))

(def ^:private empty-env (environment/empty-environment))
(def ^:private checked-env (delay (corpus/build-environment)))

(defn- bundle []
  (main/proof-bundle {:checkpoint "test-base" :modules []
                      :base-env empty-env :env @checked-env
                      :claims (map :name corpus/proofs)}))

(defn- replay-base [path]
  (assert (= "test-base" path))
  {:status :replayed :environment empty-env})

(defn- temp-dir []
  (.toFile (java.nio.file.Files/createTempDirectory "verify-p3" (make-array java.nio.file.attribute.FileAttribute 0))))

(defn- delete-tree [^java.io.File f]
  (when (.isDirectory f) (run! delete-tree (.listFiles f)))
  (.delete f))

(defn- verify-bundles [& args]
  (with-redefs [checkpoint/load-checkpoint replay-base]
    (let [result (atom nil) text (with-out-str (reset! result (#'main/verify-bundles-main (map str args))))]
      [@result text])))

(defn- share [in out]
  (let [result (atom nil) text (with-out-str (reset! result (#'main/share-bundle-main [(str in) (str out)])))]
    [@result text]))

(defn- raw? [text] (re-find #"NullPointerException|Cannot invoke|Execution error|Full report at" text))

;; ------------------------------------------------------------ B-20261102-15

(deftest a-base-module-that-is-not-a-proof-module-is-named
  (let [b (assoc-in (bundle) [:base :modules] ["rainbow.render"])
        r (with-redefs [checkpoint/load-checkpoint replay-base] (main/check-bundle b))]
    (is (false? (:ok? r)))
    (is (re-find #"base module rainbow\.render is not a proof module \(it defines no extend-environment\) -- " (str (:error r)))
        (:error r))
    (is (not (raw? (str (:error r)))) (:error r)))
  (testing "and lein verify --bundle prints that reason"
    (let [dir (temp-dir) f (java.io.File. dir "b.edn")]
      (try
        (main/write-bundle! (str f) (assoc-in (bundle) [:base :modules] ["rainbow.render"]))
        (let [[ok text] (verify-bundles f)]
          (is (false? ok))
          (is (re-find #"FAIL +\S+b\.edn -- base module rainbow\.render is not a proof module" text) text)
          (is (not (raw? text)) text))
        (finally (delete-tree dir))))))

;; ------------------------------------------------------------ B-20261102-21

(deftest a-bundle-file-with-trailing-forms-is-refused
  (let [dir (temp-dir) one (pr-str (bundle))
        two (java.io.File. dir "ab.edn") commented (java.io.File. dir "commented.edn")]
    (try
      (spit two (str one "\n" (pr-str {:rainbow.bundle/schema-version 1 :claims {} :declarations []}) "\n"))
      (spit commented (str one "\n  ; a trailing comment\n\n"))
      (is (thrown-with-msg? clojure.lang.ExceptionInfo #"more than one EDN form" (main/read-bundle (str two))))
      (let [[ok text] (verify-bundles two)]
        (is (false? ok))
        (is (re-find #"FAIL +\S+ab\.edn -- not a proof bundle: the file holds more than one EDN form \(another follows the first, which ends on line 1\)" text) text)
        (is (re-find #" -- Keep one bundle per file" text) text)
        (is (not (re-find #"OK" text)) text))
      (testing "whitespace and comments after the bundle are not a form"
        (let [[ok text] (verify-bundles commented)]
          (is (true? ok) text)))
      (finally (delete-tree dir)))))

;; ------------------------------------------------------------ B-20261103-4

(defn- gzip! [^java.io.File f ^String text]
  (with-open [out (java.io.OutputStreamWriter. (java.util.zip.GZIPOutputStream. (java.io.FileOutputStream. f)) "UTF-8")]
    (.write out text)))

(defn- reason-of
  "The text after the path in a verify --bundle FAIL line, without its timing."
  [text]
  (second (re-find #"(?s)^FAIL +\S+ -- (.*) \(\d+\.\d s\)\n" text)))

(deftest an-input-that-is-not-a-bundle-says-what-it-is
  (let [dir (temp-dir)
        empty-file (java.io.File. dir "empty.edn")
        random (java.io.File. dir "random.bin")
        cp-gz (java.io.File. dir "checkpoint.edn.gz")
        other-gz (java.io.File. dir "other.edn.gz")
        cp-plain (java.io.File. dir "checkpoint.edn")
        schema-7 (java.io.File. dir "schema-7.edn")
        out (java.io.File. dir "out.edn")]
    (try
      (spit empty-file "")
      (java.nio.file.Files/write (.toPath random)
                                 (let [b (byte-array 4096)] (.nextBytes (java.util.Random. 20261103) b) b)
                                 ^"[Ljava.nio.file.OpenOption;" (make-array java.nio.file.OpenOption 0))
      (gzip! cp-gz (pr-str {:rainbow.checkpoint/schema-version 1 :rainbow.checkpoint/id "sha256:00" :environment {}}))
      (gzip! other-gz "[1 2 3]")
      (spit cp-plain (pr-str {:rainbow.checkpoint/schema-version 1 :rainbow.checkpoint/id "sha256:00"}))
      (spit schema-7 (pr-str {:rainbow.bundle/schema-version 7 :claims {}}))
      (doseq [[f why] [[empty-file #"^not a proof bundle: the file is empty -- Name a proof bundle"]
                       [random #"^not a proof bundle: the file is binary data, neither EDN text nor the binary bundle format"]
                       [cp-gz #"^not a proof bundle: the file is a gzip-compressed checkpoint -- .* To check a checkpoint, run lein verify --checkpoint \S+checkpoint\.edn\.gz <namespace>"]
                       [other-gz #"^not a proof bundle: the file is gzip-compressed and holds no checkpoint \(a proof bundle is not compressed\) -- "]
                       [cp-plain #"^not a proof bundle: the file holds a checkpoint \(a map with :rainbow\.checkpoint/id\), not a bundle map -- .* To check a checkpoint, run lein verify --checkpoint"]
                       [schema-7 #"^not a proof bundle: :rainbow\.bundle/schema-version is 7, and this version reads 1 and 2 \(plain\) and 3 \(shared\) -- "]]]
        (testing (.getName ^java.io.File f)
          (let [[ok text] (verify-bundles f)
                reason (reason-of text)]
            (is (false? ok))
            (is (some? reason) text)
            (is (re-find why (str reason)) text)
            (is (not (re-find #"schema-version is nil|expected one of" text)) text)
            (is (not (raw? text)) text)
            (testing "share-bundle gives the same reason for the same input"
              (let [[result stext] (share f out)]
                (is (false? result))
                (is (= (str "FAIL share-bundle " f " -> " out " -- " reason "\n") stext))
                (is (not (.exists out))))))))
      (finally (delete-tree dir)))))

(deftest check-bundle-of-a-non-bundle-value-says-what-it-is
  (doseq [[v why] [[nil #"holds no EDN value"]
                   [[1 2] #"holds a vector, not a bundle map"]
                   [{:hello 1} #"no :rainbow\.bundle/schema-version key"]]]
    (let [r (main/check-bundle v)]
      (is (false? (:ok? r)))
      (is (re-find #"^not a proof bundle: " (:error r)) (:error r))
      (is (re-find why (:error r)) (:error r))
      (is (not (re-find #"schema-version is nil" (:error r))) (:error r)))))

;; ------------------------------------------------------------ B-20261103-5

(defn- verify-checkpoint [path]
  (let [result (atom nil)
        text (with-out-str (reset! result (#'main/verify-namespace-main ["--checkpoint" (str path) "rainbow.unused"])))]
    [@result text]))

(deftest verify-checkpoint-on-a-file-that-is-not-a-checkpoint-says-what-it-is
  (let [dir (temp-dir)
        bundle-file (java.io.File. dir "identities.edn")
        empty-file (java.io.File. dir "empty.edn")
        schema-2 (java.io.File. dir "schema-2.edn")]
    (try
      (main/write-bundle! (str bundle-file) (bundle))
      (spit empty-file "")
      (spit schema-2 (pr-str {:rainbow.checkpoint/schema-version 2 :rainbow.checkpoint/id "sha256:00"}))
      (testing "a proof bundle"
        (let [[ok text] (verify-checkpoint bundle-file)]
          (is (false? ok))
          (is (re-find #"FAIL checkpoint \S+identities\.edn is not a checkpoint this version reads: the file is a proof bundle \(schema 1\), not a checkpoint \(:day54/unsupported-schema\) -- To check a proof bundle, run lein verify --bundle \S+identities\.edn\." text) text)
          (is (not (re-find #"above" text)) text)))
      (testing "an empty file"
        (let [[ok text] (verify-checkpoint empty-file)]
          (is (false? ok))
          (is (re-find #"FAIL checkpoint \S+empty\.edn is not a checkpoint this version reads: the file is empty \(:day54/unsupported-schema\) -- Name a checkpoint file" text) text)
          (is (not (re-find #"above" text)) text)))
      (testing "a checkpoint of another schema"
        (let [[ok text] (verify-checkpoint schema-2)]
          (is (false? ok))
          (is (re-find #"the file is a checkpoint of schema 2, and this version reads schema 1 \(:day54/unsupported-schema\) -- Use the Rainbow release" text) text)
          (is (not (re-find #"above" text)) text)))
      (finally (delete-tree dir)))))

;; ------------------------------------------------------------ B-20261110-1, B-20261109-1

(deftest a-byte-order-mark-before-a-bundle-is-skipped
  ;; E2E 2026-11-10 T-N17, T-V01: verify --bundle and share-bundle said 'more than one EDN form'
  (let [dir (temp-dir) plain (java.io.File. dir "plain.edn") bom (java.io.File. dir "bom.edn")
        out (java.io.File. dir "out.edn") cp-bom (java.io.File. dir "checkpoint-bom.edn")]
    (try
      (main/write-bundle! (str plain) (bundle))
      (spit bom (str "\uFEFF" (slurp plain)))
      (is (= [(unchecked-byte 0xEF) (unchecked-byte 0xBB) (unchecked-byte 0xBF)]
             (take 3 (java.nio.file.Files/readAllBytes (.toPath bom)))))
      (is (= (main/read-bundle (str plain)) (main/read-bundle (str bom))))
      (let [[ok text] (verify-bundles bom)]
        (is (true? ok) text)
        (is (not (re-find #"FAIL|more than one EDN form" text)) text))
      (testing "share-bundle reads it too, as it reads the file without the mark"
        (let [[result text] (share bom out)
              out-plain (java.io.File. dir "out-plain.edn")
              [result-plain] (share plain out-plain)]
          (is (true? result) text)
          (is (true? result-plain))
          (is (not (re-find #"FAIL" text)) text)
          (is (= (main/read-bundle (str out-plain)) (main/read-bundle (str out))))))
      (testing "verify --checkpoint on it says it is a bundle, not a Symbol"
        (let [[ok text] (verify-checkpoint bom)]
          (is (false? ok))
          (is (re-find #"the file is a proof bundle \(schema 1\), not a checkpoint" text) text)))
      (testing "verify --checkpoint on a plain checkpoint with the mark names the mark"
        (spit cp-bom (str "\uFEFF" (pr-str {:rainbow.checkpoint/schema-version 1 :rainbow.checkpoint/id "sha256:00"})))
        (let [[ok text] (verify-checkpoint cp-bom)]
          (is (false? ok))
          (is (re-find #"is not a checkpoint this version reads: the file starts with a UTF-8 byte order mark \(U\+FEFF\).* -- Save the file without the mark" text) text)))
      (finally (delete-tree dir)))))

(deftest a-read-error-that-is-not-a-cut-short-file-names-the-reader-message
  ;; E2E 2026-11-09 T-S05: #= in a bundle got 'Check that the file is complete (a copy cut short ...)'
  (let [dir (temp-dir) dispatch (java.io.File. dir "dispatch.edn") ratio (java.io.File. dir "ratio.edn")
        cut (java.io.File. dir "cut.edn") out (java.io.File. dir "out.edn")]
    (try
      (spit dispatch "{:rainbow.bundle/schema-version #=(+ 1 0)}")
      (spit ratio "{:rainbow.bundle/schema-version 1\n :claims {} :x 1/0}")
      (spit cut "{:rainbow.bundle/schema-version 1 :claims {")
      (doseq [[f why] [[dispatch #"^not readable as a proof bundle: No dispatch macro for: = -- Check the EDN on line 1, where the reader stopped; "]
                       [ratio #"^not readable as a proof bundle: Divide by zero -- Check the EDN on line 2, where the reader stopped; "]
                       [cut #"^not readable as a proof bundle: EOF while reading.* -- Check that the file is complete \(a copy cut short"]]]
        (testing (.getName ^java.io.File f)
          (let [[ok text] (verify-bundles f) reason (reason-of text)]
            (is (false? ok))
            (is (re-find why (str reason)) text)
            (when-not (= f cut) (is (not (re-find #"cut short" text)) text))
            (is (not (raw? text)) text)
            (testing "share-bundle gives the same reason"
              (let [[result stext] (share f out)]
                (is (false? result))
                (is (= (str "FAIL share-bundle " f " -> " out " -- " reason "\n") stext)))))))
      (finally (delete-tree dir)))))

;; ------------------------------------------------------------ B-20261103-6

(defn- add! [env declaration]
  (let [r (kernel/add-declaration env (merge {:rainbow/universes [] :rainbow/transparency :opaque
                                              :rainbow/provenance {:origin :native :producer :test}
                                              :rainbow/schema-version 1}
                                             declaration))]
    (assert (= :accepted (:status r)) (pr-str r))
    (:environment r)))

(def ^:private axiom-env
  ;; test/P : Prop and test/p : P are axioms; test/uses-p : P := test/p uses both
  (delay
    (let [env (add! empty-env {:rainbow/kind :axiom :rainbow/aliases #{'test/P} :rainbow/type [:sort [:zero]]
                               :rainbow/value nil :rainbow/dependencies #{}})
          P (environment/resolve-id env 'test/P)
          env (add! env {:rainbow/kind :axiom :rainbow/aliases #{'test/p} :rainbow/type [:const P []]
                         :rainbow/value nil :rainbow/dependencies #{P}})
          p (environment/resolve-id env 'test/p)]
      (add! env {:rainbow/kind :theorem :rainbow/aliases #{'test/uses-p} :rainbow/type [:const P []]
                 :rainbow/value [:const p []] :rainbow/dependencies #{P p}}))))

;; A proof-module fixture whose theorem uses two axioms.
(defn extend-environment [_env] @axiom-env)
(defn theorem-ids [env] {'test/uses-p (environment/resolve-id env 'test/uses-p)})

(defn- axioms-line-pattern [env]
  (let [P (environment/resolve-id env 'test/P) p (environment/resolve-id env 'test/p)]
    (re-pattern (str "test/uses-p  axioms: test/P \\(" P "\\), test/p \\(" p "\\)"))))

(deftest axioms-are-printed-by-alias-with-their-ids
  (is (= 2 (count (kernel/axioms @axiom-env 'test/uses-p))))
  (testing "lein verify <namespace>"
    (let [result (main/verify-namespace empty-env 'rainbow.verify-p3-errors-test)
          text (with-out-str (#'main/print-result result))]
      (is (re-find #"^OK " text) text)
      (is (re-find (axioms-line-pattern @axiom-env) text) text)
      (is (not (re-find #"axioms: \(\"" text)) text)))
  (testing "lein verify --bundle"
    (let [dir (temp-dir) f (java.io.File. dir "axioms.edn")]
      (try
        (main/write-bundle! (str f) (main/proof-bundle {:checkpoint "test-base" :modules [] :base-env empty-env
                                                        :env @axiom-env :claims ['test/uses-p]}))
        (let [[ok text] (verify-bundles f)]
          (is (true? ok) text)
          (is (re-find (axioms-line-pattern @axiom-env) text) text)
          (is (not (re-find #"axioms: \(\"" text)) text))
        (finally (delete-tree dir))))))
