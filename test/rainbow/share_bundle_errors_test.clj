(ns rainbow.share-bundle-errors-test
  (:require [clojure.string :as string]
            [clojure.test :refer [deftest is testing]]
            [rainbow.main :as main]))

(defn- temp-dir []
  (.toFile (java.nio.file.Files/createTempDirectory "bundle-errors" (make-array java.nio.file.attribute.FileAttribute 0))))

(defn- delete-tree [^java.io.File f]
  (when (.isDirectory f) (run! delete-tree (.listFiles f)))
  (.delete f))

(defn- share
  "[result text] of lein share-bundle with args."
  [& args]
  (let [result (atom nil)
        text (with-out-str (reset! result (#'main/share-bundle-main (mapv str args))))]
    [@result text]))

(deftest unreadable-bundles-are-actionable-cli-failures
  (let [dir (temp-dir)
        missing (java.io.File. dir "missing.edn")
        truncated (java.io.File. dir "truncated.edn")
        out (java.io.File. dir "out.edn")]
    (try
      (spit truncated "{:claims {")
      (doseq [input [missing truncated]]
        (let [[result text] (share input out)]
          (is (false? result))
          (is (re-find #"FAIL share-bundle" text))
          (is (.contains text (str input)))
          (is (re-find #"[Cc]heck" text))
          (is (not (.exists out)))
          (is (not (re-find #"Execution error|Full report at" text)))))
      (finally (delete-tree dir)))))

;; B-20261103-3: the FAIL line's reason said what was wrong only for some refusals. A missing
;; input printed only its path (the NoSuchFileException message), and an empty file or an EDN
;; map that is not a bundle printed "only schema 1 and 2 bundles can be shared", which suggests
;; a schema-3 bundle. Every refusal now says what failed and what to do next.

(def ^:private not-a-bundle-next
  " -- Name a proof bundle: plain EDN (schema 1 or 2), shared EDN (schema 3) or the binary file share-bundle --binary writes; doc/bundles.md shows how to make one.")

(defn- fail-line [in out reason]
  (str "FAIL share-bundle " in " -> " out " -- " reason "\n"))

(deftest a-missing-input-says-no-such-file
  (let [dir (temp-dir) in (java.io.File. dir "does-not-exist.edn") out (java.io.File. dir "out.edn")]
    (try
      (let [[result text] (share in out)]
        (is (false? result))
        (is (= (fail-line in out "no such file -- Check the path of the bundle file.") text))
        (is (not (.exists out))))
      (finally (delete-tree dir)))))

(deftest an-input-that-is-a-directory-says-so
  (let [dir (temp-dir) in (java.io.File. dir "sub") out (java.io.File. dir "out.edn")]
    (try
      (.mkdir in)
      (let [[result text] (share in out)]
        (is (false? result))
        (is (= (fail-line in out "is a directory, not a bundle file -- Name the bundle file.") text))
        (is (not (.exists out))))
      (finally (delete-tree dir)))))

(deftest an-input-that-is-not-a-proof-bundle-says-what-it-is
  (let [dir (temp-dir) in (java.io.File. dir "in.edn") out (java.io.File. dir "out.edn")]
    (try
      (doseq [[content why] [["" "the file is empty"]
                             ["  \n" "the file holds no EDN value"]
                             ["{:hello 1}\n" "the map has no :rainbow.bundle/schema-version key"]
                             ["[1 2]" "the file holds a vector, not a bundle map"]
                             ["42" "the file holds a number, not a bundle map"]
                             ["{:rainbow.bundle/schema-version 7 :claims {}}"
                              ":rainbow.bundle/schema-version is 7, and this version reads 1 and 2 (plain) and 3 (shared)"]]
              mode [[] ["--plain"] ["--binary"]]]
        (testing (str (pr-str content) " " mode)
          (spit in content)
          (let [[result text] (apply share (concat mode [in out]))]
            (is (false? result))
            (is (= (fail-line in out (str "not a proof bundle: " why not-a-bundle-next)) text))
            (is (not (re-find #"schema 1 and 2 bundles can be shared" text)))
            (is (not (.exists out))))))
      (finally (delete-tree dir)))))

(deftest a-bundle-that-cannot-be-converted-names-the-problem-and-verify
  (let [dir (temp-dir) in (java.io.File. dir "in.edn") out (java.io.File. dir "out.edn")]
    (try
      (spit in (pr-str {:rainbow.bundle/schema-version 1 :declarations [{:rainbow/type [:bogus 1]}] :claims {}}))
      (let [[result text] (share in out)]
        (is (false? result))
        (is (= (fail-line in out (str "cannot convert the bundle: not a kernel term -- Check it with lein verify --bundle "
                                      in ", which reports what is malformed."))
               text))
        (is (not (.exists out))))
      (finally (delete-tree dir)))))

(def ^:private plain-bundle {:rainbow.bundle/schema-version 1 :declarations [] :claims {}})

(deftest an-output-in-a-missing-directory-says-which-directory
  (let [dir (temp-dir) in (java.io.File. dir "in.edn")
        parent (java.io.File. dir "no-such-dir") out (java.io.File. parent "out.edn")]
    (try
      (spit in (pr-str plain-bundle))
      (doseq [mode [[] ["--plain"] ["--binary"]]]
        (testing (str mode)
          (let [[result text] (apply share (concat mode [in out]))]
            (is (false? result))
            (is (= (fail-line in out (str "cannot write " out ": the directory " parent " does not exist"
                                          " -- Create it, or name an output file in an existing directory."))
                   text))
            (is (not (.exists out))))))
      (finally (delete-tree dir)))))

(deftest an-output-that-is-a-directory-says-so
  (let [dir (temp-dir) in (java.io.File. dir "in.edn") out (java.io.File. dir "out")]
    (try
      (spit in (pr-str plain-bundle))
      (.mkdir out)
      (doseq [mode [[] ["--binary"]]]
        (testing (str mode)
          (let [[result text] (apply share (concat mode [in out]))]
            (is (false? result))
            (is (= (fail-line in out (str "cannot write " out ": it is a directory -- Name an output file, not a directory."))
                   text)))))
      (finally (delete-tree dir)))))

(deftest an-unwritable-output-directory-says-permission-denied
  (let [dir (temp-dir) in (java.io.File. dir "in.edn")
        locked (java.io.File. dir "locked") out (java.io.File. locked "out.edn")]
    (try
      (spit in (pr-str plain-bundle))
      (.mkdir locked)
      (.setWritable locked false false)
      ;; root can write anywhere; the case only exists for an ordinary user
      (when-not (.canWrite locked)
        (doseq [mode [[] ["--binary"]]]
          (testing (str mode)
            (let [[result text] (apply share (concat mode [in out]))]
              (is (false? result))
              (is (string/starts-with? text (str "FAIL share-bundle " in " -> " out " -- cannot write " out ": ")) text)
              (is (re-find #"(?i)permission denied" text) text)
              (is (string/ends-with? text " -- Check that the output directory is writable.\n") text)
              (is (not (.exists out)))))))
      (finally (.setWritable locked true false) (delete-tree dir)))))

(deftest a-good-bundle-still-converts
  (let [dir (temp-dir) in (java.io.File. dir "in.edn") out (java.io.File. dir "out.edn")]
    (try
      (spit in (pr-str plain-bundle))
      (let [[result text] (share in out)]
        (is (true? result) text)
        (is (re-find #"bytes\) -> " text))
        (is (.exists out)))
      (finally (delete-tree dir)))))
