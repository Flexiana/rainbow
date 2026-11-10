(ns rainbow.ci-kernel-tests-test
  "CI runs every shipped test of the trusted base and of a kernel soundness or claim-integrity fix
  (B-20261102-23: ci.yml said it ran the kernel tests but ran only rainbow.kernel-test and
  rainbow.inductive-identity-test, so the regression test of the 1.5.2 Security fix,
  rainbow.kernel-content-id-collision-test, and the other kernel regressions never ran in CI)."
  (:require [clojure.java.io :as io]
            [clojure.string :as string]
            [clojure.test :refer [deftest is testing]]))

(def ^:private named-regressions
  "Kernel and trusted-base tests whose file name does not start with kernel_. Every
  test/rainbow/kernel_*_test.clj is added from the tree, so a new one cannot be left out."
  '#{rainbow.inductive-identity-test     ; inductive block ids
     rainbow.data.inductive-test         ; positivity, forged block ids, standalone members
     rainbow.level-equivalence-test      ; universe levels compared by value (1.4.4)
     rainbow.names-id-test               ; claim integrity A1: the names id covers the aliases
     rainbow.canonical-encoding-test     ; the encoding content ids hash
     rainbow.term-substitution-test})    ; term/shift and term/instantiate against their reference

(defn- file->ns [^java.io.File f]
  (-> (.getPath f) (string/replace #"^test/" "") (string/replace #"\.clj$" "")
      (string/replace "/" ".") (string/replace "_" "-") symbol))

(defn- ns->file [ns-sym]
  (io/file "test" (str (-> (name ns-sym) (string/replace "." "/") (string/replace "-" "_")) ".clj")))

(defn- kernel-test-files []
  (->> (.listFiles (io/file "test/rainbow"))
       (filter #(re-matches #"kernel_.+_test\.clj" (.getName ^java.io.File %)))
       (map #(io/file "test/rainbow" (.getName ^java.io.File %)))))

(defn- ci-test-steps
  "The namespaces of each `run: lein test ...` line of the workflow, one vector per step."
  []
  (for [[_ nss] (re-seq #"(?m)^\s*run:\s*lein test\s+([^\n]+)$" (slurp ".github/workflows/ci.yml"))]
    (mapv symbol (string/split (string/trim nss) #"\s+"))))

(deftest every-kernel-regression-runs-in-ci
  (let [steps (ci-test-steps)
        in-ci (set (mapcat identity steps))
        required (into named-regressions (map file->ns) (kernel-test-files))]
    (is (seq steps) "the workflow has lein test steps")
    (is (contains? required 'rainbow.kernel-content-id-collision-test) "the 1.5.2 Security regression is found")
    (is (empty? (remove in-ci (sort required))) "kernel regression tests CI does not run")))

(deftest every-ci-test-namespace-is-in-the-tree
  (doseq [step (ci-test-steps) ns-sym step]
    (testing (str ns-sym)
      (is (.isFile (ns->file ns-sym))))))

