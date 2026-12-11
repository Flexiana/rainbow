(ns rainbow.public-docstrings-test
  "B-20261105-5: every public function in the namespaces a user calls has a docstring with an example
  (quality program: a docstring with an example on every public function). The trusted-base namespaces
  (rainbow.kernel, rainbow.term, rainbow.environment, rainbow.canonical) are not listed: their docstrings
  change the trusted base and are Jiri's call. Most of these namespaces are generated from the internal
  repository, so this passes only on a tree generated after both fix-public-docstrings branches land."
  (:require [clojure.string :as string]
            [clojure.test :refer [deftest is testing]]
            [rainbow.bundle.binary]
            [rainbow.bundle.shared]
            [rainbow.checkpoint]
            [rainbow.edn-text]
            [rainbow.elaborate]
            [rainbow.main]
            [rainbow.math.logic.function]
            [rainbow.math.milestone-support]
            [rainbow.module]
            [rainbow.or.lp-certificate]
            [rainbow.proof]
            [rainbow.render]
            [rainbow.repl]
            [rainbow.reuse]
            [rainbow.search]
            [rainbow.session]
            [rainbow.simp]
            [rainbow.tactic]
            [rainbow.view]
            [rainbow.view.lp]))

;; The 23 namespaces of the 2026-W45 usability count, minus the four trusted-base namespaces, plus rainbow.edn-text
;; (the shared EDN file reader, B-20261110-1).
(def user-namespaces
  '[rainbow.elaborate rainbow.proof rainbow.tactic rainbow.simp rainbow.search rainbow.reuse rainbow.module
    rainbow.checkpoint rainbow.main rainbow.render rainbow.view rainbow.view.lp rainbow.or.lp-certificate
    rainbow.session rainbow.repl rainbow.math.logic.function rainbow.math.milestone-support
    rainbow.bundle.binary rainbow.bundle.shared rainbow.edn-text])

(defn- documented-with-example? [v]
  (let [doc (:doc (meta v))]
    (and (string? doc) (not (string/blank? doc))
         ;; an example block: a line starting with "Example" ("Example:" or "Example (given ...):")
         (boolean (re-find #"(?m)^\s*Example\b" doc)))))

(defn- missing [ns-sym]
  ;; functions and macros only: a var defined by defn/defmacro carries :arglists
  (->> (ns-publics ns-sym)
       (filter (fn [[_ v]] (:arglists (meta v))))
       (remove (fn [[_ v]] (documented-with-example? v)))
       (map key)
       sort
       vec))

(deftest every-public-function-has-a-docstring-with-an-example
  (doseq [ns-sym user-namespaces]
    (testing ns-sym
      (is (seq (filter (fn [[_ v]] (:arglists (meta v))) (ns-publics ns-sym)))
          "the namespace has public functions (the check is not vacuous)")
      (is (= [] (missing ns-sym))))))
