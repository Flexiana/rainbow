(ns rainbow.cli-help-perms-test
  "CLI findings of the nightly E2E of 2026-11-04 and 2026-11-05:

  - B-20261105-1: `lein verify --bundle` on a file without read permission said only its path, with
    advice for a file cut short. It names the reason (permission denied) and says to check the
    file's permissions.
  - B-20261104-2: `lein share-bundle --binary --plain in out` said it expected an input and an output
    file although both were given. It says that --binary and --plain exclude each other.
  - B-20261104-3: `lein verify --help`, `lein help verify` and the same for the other commands
    printed only the alias expansion: Leiningen takes the flag before Rainbow sees it, and prints an
    alias's :doc when it has one. Every command alias carries a :doc that ends with the usage line
    the command prints."
  (:require [clojure.string :as string]
            [clojure.test :refer [deftest is testing]]
            [rainbow.main :as main]
            [rainbow.view :as view]
            [rainbow.view.lp :as lp]))

(defn- run [& args]
  (let [code (atom nil) text (with-out-str (reset! code (main/run args)))] [@code text]))

(deftest a-bundle-without-read-permission-names-the-reason
  ;; B-20261105-1, E2E run T-O03: `FAIL  t.edn -- not readable as a proof bundle: t.edn -- Check that the file is complete ...`
  (let [dir (.toFile (java.nio.file.Files/createTempDirectory "unreadable-bundle" (make-array java.nio.file.attribute.FileAttribute 0)))
        f (java.io.File. dir "unreadable.edn")]
    (try
      (spit f "{:rainbow.bundle/schema-version 1 :claims {} :declarations []}\n")
      (.setReadable f false false)
      (if (.canRead f)
        (println "cli-help-perms-test: the file stays readable (running as root?); the unreadable-file case is not exercised")
        (doseq [args [["verify" "--bundle" (str f)]]]
          (testing (pr-str args)
            (let [[code text] (apply run args)]
              (is (= 1 code) text)
              (is (re-find #"(?m)^FAIL +\S+unreadable\.edn -- permission denied: no read permission for this file -- Check the file's permissions" text) text)
              (is (not (string/includes? text "Check that the file is complete")) text)
              (is (not (re-find #"Execution error|AccessDeniedException|usage:" text)) text)))))
      (finally (.setReadable f true false) (.delete f) (.delete dir)))))

(deftest binary-and-plain-together-are-named-as-excluding-each-other
  ;; B-20261104-2, E2E run T-N13
  (doseq [args [["share-bundle" "--binary" "--plain" "in.edn" "out.edn"]
                ["share-bundle" "--plain" "--binary" "in.edn" "out.edn"]
                ["share-bundle" "--binary" "in.edn" "--plain" "out.edn"]]]
    (testing (pr-str args)
      (let [[code text] (apply run args)]
        (is (= 2 code) text)
        (is (string/includes? text "share-bundle: --binary and --plain exclude each other -- Give at most one") text)
        (is (not (string/includes? text "expected an input and an output file")) text)
        (is (re-find #"(?m)^usage: lein share-bundle " text) text)
        (is (not (re-find #"FAIL" text)) text)))))

(defn- project-aliases
  "The :aliases map of project.clj, read with the metadata Leiningen reads (an alias's :doc)."
  []
  (let [form (binding [*read-eval* false] (read-string (slurp "project.clj")))]
    (:aliases (apply hash-map (drop 3 form)))))

(deftest every-command-alias-has-a-doc-with-its-usage
  ;; B-20261104-3, E2E runs T-N01-N06, T-N29, T-N30
  (let [aliases (project-aliases)]
    (doseq [[alias expansion usages]
            [["verify" ["run" "-m" "rainbow.main" "verify"] [@#'main/verify-usage @#'main/verify-bundle-usage]]
             ["reproduce" ["run" "-m" "rainbow.main" "reproduce"] [@#'main/reproduce-usage]]
             ["share-bundle" ["run" "-m" "rainbow.main" "share-bundle"] [@#'main/share-bundle-usage]]
             ;; show-main's usage line is a local; this is its text
             ["show" ["run" "-m" "rainbow.main" "show"] ["usage: lein show some/theorem [module namespace ...]"]]
             ["explore" ["run" "-m" "rainbow.view"] [@#'view/usage]]
             ["lp-view" ["run" "-m" "rainbow.view.lp"] [@#'lp/usage]]]]
      (testing alias
        (let [value (get aliases alias) doc (:doc (meta value))]
          (is (= expansion value) "the alias still runs the same command")
          (is (string? doc) (str alias " has no :doc, so lein help prints only its expansion"))
          (when (string? doc)
            (is (not (string/starts-with? doc "usage:")) "the doc says first what the command does")
            (doseq [u usages]
              (is (string/includes? doc u) (str "the doc shows the usage line the command prints: " u)))))))
    (testing "show prints the usage line the doc quotes"
      (let [[code text] (run "show")]
        (is (= 2 code))
        (is (string/includes? text "usage: lein show some/theorem [module namespace ...]") text)))))
