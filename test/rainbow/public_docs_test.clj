(ns rainbow.public-docs-test
  "The public documents a new user follows work as written (B-20261105-4, B-20261105-12). The README's
  command list names all six commands and links the guides; doc/explore.md and doc/lp-view.md name
  every option their command accepts; the LP sample in doc/examples certifies with the documented
  line and its wrong certificate is rejected; the LP examples written inline in doc/lp-view.md
  certify; the documented explore command prints the documented line; doc/examples/first-proof.clj,
  whose forms doc/first-proof.md shows, prints exactly the output the guide shows and writes a bundle
  that re-checks; doc/bundles.md gives the share-bundle syntax and what a recipient sees on a base
  mismatch, in the messages the code prints. Before the fix there was no doc page for lp-view or
  explore, no sample LP file and no guide to the REPL layer, and the README omitted share-bundle and
  show."
  (:require [clojure.edn :as edn]
            [clojure.java.io :as io]
            [clojure.string :as string]
            [clojure.test :refer [deftest is testing]]
            [rainbow.main :as main]
            [rainbow.or.lp-certificate :as lp]
            [rainbow.view :as view]
            [rainbow.view.lp :as lp-view]))

(defn- temp-dir [prefix]
  (.toFile (java.nio.file.Files/createTempDirectory prefix (make-array java.nio.file.attribute.FileAttribute 0))))

(defn- delete-tree [^java.io.File f]
  (when (.isDirectory f) (run! delete-tree (.listFiles f)))
  (.delete f))

(defn- blocks
  "The bodies of the fenced code blocks of a markdown text whose info string is `info` (\"\" for a
  bare fence)."
  [text info]
  (map second (re-seq (re-pattern (str "(?ms)^```" info "\\n(.*?)^```")) text)))

(defn- run-printing
  "[exit-code printed-text] of (f args)."
  [f args]
  (let [code (atom nil) text (with-out-str (reset! code (f args)))] [@code text]))

(defn- aliases
  "The lein aliases project.clj defines (its :aliases map, metadata and all)."
  []
  (let [form (binding [*read-eval* false] (read-string (slurp "project.clj")))]
    (set (keys (:aliases (apply hash-map (drop 3 form)))))))

(def ^:private lein-tasks
  "Leiningen's own tasks that the documents use."
  #{"repl" "run" "test" "help" "deps"})

(defn- public-docs []
  (concat ["README.md" "CONTRIBUTING.md"]
          (sort (for [^java.io.File f (.listFiles (io/file "doc")) :when (string/ends-with? (.getName f) ".md")]
                  (str "doc/" (.getName f))))))

(deftest readme-lists-every-command-and-links-the-guides
  (let [readme (slurp "README.md")
        command-list (first (filter #(string/includes? % "lein verify <namespace>") (blocks readme "sh")))
        listed (set (map second (re-seq #"(?m)^lein ([\w-]+)" (str command-list))))]
    (is command-list "the Getting started command list")
    (doseq [command ["verify" "reproduce" "share-bundle" "show" "explore" "lp-view"]]
      (is (contains? (aliases) command) (str "project.clj defines lein " command))
      (is (contains? listed command) (str "README's Getting started lists lein " command)))
    (doseq [doc ["doc/first-proof.md" "doc/explore.md" "doc/lp-view.md" "doc/bundles.md"]]
      (is (.isFile (io/file doc)) doc)
      (is (string/includes? readme (str "](" doc ")")) (str "README links " doc)))))

(deftest every-lein-command-in-the-docs-exists
  (let [known (into lein-tasks (aliases))]
    (doseq [doc (public-docs)
            [_ command] (re-seq #"\blein ([a-z][\w-]*)" (slurp doc))]
      (is (contains? known command) (str doc ": lein " command " is neither an alias nor a Leiningen task")))))

(deftest the-page-docs-name-every-option-and-the-default-checkpoint
  (doseq [[doc usage] [["doc/explore.md" @#'view/usage] ["doc/lp-view.md" @#'lp-view/usage]]]
    (testing doc
      (let [text (slurp doc)
            options (set (re-seq #"--[a-z][\w-]*" usage))]
        (is (<= 2 (count options)) usage)
        (doseq [option options]
          (is (string/includes? text (str "`" option)) (str doc " documents " option)))
        (is (string/includes? text main/default-checkpoint) "names the default checkpoint"))))
  (let [text (slurp "doc/explore.md")]
    (doseq [term ["roots" "declarations" "kernel-computed examples" "Lean badges" "loop badges" "36 MB"]]
      (is (string/includes? text term) (str "doc/explore.md explains " term)))))

(deftest the-lp-sample-certifies-with-the-documented-line
  (let [doc (slurp "doc/lp-view.md")
        out (temp-dir "lp-view-doc")]
    (try
      (testing "the sample files are shown verbatim"
        (doseq [f ["doc/examples/lp-instance.edn" "doc/examples/lp-certificate.edn"]]
          (is (string/includes? doc (string/trim (slurp f))) f)))
      (testing "the documented command certifies the sample"
        (is (string/includes? doc "lein lp-view doc/examples/lp-instance.edn doc/examples/lp-certificate.edn\n"))
        (let [dir (str out "/ok")
              [code text] (run-printing lp-view/run ["doc/examples/lp-instance.edn" "doc/examples/lp-certificate.edn" dir])]
          (is (= 0 code) text)
          (is (string/includes? text "certify: certified 6") text)
          (is (string/includes? doc (string/trim (string/replace text dir "lp-view"))) text)))
      (testing "the wrong certificate is rejected with the documented line"
        (is (string/includes? doc "lein lp-view doc/examples/lp-instance.edn doc/examples/lp-certificate-wrong.edn lp-view-wrong\n"))
        (let [dir (str out "/wrong")
              [code text] (run-printing lp-view/run ["doc/examples/lp-instance.edn" "doc/examples/lp-certificate-wrong.edn" dir])]
          (is (= 1 code) text)
          (is (string/includes? text "certify: rejected -- first failing step: x1, column price 1 >= margin 2") text)
          ;; B-20261110-2: the line ended with milestone-support's internal "(Milestone declaration rejected)"
          (is (not (string/includes? text "Milestone")) text)
          (is (string/includes? doc (string/trim (string/replace text dir "lp-view-wrong"))) text)))
      (finally (delete-tree out)))))

(deftest the-inline-lp-examples-certify
  (let [env (lp-view/environment)
        pairs (for [b (blocks (slurp "doc/lp-view.md") "clojure")
                    :let [forms (edn/read-string (str "[" b "]"))]
                    :when (= 2 (count forms))]
                forms)]
    (is (= 2 (count pairs)) "the minimizing and the equality example")
    (is (= [8 32]
           (for [[instance certificate] pairs]
             (let [result (lp/certify env (lp-view/checked-data instance certificate))]
               (is (= :certified (:status result)) (pr-str instance))
               (:objective result)))))))

(deftest the-documented-explore-command-prints-the-documented-line
  (let [doc (slurp "doc/explore.md")
        out (temp-dir "explore-doc")
        dir (str out "/explorer")
        args ["--roots" "nnrat/add-zero-right,nnrat/multiply-one-left" "--modules" "rainbow.math.rational.nnrat.identities"]]
    (try
      (is (string/includes? doc (string/join " " (concat ["lein explore" main/default-checkpoint "explorer"] args))))
      (let [[code text] (run-printing view/run (into [main/default-checkpoint dir] args))]
        (is (= 0 code) text)
        (is (string/includes? doc (string/trim (string/replace text dir "explorer"))) text))
      (finally (delete-tree out)))))

(deftest the-first-proof-guide-runs-as-written
  (let [doc (slurp "doc/first-proof.md")
        script (slurp "doc/examples/first-proof.clj")
        out (temp-dir "first-proof-doc")
        bundle-file (str out "/my-first-proof.edn")]
    (testing "the guide shows every form of the script, and the script holds every form the guide shows"
      (doseq [b (blocks doc "clojure")]
        (is (string/includes? script b) b))
      (doseq [line (string/split-lines script)
              :when (not (or (string/blank? line) (string/starts-with? line ";;") (= "(shutdown-agents)" line)))]
        (is (string/includes? doc line) line)))
    (try
      (let [expected (some->> (re-find #"(?s)<!-- output of doc/examples/first-proof.clj -->.*?```\n(.*?)```" doc)
                              second string/split-lines)
            runnable (-> script
                         (string/replace "(main/write-bundle! \"my-first-proof.edn\"" (str "(main/write-bundle! " (pr-str bundle-file)))
                         (string/replace "\n(shutdown-agents)" "\nnil"))
            printed (binding [*ns* (create-ns 'rainbow.public-docs-test.first-proof)]
                      (refer-clojure)
                      (with-out-str (load-string runnable)))]
        (is (not= script runnable) "the bundle goes to a temporary file, and the agents keep running")
        (is (seq expected) "the guide shows the whole run's output")
        (is (= expected (remove string/blank? (string/split-lines printed))) printed)
        (testing "the bundle re-checks with the kernel alone, as the guide's lein verify --bundle shows"
          (let [{:keys [ok? claims error]} (main/check-bundle (main/read-bundle bundle-file))]
            (is ok? error)
            (is (= {'my/add-zero-right :checked 'my/modus-ponens :checked}
                   (into {} (for [[alias {:keys [status]}] claims] [alias status]))))
            (is (every? empty? (map :axioms (vals claims))) "axiom-free, as the guide shows")
            (doseq [alias (keys claims)]
              (is (string/includes? doc (str "       checked   " alias "  axiom-free")) (str alias))))))
      (finally (delete-tree out)))))

(deftest bundles-doc-gives-the-share-bundle-syntax-and-what-a-recipient-sees
  (let [doc (slurp "doc/bundles.md")
        source (slurp "src/rainbow/main.clj")]
    (is (string/includes? doc "lein share-bundle [--binary|--plain] <in> <out>"))
    (is (string/includes? doc "lein share-bundle --binary identities.edn identities.bin"))
    (is (string/includes? doc "## Sending a bundle to someone"))
    (doseq [message ["could not be loaded/replayed" "Check that the checkpoint path exists and the file is readable and complete."
                     "the base modules did not reproduce the recorded environment id"
                     "the base's names do not match the recorded names id" "names not pinned"]]
      (is (string/includes? doc message) (str "doc/bundles.md quotes: " message))
      (is (string/includes? source message) (str "rainbow.main prints: " message)))))
