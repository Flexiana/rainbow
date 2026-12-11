(ns rainbow.view-lp-test
  "The LP Certificate Viewer (lein lp-view) gives rainbow.or.lp-certificate's own verdicts, every step
  of an accepted certificate is kernel-checked, negative controls are refused, and a tampered
  certificate is refused in the written page."
  (:require [clojure.java.io :as io]
            [clojure.java.shell :as shell]
            [clojure.string :as string]
            [clojure.test :refer [deftest is testing]]
            [rainbow.kernel :as kernel]
            [rainbow.or.lp-certificate :as lp]
            [rainbow.view :as view]
            [rainbow.view.lp :as lp-view]))

(def ^:private env (delay (lp-view/environment)))

(def ^:private penalty-mix {:matrix [[1 1] [1 0]] :capacities [4 3] :margins [2 -1]})
(def ^:private penalty-certificate {:plan [3 0] :prices [0 2]})

(defn- verdicts [instance certificate]
  (let [data (lp-view/view-data @env instance certificate)
        e (first (:examples data))]
    [(:status (lp/certify @env (merge instance certificate))) (get-in e [:certify :status]) e]))

(defn- kernel-marks [steps]
  (for [x (tree-seq coll? seq (dissoc steps :controls)) :when (and (map? x) (:kernel x))] (:kernel x)))

(deftest lp-view-agrees-with-the-certificate-checker
  (doseq [[label instance certificate expected]
          [["optimal, with a penalty" penalty-mix penalty-certificate :certified]
           ["fractional dual price" {:matrix [[1 1 1] [2 0 0] [0 1 0]] :capacities [10 8 5] :margins [3 1 -2]} {:plan [4 5 0] :prices [0 3/2 1]} :certified]
           ["cost problem" {:sense :minimize :matrix [[-1 -1]] :capacities [-4] :margins [2 3]} {:plan [4 0] :prices [2]} :certified]
           ["equality row with a free price" {:sense :minimize :matrix [[1 0]] :capacities [6] :equalities [{:row [1 1] :value 10}] :margins [2 5]}
            {:plan [6 4] :prices [3] :equality-prices [-5]} :certified]
           ["suboptimal plan" penalty-mix {:plan [2 0] :prices [0 2]} :rejected]
           ["infeasible plan" penalty-mix {:plan [5 0] :prices [0 2]} :rejected]]]
    (testing label
      (let [[direct viewed e] (verdicts instance certificate)]
        (is (= expected direct viewed))
        (when (= :certified expected)
          (is (every? #{:checked} (kernel-marks (:steps e))) "every step of an accepted certificate is kernel-checked")
          (is (every? empty? (map :axioms (get-in e [:certify :declarations])))))
        (is (every? #(= :rejected (:kernel %)) (vals (get-in e [:steps :controls]))) "negative controls are refused")))))

(deftest a-tampered-certificate-is-refused-in-the-written-page
  (let [dir (str (doto (java.io.File/createTempFile "rainbow-lp-view" "") (.delete)))
        tampered {:plan [3 0] :prices [0 1]}                ; the price of row 2 lowered from 2 to 1
        data (lp-view/view-data @env penalty-mix tampered)
        _ (view/write-page! dir "scripts/lp-view.html" "lp-view.json" data false)
        text (slurp (io/file dir "lp-view.json"))
        e (first (:examples data))]
    (is (= :rejected (get-in e [:certify :status]) (:status (lp/certify @env (merge penalty-mix tampered)))))
    (is (some? (get-in e [:certify :kernel-category])))
    (testing "the step that fails is named: the prices no longer cover the margin of x1, and the gap is open"
      (is (= [:rejected :checked] (map #(get-in % [:covers-margin :kernel]) (get-in e [:steps :columns]))))
      (is (= :rejected (get-in e [:steps :objectives-equal :kernel])))
      (is (= "-3" (get-in e [:steps :gap]))))
    (testing "the written files carry the refusal, the page inline"
      (is (= (view/json data) text))
      (is (string/includes? text "\"status\":\"rejected\""))
      (is (= text (second (re-find #"(?s)<script id=\"rainbow-data\" type=\"application/json\">(.*?)</script>"
                                   (slurp (io/file dir "index.html")))))))))

(deftest the-page-text-for-an-instance-without-labels
  ;; B-20261030-4: the minimal instance (no :variables) printed the legend "x1 = ; x2 = ."; a
  ;; :variables list shorter than the columns, or an entry without :label, broke the page
  (testing "every column gets a name and a string label, in order"
    (is (= [{:name "x1" :label ""} {:name "x2" :label ""}] (lp-view/page-variables nil 2)))
    (is (= [{:name "chairs" :label ""} {:name "x2" :label ""}] (lp-view/page-variables [{:name "chairs"}] 2)))
    (is (= [{:name "x1" :label "tables"} {:name "x2" :label ""}] (lp-view/page-variables [{:label "tables"} "junk" {:name "x3"}] 2)))
    (is (= ["Row 1" "Row 2"] (lp-view/page-constraints nil 2)))
    (is (= ["wood" "Row 2" "Row 3"] (lp-view/page-constraints ["wood"] 3)))
    (is (= ["wood" "nails"] (lp-view/page-constraints ["wood" "nails" "glue"] 2))))
  (testing "the viewer's data for the minimal instance carries empty labels, and the page lists none of them"
    (let [e (first (:examples (lp-view/view-data @env penalty-mix penalty-certificate)))
          html (slurp "scripts/lp-view.html")]
      (is (= [{:name "x1" :label ""} {:name "x2" :label ""}] (:variables e)))
      (is (= ["Row 1" "Row 2"] (:constraints e)))
      (is (string/includes? html "e.variables.filter(function (x) { return x.label && String(x.label).trim(); })"))
      (is (string/includes? html "(legend ? legend + \". \" : \"\")"))))
  (testing "the paragraph under the program reads \"an “at least” row\""
    (let [html (slurp "scripts/lp-view.html")]
      (is (string/includes? html "an “at least” row is negated"))
      (is (not (string/includes? html "a “at least”"))))))

(defn- js-array [strings] (str "[" (string/join ", " (map pr-str strings)) "]"))

(defn- page-linform
  "The page's own linform (scripts/lp-view.html) run by node on coefficients and names, or nil when
  node is not installed."
  [coeffs names]
  (let [html (slurp "scripts/lp-view.html")
        start (string/index-of html "  function parts(s) {")
        end (string/index-of html "  // a written-out evaluation")
        source (str (subs html start end)
                    "process.stdout.write(linform(" (js-array coeffs) ", " (js-array names) "));")]
    (try (let [{:keys [exit out err]} (shell/sh "node" "-e" source)]
           (is (zero? exit) err)
           out)
         (catch java.io.IOException _ nil))))

(deftest a-coefficient-does-not-run-into-a-multi-letter-name
  ;; B-20261030-6: the program read "2chairs − x2"; a longer name gets a dot, a one-letter one does not
  (let [html (slurp "scripts/lp-view.html")]
    (is (string/includes? html "+ times(mag, vars[j])"))
    (is (not (string/includes? html "mag + v(vars[j])"))))
  (when-let [out (page-linform ["2" "-1" "3/2"] ["chairs" "x2" "tables"])]
    (is (= (str "2·<var class=\"v\">chairs</var>"
                " − <var class=\"v\">x<sub>2</sub></var>"
                " + <span class=\"frac\" aria-label=\"3 over 2\"><span>3</span><span>2</span></span>·<var class=\"v\">tables</var>")
           out)))
  (when-let [out (page-linform ["2" "1" "-5"] ["x1" "chairs" "y"])]
    (is (= (str "2<var class=\"v\">x<sub>1</sub></var>"
                " + <var class=\"v\">chairs</var>"
                " − 5<var class=\"v\">y</var>")
           out))))

;; B-20261103-1: 1.5.3 made certify exact past a long (B-20261102-1) but the viewer's own steps still
;; subtracted and multiplied Longs with overflow-checked arithmetic, so lein lp-view printed
;; "FAIL lp-view ... -- long overflow" for the very instances the 1.5.3 regression test certifies.
(def ^:private beyond-a-long
  {"a -2^63 margin" [{:matrix [[1]] :capacities [1] :margins [Long/MIN_VALUE]} {:plan [0] :prices [0]}]
   "a -2^63 coefficient" [{:matrix [[Long/MIN_VALUE]] :capacities [0] :margins [-1]} {:plan [0] :prices [0]}]
   "an objective past 2^63" [{:matrix [[1]] :capacities [18446744073709551616N] :margins [4294967296]}
                             {:plan [18446744073709551616N] :prices [4294967296]}]})

(deftest the-viewer-computes-its-steps-beyond-a-long
  (doseq [[label [instance certificate]] beyond-a-long]
    (testing label
      (let [data (lp-view/view-data @env instance certificate)
            e (first (:examples data))]
        (is (map? e))
        (is (#{:certified :rejected} (get-in e [:certify :status])))))))

;; B-20261103-2: when certify's cost estimate refused before the kernel ran (preflight :over-budget),
;; lein lp-view printed "certify: rejected " with no reason, and the page called the estimate a
;; kernel reason ("Refused: this certificate does not prove the plan optimal") and advised raising
;; :reductions, which lp-view cannot do.
;; Since B-20261102-5 the estimate admits every instance here at the default budget (the kernel
;; checks them in milliseconds), so the refusal is provoked the way it really arises: lp-view run
;; under a budget far below what the certificate needs. The environment is built first, outside it.
(deftest an-estimate-refusal-is-named-as-an-estimate
  (let [[instance certificate] (beyond-a-long "an objective past 2^63")
        built @env
        e (first (:examples (binding [kernel/*reduction-budget* 2]
                              (lp-view/view-data built instance certificate))))
        c (:certify e)
        line (lp-view/certify-line c)]
    (testing "certify refused it on the estimate, not in the kernel"
      (is (= :rejected (:status c)))
      (is (= "estimate" (:refused-by c)))
      (is (string/includes? (:message c) "Predicted cost")))
    (testing "the CLI line carries the reason and says how to have the kernel decide"
      (is (string/includes? line (:message c)))
      (is (string/includes? line "cost estimate"))
      (is (string/includes? line "{:preflight? false}")))
    (testing "the advice works: without the estimate the kernel certifies it"
      (is (= :certified (:status (lp/certify @env (merge instance certificate) {:preflight? false})))))
    (testing "the page words the refusal by its kind"
      (let [html (slurp "scripts/lp-view.html")]
        (is (string/includes? html "cert[\"refused-by\"] === \"estimate\""))
        (is (string/includes? html "not a kernel refusal"))
        (is (string/includes? html "{:preflight? false}")))))
  (testing "a kernel refusal is still named as one, with its category"
    (let [c (:certify (first (:examples (lp-view/view-data @env penalty-mix {:plan [3 0] :prices [0 1]}))))]
      (is (= "kernel" (:refused-by c)))
      (is (string/includes? (lp-view/certify-line c) (:kernel-category c)))))
  (testing "a certified certificate prints its objective"
    (let [c (:certify (first (:examples (lp-view/view-data @env penalty-mix penalty-certificate))))]
      (is (nil? (:refused-by c)))
      (is (= "certify: certified 6" (lp-view/certify-line c))))))

;; B-20261105-8: a certificate the kernel refuses printed
;; "wrote lp-out/refused/index.html and lp-view.json; certify: rejected :kernel/type-mismatch", a kernel
;; category that reads like an internal error, while the page names the comparison that failed
;; (row 2, 4 <= 3). The line now leads with the first failing step, in the page's order.
(def ^:private over-capacity
  [{:matrix [[1 1] [1 0]] :capacities [4 3] :margins [2 1]} {:plan [4 0] :prices [1 1]}])

(deftest a-kernel-refusal-names-the-first-failing-step
  (let [[instance certificate] over-capacity
        built @env
        e (first (:examples (lp-view/view-data built instance certificate)))]
    (testing "the kernel refused it, and only row 2 is over its capacity"
      (is (= :rejected (get-in e [:certify :status])))
      (is (= "kernel" (get-in e [:certify :refused-by])))
      (is (some? (get-in e [:certify :kernel-category])))
      (is (= [:checked :rejected] (map #(get-in % [:within-capacity :kernel]) (get-in e [:steps :rows])))))
    (testing "the first failing step is that row, with its numbers"
      (is (= "row 2, use 4 <= capacity 3" (lp-view/first-failing-step e)))
      (is (string/starts-with? (lp-view/certify-line (:certify e) e)
                               "certify: rejected -- first failing step: row 2, use 4 <= capacity 3 -- kernel category ")))
    (testing "lein lp-view's last line leads with it, then the kernel category"
      (let [dir (doto (java.io.File/createTempFile "rainbow-lp-view-step" "") (.delete) (.mkdirs))
            write (fn [name value] (let [f (io/file dir name)] (spit f (pr-str value)) (str f)))
            out (str (io/file dir "out"))
            code (atom nil)
            output (with-redefs [lp-view/environment (fn [& _] built)]
                     (with-out-str (reset! code (lp-view/run [(write "instance.edn" instance) (write "certificate.edn" certificate) out]))))]
        (is (= 1 @code) output)
        (is (string/includes? output (str "wrote " out "/index.html and lp-view.json; certify: rejected -- first failing step: row 2, use 4 <= capacity 3"))
            output)
        (is (string/includes? output (str (get-in e [:certify :kernel-category]))) output))))
  (testing "each kind of step is named, in the page's order"
    (doseq [[certificate expected]
            [[{:plan [-1 0] :prices [0 2]} "plan x1 = -1 >= 0"]
             [{:plan [3 0] :prices [0 1]} "x1, column price 1 >= margin 2"]
             [{:plan [3 0] :prices [-1 3]} "row 1, price y1 = -1 >= 0"]
             [{:plan [2 0] :prices [0 2]} "objective, plan value 4 = bound 6 (gap 2)"]]]
      (let [e (first (:examples (lp-view/view-data @env penalty-mix certificate)))]
        (is (= :rejected (get-in e [:certify :status])) (pr-str certificate))
        (is (= expected (lp-view/first-failing-step e)) (pr-str certificate))
        (is (string/includes? (lp-view/certify-line (:certify e) e) (str "first failing step: " expected)) (pr-str certificate)))))
  (testing "a certified certificate has no failing step, and its line is unchanged"
    (let [e (first (:examples (lp-view/view-data @env penalty-mix penalty-certificate)))]
      (is (nil? (lp-view/first-failing-step e)))
      (is (= "certify: certified 6" (lp-view/certify-line (:certify e) e))))))

;; B-20261105-3: the page had no viewport meta, so a phone laid it out at 980 px and scaled it to
;; 375 (11 px text at about 4 px). The Proof Explorer has the tag; the page now carries the same one,
;; and the program and its picture stack in one column below 820 px.
(deftest the-page-is-laid-out-for-a-phone
  (let [html (slurp "scripts/lp-view.html")
        explorer (slurp "scripts/proof-explorer.html")
        tag "<meta name=\"viewport\" content=\"width=device-width, initial-scale=1\">"]
    (is (string/includes? explorer tag))
    (is (string/includes? html tag))
    (is (some-> (string/index-of html tag) (< (string/index-of html "<style>"))) "in the head, before the styles")
    (is (string/includes? html "@media (max-width: 820px) { .grid2 { grid-template-columns: minmax(0, 1fr); } }"))
    (is (string/includes? html ".tablebox { overflow-x: auto;") "wide tables scroll inside their box, not the page")))

(deftest long-max-negative-controls-do-not-prevent-a-page
  ;; Isolate each inc site: objective, activity, capacity. A BigInt already past
  ;; Long/MAX_VALUE did not expose this boundary in the earlier regression.
  (doseq [[label instance certificate]
          [["objective" {:matrix [[1]] :capacities [1] :margins [Long/MAX_VALUE]}
            {:plan [1] :prices [Long/MAX_VALUE]}]
           ["activity" {:matrix [[Long/MAX_VALUE]] :capacities [9223372036854775808N] :margins [0]}
            {:plan [1] :prices [0]}]
           ["capacity" {:matrix [[1]] :capacities [Long/MAX_VALUE] :margins [0]}
            {:plan [0] :prices [0]}]
           ["all three" {:matrix [[1]] :capacities [Long/MAX_VALUE] :margins [1]}
            {:plan [Long/MAX_VALUE] :prices [1]}]]]
    (testing label
      (let [data (lp-view/view-data @env instance certificate)
            example (first (:examples data))
            dir (.toFile (java.nio.file.Files/createTempDirectory "lp-long-max" (make-array java.nio.file.attribute.FileAttribute 0)))]
        (is (= :certified (get-in example [:certify :status])))
        (is (every? #{:checked} (kernel-marks (:steps example))))
        (is (every? #(= :rejected (:kernel %)) (vals (get-in example [:steps :controls]))))
        (view/write-page! (.getPath dir) "scripts/lp-view.html" "lp-view.json" data false)
        (is (.isFile (io/file dir "index.html")))
        (is (= (view/json data) (slurp (io/file dir "lp-view.json"))))))))
