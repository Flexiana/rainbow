(ns rainbow.or.lp-certificate-shape-test
  "B-20261030-3 and B-20261030-2. certify and bound refuse an instance or certificate of the wrong
  shape -- a plan or price vector of the wrong length, a ragged matrix, an entry that is not an exact
  rational -- before any other work, naming the field; and `lein lp-view` turns every bad input of the
  2026-10-30 nightly E2E (D31-D39) into one FAIL line and exit 1, never a raw exception and never a
  page that calls a malformed certificate certified. A usage error (an unknown option, --checkpoint
  without a path) exits 2 and checks nothing (B-20261031-2)."
  (:require [clojure.java.io :as io]
            [clojure.string :as string]
            [clojure.test :refer [deftest is testing]]
            [rainbow.checkpoint :as checkpoint]
            [rainbow.math.rational.signed.decide-order :as decide-order]
            [rainbow.math.rational.signed.lp-duality-on :as lp-on]
            [rainbow.or.lp-certificate :as lp]
            [rainbow.view.lp :as lp-view]))

(def ^:private env
  (delay (-> (:environment (checkpoint/load-checkpoint "artifacts/ahof/d63-eligibility-traces/checkpoint.edn.gz"))
             lp-on/extend-environment decide-order/extend-environment)))

;; The E2E instance: maximize 2*x0 - x1 s.t. x0 + x1 <= 4, x0 <= 3; optimum x = (3, 0), y = (0, 2).
(def ^:private instance {:matrix [[1 1] [1 0]] :capacities [4 3] :margins [2 -1]})
(def ^:private good (merge instance {:plan [3 0] :prices [0 2]}))

(def ^:private blend
  {:sense :minimize :matrix [[1 0]] :capacities [6] :equalities [{:row [1 1] :value 10}]
   :equality-prices [-5] :margins [2 5] :plan [6 4] :prices [3]})

(defn- refusal [data] (select-keys (lp/shape-problem data) [:error/category :field :expected :actual :entry]))

(deftest well-formed-data-has-no-shape-problem
  (doseq [data [good blend (assoc good :sense :maximize)
                (assoc good :plan '(3 0) :prices [0N 2]) (assoc good :margins [2 -1M] :prices [0 4/2])
                ;; an all-equality instance has no <= rows: empty matrix, capacities and prices
                {:matrix [] :capacities [] :prices [] :margins [1 1] :plan [1 0]
                 :equalities [{:row [1 1] :value 1}] :equality-prices [1]}]]
    (is (nil? (lp/shape-problem data)) (pr-str data))))

(deftest a-vector-of-the-wrong-length-is-refused-naming-the-field
  (doseq [[label data expected]
          [["plan with an extra entry (the E2E certificate [3 0 7])" (assoc good :plan [3 0 7])
            {:field :plan :expected 2 :actual 3}]
           ["short plan" (assoc good :plan [3]) {:field :plan :expected 2 :actual 1}]
           ["missing plan" (dissoc good :plan) {:field :plan :expected 2 :actual :missing}]
           ["prices with an extra entry" (assoc good :prices [0 2 5]) {:field :prices :expected 2 :actual 3}]
           ["short prices" (assoc good :prices [2]) {:field :prices :expected 2 :actual 1}]
           ["missing prices" (dissoc good :prices) {:field :prices :expected 2 :actual :missing}]
           ["matrix with an extra row" (assoc good :matrix [[1 1] [1 0] [0 1]]) {:field :matrix :expected 2 :actual 3}]
           ["capacities with an extra entry" (assoc good :capacities [4 3 9]) {:field :matrix :expected 3 :actual 2}]
           ["missing capacities" (dissoc good :capacities) {:field :capacities :expected 2 :actual :missing}]
           ["margins with an extra entry" (assoc good :margins [2 -1 5]) {:field :matrix :expected 3 :actual 2 :entry [:matrix 0]}]
           ["plan longer than the columns" (assoc good :plan [3 0 0]) {:field :plan :expected 2 :actual 3}]
           ["missing margins (E2E D33)" (dissoc good :margins) {:field :margins :expected :at-least-one :actual :missing}]
           ["ragged matrix" (assoc good :matrix [[1 1] [1]]) {:field :matrix :expected 2 :actual 1 :entry [:matrix 1]}]
           ["matrix row too long" (assoc good :matrix [[1 1 0] [1 0]]) {:field :matrix :expected 2 :actual 3 :entry [:matrix 0]}]
           ["equality row too short" (assoc blend :equalities [{:row [1] :value 10}])
            {:field :equalities :expected 2 :actual 1 :entry [:equalities 0 :row]}]
           ["equality without its free price" (assoc blend :equality-prices [])
            {:field :equality-prices :expected 1 :actual 0}]
           ["free price without an equality" (assoc good :equality-prices [1])
            {:field :equality-prices :expected 0 :actual 1}]]]
    (testing label
      (is (= (assoc expected :error/category :lp-certificate/shape-mismatch) (refusal data))))))

(deftest an-entry-that-is-not-an-exact-rational-is-refused
  (doseq [[label data entry]
          [["keyword in the plan (E2E D38)" (assoc good :plan [:three 0]) [:plan 0]]
           ["string price" (assoc good :prices [0 "2"]) [:prices 1]]
           ["floating-point margin" (assoc good :margins [2 -1.0]) [:margins 1]]
           ["NaN capacity" (assoc good :capacities [##NaN 3]) [:capacities 0]]
           ["nil matrix entry" (assoc good :matrix [[1 1] [nil 0]]) [:matrix 1 0]]
           ["symbolic equality value" (assoc blend :equalities [{:row [1 1] :value 'ten}]) [:equalities 0 :value]]
           ["float in an equality row" (assoc blend :equalities [{:row [1 0.5] :value 10}]) [:equalities 0 :row 1]]
           ["float free price" (assoc blend :equality-prices [-5.0]) [:equality-prices 0]]]]
    (testing label
      (is (= {:error/category :lp-certificate/not-rational :entry entry} (select-keys (refusal data) [:error/category :entry]))))))

(deftest other-malformed-fields-are-refused
  (is (= :lp-certificate/unknown-sense (:error/category (refusal (assoc good :sense :min)))))
  (is (= :lp-certificate/shape-mismatch (:error/category (refusal (assoc good :plan 3)))))
  (is (= :lp-certificate/shape-mismatch (:error/category (refusal (assoc good :matrix [[1 1] 1])))))
  (is (= :lp-certificate/shape-mismatch (:error/category (refusal (assoc blend :equalities [[1 1]])))))
  (is (= :lp-certificate/shape-mismatch (:error/category (refusal [3 0]))))
  (is (= :lp-certificate/empty-instance (:error/category (refusal (assoc good :margins [] :plan [] :matrix [[] []])))))
  (is (= :lp-certificate/empty-instance (:error/category (refusal {:matrix [] :capacities [] :margins [1] :plan [1] :prices []})))))

;; B-20261116-2 (W47 review, slice A): shape-problem counted :capacities and :margins before its
;; vector check, so a scalar there threw "count not supported on this type" from certify and bound
;; (both call shape-problem outside their try, which catches only ExceptionInfo), and from preflight.
(deftest a-field-that-is-not-a-vector-is-refused-not-thrown
  (testing "the reviewer's scenario: a scalar :capacities"
    (let [r (lp/certify nil {:matrix [[1]] :capacities 5 :margins [1] :plan [1] :prices [1]}
                        {:alias 'optimization/shape-scalar-capacities})]
      (is (= [:rejected :lp-certificate/shape-mismatch :capacities 5]
             ((juxt :status :error/category :field :actual) r)))
      (is (= ":capacities must be a vector, not 5." (:message r)))))
  (doseq [[field value] [[:capacities 5] [:margins :x] [:capacities "4 3"] [:margins {0 2 1 -1}]
                         [:matrix 1] [:plan 3] [:prices :p] [:equalities 1] [:equality-prices 2]]]
    (testing (pr-str field value)
      (let [bad (assoc good field value)
            expected [:rejected :lp-certificate/shape-mismatch field]
            outcome (juxt :status :error/category :field)]
        (is (= expected (outcome (lp/shape-problem bad))))
        (is (string/starts-with? (:message (lp/shape-problem bad)) (str (pr-str field) " must be a vector, not ")))
        ;; refused before the environment is read, so none is needed
        (is (= expected (outcome (lp/certify nil bad {:alias 'optimization/shape-scalar}))))
        (is (= expected (outcome (lp/bound nil bad {:alias 'optimization/shape-scalar-bound}))))
        (is (= expected (outcome (lp/bound nil bad {:alias 'optimization/shape-scalar-scaled :integerize? true}))))))))

(deftest the-public-readers-refuse-a-field-that-is-not-a-vector-as-ex-info
  ;; the class of B-20261116-2: preflight counted :capacities and :margins, integer-scale and
  ;; integerize concatenated every field, before anything checked they were vectors
  (doseq [[label f] [["preflight" lp/preflight] ["integer-scale" lp/integer-scale] ["integerize" lp/integerize]]
          [field value] [[:capacities 5] [:margins :x] [:matrix 1] [:plan {0 3}]]]
    (testing (str label " " (pr-str field value))
      (let [thrown (try (f (assoc good field value)) nil
                        (catch clojure.lang.ExceptionInfo e e))]
        (is (some? thrown) "an ex-info, not a raw exception or a result")
        (is (= [:lp-certificate/shape-mismatch field] ((juxt :error/category :field) (ex-data thrown))))
        (is (= (str (pr-str field) " must be a vector, not " (pr-str value) ".") (some-> thrown ex-message))))))
  (testing "a misspelt key is still reported first by preflight, as by shape-problem"
    (let [thrown (try (lp/preflight (assoc good :capacities 5 :sence :minimize)) nil
                      (catch clojure.lang.ExceptionInfo e e))]
      (is (= :lp-certificate/unknown-key (:error/category (ex-data thrown))))
      (is (= :lp-certificate/unknown-key (:error/category (refusal (assoc good :capacities 5 :sence :minimize)))))))
  (testing "control: well-formed data reads as before"
    (is (= {:rows 2 :columns 2 :verdict :fits} (select-keys (lp/preflight good 1000000) [:rows :columns :verdict])))
    (is (= 1 (lp/integer-scale good)))
    (is (= [good 1] (lp/integerize good)))
    (is (= 6 (lp/integer-scale {:matrix [[1/2 1/3]]})) "a partial instance, as in the docstring")))

(deftest certify-and-bound-refuse-a-malformed-certificate-the-kernel-would-have-accepted
  (testing "the well-formed certificate is certified"
    (is (= :certified (:status (lp/certify @env good {:alias 'optimization/shape-good}))))
    (is (= :bounded (:status (lp/bound @env good {:alias 'optimization/shape-good-bound})))))
  (testing "the E2E certificate {:plan [3 0 7]}: the kernel check only reads the first two entries, so it
            used to come back certified naming a three-entry plan"
    (let [bad (assoc good :plan [3 0 7])
          before (with-redefs [lp/shape-problem (constantly nil)]
                   (lp/certify @env bad {:alias 'optimization/shape-unchecked}))
          r (lp/certify @env bad {:alias 'optimization/shape-extra})]
      (is (= :certified (:status before)) "without the check this was certified")
      (is (= [:rejected :lp-certificate/shape-mismatch :plan 2 3]
             ((juxt :status :error/category :field :expected :actual) r)))
      (is (not (contains? r :declarations)) "no declaration is checked or reported")
      (is (= :rejected (:status (lp/bound @env bad {:alias 'optimization/shape-extra-bound}))))))
  (testing "short vectors and non-numbers no longer throw from preflight"
    (doseq [[bad category] [[(assoc good :plan [3]) :lp-certificate/shape-mismatch]
                            [(assoc good :prices [2]) :lp-certificate/shape-mismatch]
                            [(assoc good :plan [:three 0]) :lp-certificate/not-rational]
                            [(dissoc good :margins) :lp-certificate/shape-mismatch]]]
      (doseq [f [#(lp/certify @env bad {:alias 'optimization/shape-short})
                 #(lp/bound @env bad {:alias 'optimization/shape-short-bound})
                 #(lp/bound @env bad {:alias 'optimization/shape-short-scaled :integerize? true})
                 #(lp/certify @env bad {:alias 'optimization/shape-short-reflect :proof :reflection :preflight? false})]]
        (is (= [:rejected category] ((juxt :status :error/category) (f))) (pr-str bad))))))

;; ---- lein lp-view ------------------------------------------------------------

(defn- temp-dir []
  (str (doto (java.io.File/createTempFile "rainbow-lp-view-shape" "") (.delete) (.mkdirs))))

(defn- lp-view
  "Runs lein lp-view's entry point on files holding the given texts; [exit output out-dir-written?]."
  [instance-text certificate-text & flags]
  (let [dir (temp-dir)
        write (fn [name text] (let [f (io/file dir name)] (when text (spit f text)) (str f)))
        out (str (io/file dir "out"))
        code (atom nil)
        output (with-out-str
                 (reset! code (lp-view/run (concat [(write "instance.edn" instance-text)
                                                    (write "certificate.edn" certificate-text) out]
                                                   flags))))]
    [@code output (.exists (io/file out "lp-view.json"))]))

(def ^:private instance-text "{:matrix [[1 1] [1 0]] :capacities [4 3] :margins [2 -1]}")

(deftest lp-view-refuses-each-bad-input-with-one-fail-line
  (doseq [[label [instance-text certificate-text & flags] expected]
          [["missing instance file (D31)" [nil "{:plan [3 0] :prices [0 2]}"] "no such file"]
           ["truncated instance (D32)" ["{:matrix [[1 1] [1 0]] :capacities [4 3] :margins [2 -1]" "{:plan [3 0] :prices [0 2]}"]
            "not readable EDN"]
           ["instance without :margins (D33)" ["{:matrix [[1 1] [1 0]] :capacities [4 3]}" "{:plan [3 0] :prices [0 2]}"]
            ":lp-certificate/shape-mismatch"]
           ["three-entry plan (D34)" [instance-text "{:plan [3 0 7] :prices [0 2]}"] ":plan must have 2 entries"]
           ["short prices (D36)" [instance-text "{:plan [3 3] :prices [2]}"] ":prices must have 2 entries"]
           ["short plan (D37)" [instance-text "{:plan [3] :prices [0 2]}"] ":plan must have 2 entries"]
           ["non-numeric plan entry (D38)" [instance-text "{:plan [:three 0] :prices [0 2]}"] ":lp-certificate/not-rational"]
           ["wrong-length margins" ["{:matrix [[1 1] [1 0]] :capacities [4 3] :margins [2 -1 5]}" "{:plan [3 0] :prices [0 2]}"]
            ":lp-certificate/shape-mismatch"]
           ["wrong-length capacities" ["{:matrix [[1 1] [1 0]] :capacities [4]}" "{:plan [3 0] :prices [0 2]}"]
            ":lp-certificate/shape-mismatch"]
           ["ragged matrix" ["{:matrix [[1 1] [1]] :capacities [4 3] :margins [2 -1]}" "{:plan [3 0] :prices [0 2]}"]
            "Row 1 of :matrix must have 2 entries"]
           ["missing certificate file" [instance-text nil] "certificate"]
           ["empty certificate file" [instance-text ""] "not an EDN map"]
           ["certificate that is not a map" [instance-text "[3 0]"] "not an EDN map"]
           ["checkpoint that does not exist (D39)" [instance-text "{:plan [3 0] :prices [0 2]}" "--checkpoint" "artifacts/no/such/checkpoint.edn.gz"]
            "--checkpoint artifacts/no/such/checkpoint.edn.gz"]]]
    (testing label
      (let [[code output written?] (apply lp-view instance-text certificate-text flags)
            lines (remove string/blank? (string/split-lines output))]
        (is (= 1 code))
        (is (= 1 (count lines)) output)
        (is (string/starts-with? (first lines) "FAIL lp-view ") output)
        (is (string/includes? output expected) output)
        (is (= 2 (count (re-seq #" -- " output))) "says what failed and what to check")
        (is (not (re-find #"Exception|Execution error|at rainbow\." output)) output)
        (is (not written?) "nothing is written")))))

;; B-20261110-1 (E2E T-V03), B-20261109-1 (E2E T-S07, T-S03): lp-view reads its files with rainbow.edn-text/read-one
(deftest lp-view-skips-a-byte-order-mark-and-reads-one-form
  (let [certificate "{:plan [3 0] :prices [0 2]}"]
    (testing "an instance or certificate saved with a UTF-8 byte order mark is certified, as without one"
      (doseq [[label i c] [["instance" (str "\uFEFF" instance-text "\n") certificate]
                           ["certificate" instance-text (str "\uFEFF" certificate "\n")]]]
        (testing label
          (let [[code output written?] (lp-view i c)]
            (is (= [0 true] [code written?]) output)
            (is (string/includes? output "certify: certified 6") output)))))
    (testing "a comment after the map is not a second form"
      (let [[code output] (lp-view (str instance-text " ; the E2E instance\n") certificate)]
        (is (= 0 code) output)))
    (testing "a second form after the map is refused, not silently ignored"
      (doseq [[role i c] [["instance" (str instance-text " {:extra 1}\n") certificate]
                          ["certificate" instance-text (str certificate "\n{:plan [9 9] :prices [9 9]}\n")]]]
        (testing role
          (let [[code output written?] (lp-view i c)
                lines (remove string/blank? (string/split-lines output))]
            (is (= [1 false] [code written?]) output)
            (is (= 1 (count lines)) output)
            (is (string/starts-with? (first lines) (str "FAIL lp-view " role " ")) output)
            (is (string/includes? output "the file holds more than one EDN form (another follows the first, which ends on line 1)") output)
            (is (string/includes? output (str "Keep only the " role " map in the file")) output)
            (is (= 2 (count (re-seq #" -- " output))) output)
            (is (not (string/includes? output "certify:")) output)))))
    (testing "a read error that is not a missing bracket gets the reader's message, not the bracket advice"
      (let [[code output written?] (lp-view "{:matrix [[1/0 1] [1 0]] :capacities [4 3] :margins [2 -1]}" certificate)]
        (is (= [1 false] [code written?]) output)
        (is (string/includes? output "FAIL lp-view instance ") output)
        (is (string/includes? output "not readable EDN on line 1: Divide by zero -- Check the EDN on line 1, where the reader stopped.") output)
        (is (not (string/includes? output "bracket")) output)
        (is (= 2 (count (re-seq #" -- " output))) output)))
    (testing "a file cut short still gets the bracket advice"
      (let [[code output] (lp-view "{:matrix [[1 1] [1 0]] :capacities [4 3] :margins [2 -1]" certificate)]
        (is (= 1 code) output)
        (is (re-find #"not readable EDN: EOF while reading.* -- Check that the file is complete EDN, with every bracket closed\." output) output)))))

(deftest lp-view-still-certifies-and-refuses-as-before
  (let [[code output written?] (lp-view instance-text "{:plan [3 0] :prices [0 2]}")]
    (is (= [0 true] [code written?]))
    (is (string/includes? output "certify: certified 6")))
  (let [[code output written?] (lp-view instance-text "{:plan [3 0] :prices [0 1]}")]
    (is (= [1 true] [code written?]) "a refused certificate is still written, as refused")
    (is (string/includes? output "certify: rejected")))
  (let [[code output] (lp-view instance-text nil)]
    (is (= 1 code))
    (is (string/includes? output "FAIL lp-view certificate"))))

(deftest lp-view-usage-errors-exit-2-and-check-nothing
  ;; B-20261031-2 (E2E D64, D67, D70): a misspelt --checkpoint was ignored and the certificate was
  ;; certified against the default checkpoint, exit 0; --checkpoint without a path exited 1
  (let [certificate "{:plan [3 0] :prices [0 2]}"]
    (doseq [[flags problem]
            [[["--chekpoint" "artifacts/no/such/checkpoint.edn.gz"] "lp-view: unknown option --chekpoint"]
             [["--ofline"] "lp-view: unknown option --ofline"]
             [["--checkpoint"] "lp-view: --checkpoint needs a path"]
             [["--checkpoint" "--offline"] "lp-view: --checkpoint needs a path"]
             [["--checkpoint" "a.edn.gz" "--checkpoint" "b.edn.gz"] "lp-view: --checkpoint given twice"]
             [["extra"] "lp-view: more than an instance, a certificate and an output directory"]]]
      (testing (pr-str flags)
        (let [[code output written?] (apply lp-view instance-text certificate flags)]
          (is (= 2 code) output)
          (is (string/includes? output problem) output)
          (is (re-find #"(?m)^usage: lein lp-view " output) output)
          (is (not (re-find #"FAIL|certify:|Exception" output)) output)
          (is (not written?) "nothing is written")))))
  (testing "a missing value names what to write"
    (let [[_ output] (lp-view instance-text "{:plan [3 0] :prices [0 2]}" "--checkpoint")]
      (is (string/includes? output "Write --checkpoint <path to checkpoint.edn.gz>, or leave the flag out to use artifacts/ahof/d63-eligibility-traces/checkpoint.edn.gz") output)))
  (testing "no certificate named is still the bare usage line"
    (let [code (atom nil) output (with-out-str (reset! code (lp-view/run ["instance.edn"])))]
      (is (= 2 @code))
      (is (re-find #"^usage: lein lp-view " output) output))))
