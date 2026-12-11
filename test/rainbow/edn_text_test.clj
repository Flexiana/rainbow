(ns rainbow.edn-text-test
  "rainbow.edn-text/read-one, the reader of every EDN file a command takes (bundles, explore sources and
  data files, LP instances and certificates): B-20261110-1 (a UTF-8 byte order mark before a valid
  file gave a wrong reason from every reader) and B-20261109-1 (a second form was silently ignored,
  and every read error got the bracket advice)."
  (:require [clojure.test :refer [deftest is testing]]
            [rainbow.edn-text :as edn-text]))

(defn- problem
  "The ex-data and message of what read-one throws on text, or :read when it reads."
  [text]
  (try (edn-text/read-one text) :read
       (catch clojure.lang.ExceptionInfo e (assoc (ex-data e) :message (.getMessage e)))))

(def ^:private instance "{:matrix [[1 1] [1 0]] :capacities [4 3] :margins [2 -1]}")

(deftest a-leading-byte-order-mark-is-skipped
  (testing "the E2E instance with the mark (T-V03) reads as the instance map, not as a symbol"
    (is (= {:matrix [[1 1] [1 0]] :capacities [4 3] :margins [2 -1]}
           (edn-text/read-one (str "\uFEFF" instance "\n")))))
  (testing "decoded from the bytes EF BB BF, as the bundle readers decode a file"
    (let [bytes (.getBytes (str "\uFEFF" instance) "UTF-8")]
      (is (= [(unchecked-byte 0xEF) (unchecked-byte 0xBB) (unchecked-byte 0xBF)] (take 3 (seq bytes))))
      (is (= (edn-text/read-one instance) (edn-text/read-one (String. ^bytes bytes "UTF-8"))))))
  (testing "only one mark, and only at the very start: anything else is still read as EDN"
    (is (= :more-than-one-form (:edn-text/problem (problem (str "\uFEFF\uFEFF" instance)))))
    (is (= :more-than-one-form (:edn-text/problem (problem (str " \uFEFF" instance))))))
  (testing "without-byte-order-mark leaves other text as it is"
    (is (= instance (edn-text/without-byte-order-mark instance)))
    (is (= "" (edn-text/without-byte-order-mark "")))
    (is (= "" (edn-text/without-byte-order-mark "\uFEFF")))))

(deftest one-form-is-read-and-a-second-is-refused
  (testing "whitespace and comments around the form are not a form"
    (is (= {:a 1} (edn-text/read-one "  ; a comment\n{:a 1}\n\n ; trailing\n")))
    (is (= {:a 1} (edn-text/read-one "{:a 1} #_{:b 2}"))))
  (testing "a file with no form reads as nil"
    (is (nil? (edn-text/read-one "")))
    (is (nil? (edn-text/read-one "\uFEFF")))
    (is (nil? (edn-text/read-one " ; only a comment\n"))))
  (testing "the E2E two-form instance (T-S07) is refused, naming the line the first form ends on"
    (let [p (problem (str instance " {:extra 1}\n"))]
      (is (= :more-than-one-form (:edn-text/problem p)))
      (is (= 1 (:edn-text/line p)))
      (is (= "the file holds more than one EDN form (another follows the first, which ends on line 1)" (:message p)))))
  (testing "on a later line"
    (is (= 3 (:edn-text/line (problem "{:a\n1\n}\n{:b 2}"))))))

(deftest a-read-error-says-whether-the-reader-ran-out-of-text
  (testing "a file cut short: EOF"
    (let [p (problem "{:matrix [[1 1] [1 0]] :capacities [4 3]")]
      (is (= :unreadable (:edn-text/problem p)))
      (is (true? (:edn-text/eof? p)))
      (is (re-find #"^EOF while reading" (:message p)))))
  (testing "a ratio 1/0 (T-S03): the reader's own message, not an EOF, with its line"
    (let [p (problem "{:matrix [[1 1]\n [1/0 0]] :capacities [4 3] :margins [2 -1]}")]
      (is (= :unreadable (:edn-text/problem p)))
      (is (false? (:edn-text/eof? p)))
      (is (= "Divide by zero" (:message p)))
      (is (= 2 (:edn-text/line p)))))
  (testing "#= (T-S05) and an unmatched delimiter are not EOFs either"
    (is (false? (:edn-text/eof? (problem "{:a #=(+ 1 2)}"))))
    (is (false? (:edn-text/eof? (problem "{:a 1}}"))))))

(deftest options-go-to-the-edn-reader
  (is (= (tagged-literal 'x 1) (edn-text/read-one {:default tagged-literal} "\uFEFF#x 1")))
  (is (= :unreadable (:edn-text/problem (problem "#x 1")))
      "without :default an unknown tag is a read error"))
