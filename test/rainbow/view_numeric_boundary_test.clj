(ns rainbow.view-numeric-boundary-test
  (:require [clojure.test :refer :all] [rainbow.view :as view] [rainbow.kernel :as kernel]))

(deftest rational-display-promotes-the-denominator-offset
  (let [c {:make "make" :pair "pair" :zero [:const "zero" []] :alias (constantly "nnrat/make")}
        make-term [:app [:app [:const "make" []] [:nat 1]] [:nat Long/MAX_VALUE]]
        pair-term [:app [:app [:app [:app [:const "pair" []] [:sort [:zero]]]
                              [:sort [:zero]]] [:nat 1]] [:nat Long/MAX_VALUE]]]
    (is (= "1/9223372036854775808" (#'view/show c make-term [])))
    ;; Only isolate the normalizer boundary; exercise the real value decoder.
    (with-redefs [kernel/normalize (fn [& _] {:status :normalized :term pair-term})]
      (is (= {:q {:n 1 :d 9223372036854775808N}} (#'view/value-of c make-term))))))
