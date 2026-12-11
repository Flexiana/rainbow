(ns rainbow.math.rational.convergence-ancestor-docs-test
  "B-20261125-11: the two ancestor convergence predicates are uninhabitable or nearly so, and their namespace
  docstrings must say so instead of advertising ordinary convergence.

  analysis/converges (rainbow.math.rational.signed.convergence) quantifies over every signed radius eps: at eps = -1 and
  n = M(-1) it asks L + 1 <= s(n) <= L - 1, which no sequence meets. convergence/converges-to
  (rainbow.math.rational.convergence) quantifies over every nonnegative rational eps, zero included: at eps = 0 it
  asks seq n <= 0 for every n >= modulus 0, so seq is eventually exactly zero and no geometric contraction with
  d0 > 0 meets it. The later modules acknowledge this and supply analysis/converges-nonnegative and the reciprocal-
  ladder rate-null predicates. The arithmetic below is the two countermodels on host rationals; the docstrings are
  what is checked."
  (:require [clojure.string :as string]
            [clojure.test :refer [deftest is testing]]
            [rainbow.math.rational.convergence]
            [rainbow.math.rational.signed.convergence]))

(defn- doc-of [ns-sym] (string/replace (:doc (meta (find-ns ns-sym))) #"\s+" " "))

(deftest negative-radius-band-is-empty
  (testing "close L eps x with eps = -1 asks L + 1 <= x <= L - 1"
    (doseq [L [-3 0 1/2 7]]
      (is (empty? (filter (fn [x] (and (<= (- L -1) x) (<= x (+ L -1)))) (range -20 20 1/4)))))))

(deftest zero-radius-forbids-geometric-sequences
  (testing "seq n = 2^-n is never <= 0, so no modulus meets eps = 0"
    (is (every? pos? (map #(/ 1 (bit-shift-left 1 %)) (range 0 60))))))

(deftest signed-convergence-docstring-states-the-vacuity
  (let [doc (doc-of 'rainbow.math.rational.signed.convergence)]
    (is (not (re-find #"the first genuinely-frontier analysis result" doc)))
    (is (re-find #"quantifies over EVERY signed radius, negative ones included" doc))
    (is (re-find #"no sequence inhabits it" doc))
    (is (re-find #"the squeeze theorem below is vacuously true" doc))
    (is (re-find #"analysis/converges-nonnegative" doc) "points at the corrected predicate")))

(deftest rational-convergence-docstring-states-the-zero-radius
  (let [doc (doc-of 'rainbow.math.rational.convergence)]
    (is (not (re-find #"the modulus is the least n with gamma\^n \* d0 <= epsilon, so convergence is exact" doc)))
    (is (re-find #"epsilon ranges over every nonnegative rational, ZERO INCLUDED" doc))
    (is (re-find #"no geometric contraction with d0 > 0 inhabits it" doc))
    (is (re-find #"analysis/rate-null" doc) "points at the reciprocal-ladder predicate")))
