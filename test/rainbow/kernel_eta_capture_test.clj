(ns rainbow.kernel-eta-capture-test
  "B-20261109-2 (P0): the kernel's eta rule contracted fun x => F x by a negative de Bruijn shift that only
  refused indices going below zero, so an x under a binder inside F was captured by that binder. These tests
  pin the refusal and that genuine eta still contracts."
  (:require [clojure.test :refer [deftest is testing]]
            [rainbow.environment :as environment]
            [rainbow.kernel :as kernel]
            [rainbow.term :as term]))

(def P [:sort [:zero]])
(def PP [:pi P P :explicit])
(def G [:pi PP PP :explicit])
(def H [:pi G PP :explicit])
;; fun g x => g (fun y => x) x
(def lhs [:lam G [:lam P [:app [:app [:bound 1] [:lam P [:bound 1] :explicit]] [:bound 0]] :explicit] :explicit])
;; fun g => g (fun y => y)
(def rhs [:lam G [:app [:bound 0] [:lam P [:bound 0] :explicit]] :explicit])

(defn- theorem [env alias type value deps]
  (kernel/add-declaration env {:rainbow/kind :theorem :rainbow/aliases #{alias} :rainbow/universes []
                               :rainbow/type type :rainbow/value value :rainbow/transparency :opaque
                               :rainbow/dependencies deps :rainbow/schema-version 1}))

(deftest a-negative-shift-refuses-a-variable-under-a-binder
  (testing "x at depth 1 inside F is the removed binder, so shifting F by -1 must fail"
    (is (thrown? clojure.lang.ExceptionInfo
                 (term/shift [:app [:bound 1] [:lam P [:bound 1] :explicit]] -1))))
  (testing "a free variable that survives the removal still shifts down"
    (is (= [:app [:bound 0] [:lam P [:bound 2] :explicit]]
           (term/shift [:app [:bound 1] [:lam P [:bound 3] :explicit]] -1))))
  (testing "positive shifts are unchanged"
    (is (= [:lam P [:bound 3] :explicit] (term/shift [:lam P [:bound 2] :explicit] 1)))))

(deftest distinct-functions-are-not-definitionally-equal
  (is (false? (boolean (kernel/definitionally-equal? (environment/empty-environment) lhs rhs)))))

(deftest genuine-eta-still-contracts
  (testing "fun g => fun x => g x is eta-equal to fun g => g"
    (is (true? (boolean (kernel/definitionally-equal? (environment/empty-environment)
                          [:lam PP [:lam P [:app [:bound 1] [:bound 0]] :explicit] :explicit]
                          [:lam PP [:bound 0] :explicit]))))))

(deftest the-leibniz-equality-of-distinct-functions-is-refused
  ;; forall (Q : H -> Prop), Q lhs -> Q rhs  :=  fun Q h => h  was accepted before the fix, and with it
  ;; an axiom-free proof of forall R : Prop, R.
  (let [type [:pi [:pi H P :explicit] [:pi [:app [:bound 0] lhs] [:app [:bound 1] rhs] :explicit] :explicit]
        value [:lam [:pi H P :explicit] [:lam [:app [:bound 0] lhs] [:bound 0] :explicit] :explicit]
        result (theorem (environment/empty-environment) 'probe/eta-leibniz type value #{})]
    (is (not= :accepted (:status result)))))

(defn- axiom [env alias type deps]
  (kernel/add-declaration env {:rainbow/kind :axiom :rainbow/aliases #{alias} :rainbow/universes []
                               :rainbow/type type :rainbow/dependencies deps :rainbow/schema-version 1}))

(defn- id-of [env alias]
  (environment/resolve-id env alias))

(deftest an-axiom-whose-type-uses-an-axiom-passes-both-to-its-users
  ;; B-20261109-3: axiom A : forall P : Prop, P; axiom B : (fun (_ : forall P, P) => forall R : Prop, R) A;
  ;; theorem T : forall R : Prop, R := B. T transitively depends on A and B.
  (let [all-props [:pi P [:bound 0] :explicit]
        a (axiom (environment/empty-environment) 'probe/a all-props #{})
        env-a (:environment a)
        a-id (id-of env-a 'probe/a)
        b-type [:app [:lam all-props all-props :explicit] [:const a-id []]]
        b (axiom env-a 'probe/b b-type #{a-id})
        env-b (:environment b)
        b-id (id-of env-b 'probe/b)
        t (theorem env-b 'probe/t all-props [:const b-id []] #{b-id})
        env-t (:environment t)]
    (is (= :accepted (:status a) (:status b) (:status t)))
    (is (= #{a-id b-id} (kernel/axioms env-b 'probe/b)))
    (is (= #{a-id b-id} (kernel/axioms env-t 'probe/t)))))
