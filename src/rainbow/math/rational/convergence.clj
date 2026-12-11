(ns rainbow.math.rational.convergence
  "An epsilon-modulus predicate on a nonnegative-rational distance sequence
  `seq : Nat -> nnrat` (the distance d(x_n, limit)) with an explicit modulus:

      converges-to seq modulus  :=
        forall epsilon. forall n. (modulus epsilon <= n) -> (seq n <= epsilon)

  using the native Prop orders `nat/at-most` and `nnrat/at-most`. It is NOT ordinary
  convergence: epsilon ranges over every nonnegative rational, ZERO INCLUDED, so at
  epsilon = 0 it asks seq n <= 0 for every n >= modulus 0 -- seq must be eventually
  exactly zero. A geometric contraction (seq n = gamma^n * d0 with rational
  0 < gamma < 1) never reaches zero, so no geometric contraction with d0 > 0 inhabits it
  (for example seq n = 2^-n has no modulus at epsilon = 0). The reciprocal-ladder
  predicates replace it: analysis/rate-null (rainbow.math.rational.nnrat.harmonic-convergence)
  asks seq n <= 1/(k+1) after modulus k, and analysis/geometric-half-rate-null proves the
  geometric case.

  Requires `nat/at-most` and `nnrat/at-most` in the environment."
  (:require [rainbow.module :as module]
            [rainbow.math.milestone-support :as support]
            [rainbow.math.logic.function :as function]))

(def zero-level [:zero])
(def type-level [:succ zero-level])
(def nat (function/const* 'data/Nat []))
(def nnrat (function/const* 'nnrat/NonnegativeRational []))
(def prop 'Prop)

(defn- nat-at-most [l r] (function/app (function/const* 'nat/at-most []) l r))
(defn- nnrat-at-most [l r]
  (function/app (function/const* 'nnrat/at-most []) l r))
(defn- equality [carrier left right]
  (function/equality type-level carrier left right))

(defn- converges-to [seq modulus]
  (function/app (function/const* 'convergence/converges-to []) seq modulus))

;; The distance sequence and modulus signatures.
(def seq-type (function/arrow nat nnrat))
(def modulus-type (function/arrow nnrat nat))

;; The body of converges-to, as a term (for the unfold law).
(defn- converges-body [seq modulus]
  (function/forall
   [['epsilon nnrat] ['n nat]]
   (function/arrow (nat-at-most (function/app modulus 'epsilon) 'n)
                   (nnrat-at-most (function/app seq 'n) 'epsilon))))

;; Definitions --------------------------------------------------------------

;; converges-to seq modulus :=
;;   forall eps n. (modulus eps <= n) -> (seq n <= eps)
(def converges-to-spec
  {:name 'convergence/converges-to :kind :definition :universes []
   :type (function/arrow seq-type modulus-type prop)
   :value (function/lam [['seq seq-type] ['modulus modulus-type]]
                        (converges-body 'seq 'modulus))})

(def definition-specs [converges-to-spec])

;; Theorems -----------------------------------------------------------------

(def converges-to-unfold-spec
  {:name 'convergence/converges-to-unfold :universes []
   :type (function/forall
          [['seq seq-type] ['modulus modulus-type]]
          (equality prop (converges-to 'seq 'modulus)
                    (converges-body 'seq 'modulus)))
   :value (function/lam [['seq seq-type] ['modulus modulus-type]]
                        (function/app
                         (function/const* 'equality/reflexive [type-level])
                         prop (converges-to 'seq 'modulus)))})

(def theorem-specs [converges-to-unfold-spec])

;; Environment plumbing -----------------------------------------------------

(def deps
  "Modules this one installs on top of (see rainbow.module)."
  '[])

(defn install
  "Adds this module's own declarations."
  [checked-environment]
  (support/extend-with checked-environment :rational-convergence (concat definition-specs theorem-specs)))

(defn extend-environment [checked-environment]
  (module/install-module checked-environment 'rainbow.math.rational.convergence))
(defn definition-ids [checked-environment]
  (support/spec-ids checked-environment definition-specs))

(defn theorem-ids [checked-environment]
  (support/spec-ids checked-environment theorem-specs))
