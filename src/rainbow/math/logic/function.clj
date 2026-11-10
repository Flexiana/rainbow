(ns rainbow.math.logic.function
  "Clojure-data constructors for reusable higher-order function predicates."
  (:require [rainbow.math.logic.proposition :as proposition]))

(defn forall
  "Builds the surface form of a dependent function type (a Pi type): BINDINGS is a sequence of
  [name type] binders (each type may mention the names bound before it) and BODY the result type.
  Returns the plain vector [:forall bindings body]; nothing is checked until the elaborator
  (elaborate/core-expression) and the kernel see it.

  Example:
    (function/forall [['x 'A]] 'x)
    ;; => [:forall [[x A]] x]"
  [bindings body] [:forall (vec bindings) body])
(defn lam
  "Builds the surface form of a lambda: BINDINGS is a sequence of [name type] binders and BODY the
  term they scope over. Returns the plain vector [:fn bindings body], unchecked.

  Example:
    (function/lam [['x 'A]] 'x)
    ;; => [:fn [[x A]] x]"
  [bindings body] [:fn (vec bindings) body])
(defn arrow
  "Builds the surface form of a non-dependent function type from two or more types, nested to the
  right: (arrow A B C) is A -> (B -> C). Returns the plain vector [:-> A B ...]; the
  elaborator rejects fewer than two types.

  Example:
    (function/arrow 'A 'B 'C)
    ;; => [:-> A B C]"
  [& values] (into [:->] values))
(defn app
  "Builds the surface form of FUNCTION applied to ARGUMENTS (one or more; the elaborator rejects
  none). Returns the plain vector [:app function argument ...].

  Example:
    (function/app 'f 'x 'y)
    ;; => [:app f x y]"
  [function & arguments] (into [:app function] arguments))
(defn const*
  "Builds a reference to the constant named ALIAS (a symbol such as 'data/Nat) at the universe
  levels LEVELS (a sequence of level terms, empty for a monomorphic constant). Returns the plain
  vector [:const alias levels]; the elaborator resolves the alias in the environment.

  Example:
    (function/const* 'data/Bool [])
    ;; => [:const data/Bool []]"
  [alias levels] [:const alias (vec levels)])

(defn equality
  "Builds the proposition LEFT = RIGHT in CARRIER, a type at universe LEVEL: equality/Eq applied
  to the carrier and both sides. Returns surface data, unchecked.

  Example:
    (function/equality [:succ [:zero]] (function/const* 'data/Nat []) [:nat 2] [:nat 2])
    ;; => [:app [:const equality/Eq [[:succ [:zero]]]] [:const data/Nat []] [:nat 2] [:nat 2]]"
  [level carrier left right]
  (app (const* 'equality/Eq [level]) carrier left right))

(defn involutive
  "Builds the statement that FUNCTION (CARRIER -> CARRIER, CARRIER at universe LEVEL) is its own
  inverse: forall value, function (function value) = value. Returns surface data, unchecked.

  Example:
    (function/involutive [:param 'u] 'A 'f)
    ;; => [:forall [[value A]] [:app [:const equality/Eq [[:param u]]] A [:app f [:app f value]] value]]"
  [level carrier function]
  (forall [['value carrier]]
          (equality level carrier
                    (app function (app function 'value))
                    'value)))

(defn injective
  "Builds the statement that FUNCTION from DOMAIN to CODOMAIN (at universe levels DOMAIN-LEVEL and
  CODOMAIN-LEVEL) is injective: forall left right, function left = function right -> left = right.
  Returns surface data, unchecked.

  Example:
    (function/injective [:param 'u] [:param 'v] 'A 'B 'f)
    ;; => [:forall [[left A] [right A]
    ;;              [same-image [:app [:const equality/Eq [[:param v]]] B [:app f left] [:app f right]]]]
    ;;     [:app [:const equality/Eq [[:param u]]] A left right]]"
  [domain-level codomain-level domain codomain function]
  (forall [['left domain] ['right domain]
           ['same-image
            (equality codomain-level codomain
                      (app function 'left) (app function 'right))]]
          (equality domain-level domain 'left 'right)))

(defn surjective
  "Builds the statement that FUNCTION from DOMAIN to CODOMAIN (at universe levels DOMAIN-LEVEL and
  CODOMAIN-LEVEL) is surjective: forall target, there exists a source with function source =
  target (proposition/existence over DOMAIN). Returns surface data, unchecked.

  Example:
    (function/surjective [:param 'u] [:param 'v] 'A 'B 'f)
    ;; => [:forall [[target B]]
    ;;     [:app [:const proposition/existence [[:param u]]] A
    ;;      [:fn [[source A]] [:app [:const equality/Eq [[:param v]]] B [:app f source] target]]]]"
  [domain-level codomain-level domain codomain function]
  (forall [['target codomain]]
          (proposition/existence
           domain-level domain
           (lam [['source domain]]
                (equality codomain-level codomain
                          (app function 'source) 'target)))))

(defn bijective
  "Builds the statement that FUNCTION is bijective: the conjunction (proposition/conjunction) of
  the `injective` and `surjective` statements built from the same arguments. Returns surface
  data, unchecked.

  Example:
    (function/bijective [:param 'u] [:param 'v] 'A 'B 'f)
    ;; => [:app [:const proposition/conjunction []] [:forall [[left A] ...] ...] [:forall [[target B]] ...]]"
  [domain-level codomain-level domain codomain function]
  (proposition/conjunction
   (injective domain-level codomain-level domain codomain function)
   (surjective domain-level codomain-level domain codomain function)))

(defn injective2
  "Builds the statement that the two-argument FUNCTION (LEFT -> RIGHT -> CODOMAIN, at universe
  levels LEFT-LEVEL, RIGHT-LEVEL and CODOMAIN-LEVEL) is jointly injective: equal images
  function left-a right-a = function left-b right-b imply left-a = left-b and right-a = right-b
  (a proposition/conjunction). Returns surface data, unchecked.

  Example:
    (function/injective2 [:param 'u] [:param 'v] [:param 'w] 'A 'B 'C 'f)
    ;; => [:forall [[left-a A] [left-b A] [right-a B] [right-b B] [same-image ...]]
    ;;     [:app [:const proposition/conjunction []]
    ;;      [:app [:const equality/Eq [[:param u]]] A left-a left-b]
    ;;      [:app [:const equality/Eq [[:param v]]] B right-a right-b]]]"
  [left-level right-level codomain-level left right codomain function]
  (forall [['left-a left] ['left-b left]
           ['right-a right] ['right-b right]
           ['same-image
            (equality codomain-level codomain
                      (app function 'left-a 'right-a)
                      (app function 'left-b 'right-b))]]
          (proposition/conjunction
           (equality left-level left 'left-a 'left-b)
           (equality right-level right 'right-a 'right-b))))
