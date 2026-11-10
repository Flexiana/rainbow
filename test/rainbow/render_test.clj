(ns rainbow.render-test
  "The statement renderer is a view: names from the source spec only when its
  elaboration is exactly the kernel's type, explicit elision, and a legend for every
  notation it uses. A kernel literal [:nat n] prints as the decimal n, like the numeral built
  from the constructors (B-20261102-9); a statement with no hypotheses prints no arrow and no
  binder-names note (B-20261105-11). The last two tests are the internal rainbow.render-test's,
  which this public copy replaces (B-20261107-3)."
  (:require [clojure.string :as string]
            [clojure.test :refer [deftest is testing]]
            [rainbow.checkpoint :as checkpoint]
            [rainbow.data.inductive :as inductive]
            [rainbow.environment :as environment]
            [rainbow.kernel :as kernel]
            [rainbow.main :as main]
            [rainbow.math.rational.signed.lp-duality-on :as lp]
            [rainbow.render :as render]
            [rainbow.term :as term]))

(def ^:private env
  (delay (lp/extend-environment (:environment (checkpoint/load-checkpoint main/default-checkpoint)))))

(deftest the-lp-certificate-reads-like-a-signature
  (let [{:keys [text names legend elided]} (render/statement @env 'optimization/signed-lp-optimality-certificate-on)]
    (is (= :source names))
    (is (zero? elided))
    (is (string/includes? text "(primal-feasible : ∀ i ∈ rows, Σ j∈cols, M i j · x j ≤ b i)"))
    (is (string/includes? text "(gap : Σ i∈rows, b i · y i = Σ j∈cols, c j · x j)"))
    (is (string/includes? text "→ Σ j∈cols, c j · candidate j ≤ Σ j∈cols, c j · x j"))
    (is (<= (count (string/split-lines text)) 14))
    (is (= "signed/at-most" (get legend "≤")))
    (is (string/includes? (get legend "=") "signed/equivalent"))))

(deftest names-are-generated-when-no-spec-matches
  (let [id (environment/resolve-id @env 'optimization/signed-lp-optimality-certificate-on)
        decl (environment/declaration @env id)
        {:keys [names text]} (render/declaration-statement @env decl 'not/a-loaded-spec)]
    (is (= :generated names))
    (is (string/includes? text "x₁"))))

(deftest elision-is-explicit
  (let [{:keys [text elided]} (render/statement @env 'optimization/signed-lp-optimality-certificate-on {:max-depth 2})]
    (is (pos? elided))
    (is (string/includes? text "…⟨"))))

(defn- statement-text
  "The rendered text of a declaration with the given kernel type, given as data (not checked)."
  [env type]
  (:text (render/declaration-statement env {:rainbow/kind :theorem :rainbow/aliases #{'fixture/literal}
                                            :rainbow/universes [] :rainbow/type type}
                                       'fixture/literal)))

(deftest a-nat-literal-renders-as-its-decimal-like-a-constructor-numeral
  (let [env (inductive/build-environment)
        c (fn [alias & levels] [:const (environment/resolve-id env alias) (vec levels)])
        nat (c 'data/Nat)
        zero (c 'data/zero)
        succ (fn [t] [:app (c 'data/succ) t])
        eq (fn [a b] [:app [:app [:app (c 'equality/Eq [:succ [:zero]]) nat] a] b])
        two (succ (succ zero))]
    (testing "the constructor numeral renders as a decimal (the existing behaviour the literal must match)"
      (is (= "fixture/literal :\n  2 = 2" (statement-text env (eq two two)))))
    (testing "a literal renders as the same decimal as the constructor numeral"
      (is (= "fixture/literal :\n  2 = 2" (statement-text env (eq [:nat 2] two))))
      (is (= "fixture/literal :\n  2 = 2" (statement-text env (eq [:nat 2] [:nat 2]))))
      (is (= "fixture/literal :\n  0 = 0" (statement-text env (eq [:nat 0] zero)))))
    (testing "data/succ applied to a literal is still one numeral"
      (is (= "fixture/literal :\n  3 = 3" (statement-text env (eq (succ [:nat 2]) [:nat 3])))))
    (testing "a literal as an argument inside an application"
      (let [text (statement-text env [:pi [:pi nat nat :explicit] (eq [:app [:bound 0] [:nat 3]] [:nat 4]) :explicit])]
        (is (string/includes? text "(x₁ : ℕ → ℕ)") text)
        (is (string/ends-with? text "→ x₁ 3 = 4") text)))))

(deftest a-statement-without-hypotheses-prints-no-arrow-and-no-binder-names-note
  ;; B-20261105-11: `lein show` of a theorem whose type has no binders printed
  ;; `ux/one-is-a-nat :` / `  → ℕ` / `  -- binder names: source`: an arrow with nothing before it,
  ;; and a note about binder names the statement does not have (the explorer showed the same note).
  (let [env (inductive/build-environment)
        c (fn [alias & levels] [:const (environment/resolve-id env alias) (vec levels)])
        level [:succ [:zero]]
        nat (c 'data/Nat)
        two [:app (c 'data/succ) [:app (c 'data/succ) (c 'data/zero)]]
        eq (fn [a b] [:app [:app [:app (c 'equality/Eq level) nat] a] b])
        type (eq two two)
        value [:app [:app (c 'equality/reflexive level) nat] two]
        r (kernel/add-declaration env {:rainbow/kind :theorem :rainbow/aliases #{'fixture/two-is-two} :rainbow/universes []
                                       :rainbow/type type :rainbow/value value :rainbow/transparency :opaque
                                       :rainbow/dependencies (into (term/constants type) (term/constants value))
                                       :rainbow/provenance {:origin :native :producer :render-test} :rainbow/schema-version 1})
        env (:environment r)]
    (is (= :accepted (:status r)) (pr-str (:error r)))
    (testing "the text: the header, then the conclusion, with no arrow"
      (let [{:keys [text names]} (render/statement env 'fixture/two-is-two)]
        (is (= "fixture/two-is-two :\n  2 = 2" text))
        (is (nil? names) "no binders, so no binder names to report")))
    (testing "what lein show prints: no binder-names note"
      (let [out (with-out-str (render/print-statement env 'fixture/two-is-two))]
        (is (= "fixture/two-is-two :\n  2 = 2\n  -- =  equality/Eq\n" out))
        (is (not (string/includes? out "→")) out)
        (is (not (string/includes? out "binder names")) out)))
    (testing "a statement with a hypothesis keeps its arrow and reports its binder names"
      (let [decl {:rainbow/kind :theorem :rainbow/aliases #{'fixture/literal} :rainbow/universes []
                  :rainbow/type [:pi nat (eq [:bound 0] [:bound 0]) :explicit]}
            {:keys [text names]} (render/declaration-statement env decl 'fixture/literal)]
        (is (= "fixture/literal :\n  (x₁ : ℕ)\n  → x₁ = x₁" text))
        (is (= :generated names))))))
