# Your first proof

This guide proves three small theorems at the REPL with `rainbow.repl`: you state a
goal, let the proof search find a proof or apply tactics yourself, read why a step
failed, and write the result as a proof bundle that anyone can re-check with
`lein verify --bundle`. You never write a proof term by hand; the search and the
tactics build it, and the kernel checks it.

Start a REPL in the repository root with `lein repl` and type the forms below in
order. They are also in one file, [`examples/first-proof.clj`](examples/first-proof.clj),
which runs them all:

```sh
lein run -m clojure.main doc/examples/first-proof.clj
```

The outputs below are marked *expected*: they are what the code is written to
print, and `test/rainbow/public_docs_test.clj` runs the file and compares.

## 1. The base

```clojure
(require '[rainbow.checkpoint :as checkpoint]
         '[rainbow.elaborate :as elaborate]
         '[rainbow.kernel :as kernel]
         '[rainbow.main :as main]
         '[rainbow.repl :as repl]
         '[rainbow.tactic :as tactic]
         '[rainbow.term :as term])

(def loaded (checkpoint/load-checkpoint main/default-checkpoint))
(def env (:environment loaded))
(println "base:" (:status loaded))
```

Loading the default checkpoint sends every declaration in it back through the
kernel, which takes a few seconds; `env` is the environment of checked declarations
your proofs build on. Expected: `base: :replayed`.

## 2. A statement

A statement is data: `[:forall [[name type] ...] body]`, `[:-> A B]` for an
implication or function type, `Prop` for the type of propositions, `[:const alias
levels]` for a declaration of the base, `[:app f x ...]` for an application and
`[:nat n]` for a natural number. `elaborate/core-expression` turns it into a kernel
term:

```clojure
(defn kernel-term [surface]
  (let [elaborated (elaborate/core-expression env surface)]
    (assert (= :elaborated (:status elaborated)) (pr-str elaborated))
    (:term elaborated)))

;; for all propositions A and B: from A, and from A -> B, conclude B
(def modus-ponens (kernel-term '[:forall [[A Prop] [B Prop]] [:-> A [:-> A B] B]]))
```

## 3. Let the search find the proof

`repl/goal` starts a proof of a statement, and `repl/search!` runs the proof search
on it within a budget (here at most 10 seconds):

```clojure
(def found (repl/search! (repl/proof-state (repl/goal env modus-ponens)) {:wall-ms 10000}))
(println "search:" (:status found) "kernel:" (get-in found [:kernel :status]))
(println "steps:" (mapv :event/tactic (get-in found [:proof :proof/history])))
```

Expected:

```
search: :proved kernel: :checked
steps: [:intro :intro :intro :intro :apply :exact]
```

The search tried tactics breadth-first until one sequence closed every goal, and the
kernel then checked the proof term those steps built. `(:proof found)` holds the term
and its type; `(:telemetry found)` counts the states and kernel checks it took. The
search's other options (lemma reuse, induction, rewriting) are listed in
`rainbow.search/default-budget`; all are off by default.

## 4. The same proof, one tactic at a time

A tactic is a function from a proof state to a result; `repl/try!` runs one. `intro`
moves the next hypothesis into the context under the name you give:

```clojure
(def s0 (repl/proof-state (repl/goal env modus-ponens)))
(def s1 (:state (repl/try! s0 (tactic/intro 'A))))
(def s2 (:state (repl/try! s1 (tactic/intro 'B))))
(def s3 (:state (repl/try! s2 (tactic/intro 'a))))
(def s4 (:state (repl/try! s3 (tactic/intro 'f))))
(println "context:" (mapv :goal/name (repl/context s4)))
```

Expected: `context: [f a B A]`. The goal is now `B`, with `a : A` and `f : A -> B`
in the context, the most recent first. A tactic that does not fit fails, leaves the
state as it was, and `repl/why` says why:

```clojure
(def wrong (repl/try! s4 (tactic/intro 'x)))
(println "intro on B:" (:status wrong) (:failure/category (repl/why wrong)))
```

Expected: `intro on B: :failure :tactic/target-not-pi` (`B` is not an implication, so
there is nothing to introduce). `(repl/why wrong)` is a map: the category, the tactic
and the goal it failed on.

Locals are numbered from the most recent, so `[:bound 0]` is `f` and `[:bound 1]` is
`a`. Applying `f` turns the goal `B` into `A`, and `assumption` closes `A` with `a`:

```clojure
(def s5 (:state (repl/try! s4 (tactic/apply [:bound 0]))))
(def by-hand (repl/try! s5 (tactic/assumption)))
(println "by hand:" (:status by-hand) "kernel:" (get-in by-hand [:kernel :status]))
```

Expected: `by hand: :proved kernel: :checked`. When the last goal closes, the kernel
checks the whole proof; until then each result is `:progress` with the open goals in
`(repl/goals (:state result))`. Other tactics in `rainbow.tactic` include `exact`,
`refine`, `rewrite`, `induction`, `reflexivity` and `calc`, and the combinators
`then`, `choice`, `repeat` and `focus`.

## 5. When the search does not find a proof

`A -> B` does not follow for arbitrary `A` and `B`, so the search runs out of steps:

```clojure
(def unprovable (kernel-term '[:forall [[A Prop] [B Prop]] [:-> A B]]))
(def blocked (repl/search! (repl/proof-state (repl/goal env unprovable)) {:wall-ms 10000}))
(println "search:" (:status blocked) (:reason blocked) "open goals:" (count (:remaining blocked)))
(println "failures:" (mapv :class (:dominant-failures blocked)))
```

Expected:

```
search: :blocked :frontier-exhausted open goals: 1
failures: [:tactic/conclusion-mismatch :tactic/no-matching-assumption]
```

A blocked search is not a failure message but a result to work from. `:reason` is
why it stopped (`:frontier-exhausted`: every branch was tried; `:wall-budget` or
`:state-budget`: the budget ran out first). `:remaining` lists the smallest goals it
could not close, each with its target and context, so you can start a new goal on
one of them, or give the search a lemma that closes it. `:dominant-failures` counts
why its steps failed. `repl/why` reads a single tactic's failure, so on a search
result it returns nil.

## 6. A statement about numbers

The base names its declarations by alias: `data/Nat` is the natural numbers,
`algebra/nat-add` is addition, `data/zero` is zero and `equality/Eq` is equality at
a universe level (the natural numbers live at level 1, `[:succ [:zero]]`). Small
helpers keep statements readable:

```clojure
(def nat '[:const data/Nat []])
(defn plus [a b] [:app '[:const algebra/nat-add []] a b])
(defn equal [a b] [:app '[:const equality/Eq [[:succ [:zero]]]] nat a b])
```

A worked instance, about specific numbers, holds by computation, so `reflexivity`
proves it:

```clojure
(def two-plus-three (kernel-term (equal (plus [:nat 2] [:nat 3]) [:nat 5])))
(def computed (repl/try! (repl/proof-state (repl/goal env two-plus-three)) (tactic/reflexivity)))
(println "2 + 3 = 5:" (:status computed) "kernel:" (get-in computed [:kernel :status]))
```

A statement for all `n` is proved here by introducing `n` and applying a lemma the
base already has, `algebra/nat-add-zero-right`; `apply` finds the lemma's argument by
matching its conclusion with the goal:

```clojure
(def add-zero (kernel-term [:forall [['n nat]] (equal (plus 'n '[:const data/zero []]) 'n)]))
(def n-introduced (:state (repl/try! (repl/proof-state (repl/goal env add-zero)) (tactic/intro 'n))))
(def by-lemma (repl/try! n-introduced (tactic/apply (kernel-term '[:const algebra/nat-add-zero-right []]))))
(println "n + 0 = n:" (:status by-lemma) "kernel:" (get-in by-lemma [:kernel :status]))
```

Expected:

```
2 + 3 = 5: :proved kernel: :checked
n + 0 = n: :proved kernel: :checked
```

To find lemmas and their aliases: [corpus.md](corpus.md) lists every proof module,
`lein show <alias> [module ...]` prints a statement, and `lein explore` draws a
module's theorems with their dependencies ([explore.md](explore.md)). A lemma that a
proof module adds, rather than the checkpoint, needs that module installed on the
base first (its `extend-environment`); a bundle then names the module in its
`:modules`, as [bundles.md](bundles.md) explains.

## 7. Keep the proofs and share them

A proof becomes a declaration of an environment through `kernel/add-declaration`,
which checks it again. `proof-bundle` then records every declaration that is in your
environment and not in the base ([bundles.md](bundles.md) explains each key):

```clojure
(defn theorem [alias result]
  (let [{proof-type :proof/type proof-term :proof/term} (:proof result)]
    {:rainbow/kind :theorem
     :rainbow/aliases #{alias}
     :rainbow/universes []
     :rainbow/type proof-type
     :rainbow/value proof-term
     :rainbow/transparency :opaque
     :rainbow/dependencies (into (term/constants proof-type) (term/constants proof-term))
     :rainbow/provenance {:origin :native :producer :repl}
     :rainbow/schema-version 1}))

(defn add-theorem [environment alias result]
  (let [added (kernel/add-declaration environment (theorem alias result))]
    (assert (= :accepted (:status added)) (pr-str (dissoc added :environment)))
    (:environment added)))

(def mine (-> env
              (add-theorem 'my/modus-ponens found)
              (add-theorem 'my/add-zero-right by-lemma)))

(def bundle (main/proof-bundle {:checkpoint main/default-checkpoint
                                :modules []
                                :base-env env
                                :env mine
                                :claims '[my/modus-ponens my/add-zero-right]
                                :meta {:made-by "doc/first-proof.md"}}))
(main/write-bundle! "my-first-proof.edn" bundle)
(println "wrote my-first-proof.edn:" (count (:declarations bundle)) "declarations," (count (:claims bundle)) "claims")
```

Expected: `wrote my-first-proof.edn: 2 declarations, 2 claims`. Leave the REPL and
check the bundle with the kernel alone, as anyone with this version of Rainbow can:

```sh
lein verify --bundle my-first-proof.edn
```

Expected (the time varies):

```
OK    my-first-proof.edn  (4.0 s)
       checked   my/add-zero-right  axiom-free
       checked   my/modus-ponens  axiom-free
```

`lein explore my-first-proof.edn` draws the two theorems and what they depend on.
For proofs you want to keep in the repository, write them as a proof module
([modules.md](modules.md)): a module lists its theorems as specs and installs them
through the kernel, and `lein verify <namespace>` re-checks it.

## The whole run

<!-- output of doc/examples/first-proof.clj -->
Expected output of `lein run -m clojure.main doc/examples/first-proof.clj`:

```
base: :replayed
search: :proved kernel: :checked
steps: [:intro :intro :intro :intro :apply :exact]
context: [f a B A]
intro on B: :failure :tactic/target-not-pi
by hand: :proved kernel: :checked
search: :blocked :frontier-exhausted open goals: 1
failures: [:tactic/conclusion-mismatch :tactic/no-matching-assumption]
2 + 3 = 5: :proved kernel: :checked
n + 0 = n: :proved kernel: :checked
wrote my-first-proof.edn: 2 declarations, 2 claims
```

The last step of the search's proof is `:exact` because `assumption` closes a goal
by giving `exact` the matching local.
