# Checking an LP certificate: `lein lp-view`

`lein lp-view` takes a linear program and a claimed optimal solution with its dual
prices, has the kernel check that the solution is optimal, and writes the LP
Certificate Viewer: a static page that shows the program, the verdict and every
comparison the check is made of.

```sh
lein lp-view <instance.edn> <certificate.edn> [out-dir] [--checkpoint path] [--offline]
```

Run it from the repository root: it reads `scripts/lp-view.html`, and the default
checkpoint path is relative to the root.

## Try it on the sample

The repository ships a sample instance and two certificates for it, one right and
one wrong:

```sh
lein lp-view doc/examples/lp-instance.edn doc/examples/lp-certificate.edn
```

```
wrote lp-view/index.html and lp-view.json; certify: certified 6
```

`certified 6` means the kernel accepted the certificate, and 6 is the objective
value of the plan. Open `lp-view/index.html` in a browser; it needs no server.

The wrong certificate has a dual price that is too small, so the prices no longer
prove the plan optimal:

```sh
lein lp-view doc/examples/lp-instance.edn doc/examples/lp-certificate-wrong.edn lp-view-wrong
```

```
wrote lp-view-wrong/index.html and lp-view.json; certify: rejected -- first failing step: x1, column price 1 >= margin 2 -- kernel category :kernel/type-mismatch (Term does not inhabit expected type)
```

It exits with code 1. The line names the first comparison that failed: the prices
value a unit of x1 at 1, less than its margin 2, so they do not prove that no plan
earns more. The page shows every comparison, this one marked failed. The kernel's
category and reason come last. (The test suite runs both commands and checks these
lines.)

## The instance file

The instance is a linear program in this form:

> maximize `margins · x` subject to `matrix · x ≤ capacities` and `x ≥ 0`

with m rows (constraints) and n columns (variables). This is
`doc/examples/lp-instance.edn`:

```clojure
{:title "Two products on one line"
 :story "Products A and B share a line with 4 hours a day; at most 3 units of A sell. A earns 2 a unit and B loses 1."
 :source "The sample instance shipped with Rainbow (doc/examples/lp-instance.edn); the numbers are made up."
 :objective-label "margin"
 :variables [{:name "x1" :label "units of product A"} {:name "x2" :label "units of product B"}]
 :constraints ["line hours: x1 + x2 <= 4" "demand for A: x1 <= 3"]
 :matrix [[1 1] [1 0]]
 :capacities [4 3]
 :margins [2 -1]}
```

| key | what it is |
|---|---|
| `:matrix` | m rows, each a vector of n coefficients |
| `:capacities` | m right-hand sides, one per row |
| `:margins` | n objective coefficients, one per column |
| `:sense` | optional: `:maximize` (the default) or `:minimize`; with `:minimize`, `:margins` are costs |
| `:equalities` | optional: rows that must hold with equality, each `{:row [n coefficients] :value v}` |

Every number is an exact rational: an integer such as `3` or `-1`, or a ratio such as
`3/2`. A decimal such as `1.5` is refused, because the check is exact. Rows are always
`≤`; write a `≥` row `a · x ≥ v` as `(-a) · x ≤ -v`.

The other keys are text for the page, shown as given and never checked: `:title`,
`:story`, `:source`, `:objective-label`, `:variables` (one `{:name :label}` per
column, in order) and `:constraints` (one string per row). Without them the page
calls the variables `x1, x2, ...` and the rows `Row 1, Row 2, ...`. `lp-view` reads
no other key, so check the spelling.

## The certificate file

This is `doc/examples/lp-certificate.edn`:

```clojure
{:plan [3 0] :prices [0 2]}
```

| key | what it is |
|---|---|
| `:plan` | the claimed optimal solution: n values, one per column |
| `:prices` | the dual prices: m values, one per row |
| `:equality-prices` | with `:equalities` only: one price per equality row, of either sign |

Here the plan makes 3 units of A and none of B, and the prices say the demand row is
worth 2 a unit while line hours are not binding. The check is the duality argument:
the plan is feasible, the prices are nonnegative and cover every margin, and the
plan's objective (2·3 − 1·0 = 6) equals the prices' bound (4·0 + 3·2 = 6), so no
feasible plan can do better. A plan or price vector of the wrong length, or a number
that is not exact, is refused before anything is checked.

## Minimizing, and equality rows

A cost problem: minimize `2x1 + 3x2` subject to `x1 + x2 ≥ 4`, written as the `≤` row
`-x1 - x2 ≤ -4`. The first map is the instance, the second the certificate:

```clojure
{:sense :minimize :matrix [[-1 -1]] :capacities [-4] :margins [2 3]}
{:plan [4 0] :prices [2]}
```

An equality row, here `x1 + x2 = 10` next to the row `x1 ≤ 6`; its price is free, so
it may be negative:

```clojure
{:sense :minimize :matrix [[1 0]] :capacities [6] :equalities [{:row [1 1] :value 10}] :margins [2 5]}
{:plan [6 4] :prices [3] :equality-prices [-5]}
```

Saved as two files each, these certify with objective 8 and 32 (nightly end-to-end
run, v1.5.3).

## What `certified` means

The verdict is that of `rainbow.or.lp-certificate/certify`: the kernel checks one
instance, for exactly these numbers, of the theorem
`optimization/signed-lp-optimality-certificate-on` (`lein show
optimization/signed-lp-optimality-certificate-on
rainbow.math.rational.signed.lp-duality-on` prints it). The theorem is proved once
for every matrix and vector; per instance only the arithmetic is checked. In the
terms of [maturity-levels.md](maturity-levels.md) this is Level 4: the kernel checks
one output against a proved statement. It says the plan is optimal for these
numbers, and nothing about the solver or the model that produced them.

`lp-view` itself is not trusted. Beside the verdict, the page shows every comparison
the proof is built from (each row's activity against its capacity, each column's
price against its margin, the two objectives), each confirmed by its own kernel
check, so a refused certificate names the comparison that failed. It also runs
negative controls, the same checks with a number off by one, which must be refused,
or nothing is written.

## Options and output

| | |
|---|---|
| `out-dir` | where the page goes; default `lp-view`. It holds `index.html`, with the data inline, and `lp-view.json`, the same data |
| `--checkpoint path` | the checkpoint the check runs on; default `artifacts/ahof/d63-eligibility-traces/checkpoint.edn.gz`, the one `lein verify` uses |
| `--offline` | leave out the web fonts and use system fonts, so the page loads nothing from the network (without it, only the fonts come from Google Fonts) |

Exit codes: 0 when the certificate is certified, 1 when it is rejected or an input is
refused (a `FAIL lp-view ...` line says what to check, and nothing is written), 2 on
a usage error.

Every number in the files is checked, and nothing else in them: a title or a label
can say anything. To check a solution from your own solver, write its instance and
its primal and dual solution in these two files.
