# The Proof Explorer: `lein explore`

`lein explore` writes a static page about a set of proved declarations: their
statements, their dependency graph, their proof trees, the axioms each one rests on,
and example values the kernel computes. It reads a checkpoint or a proof bundle.

```sh
lein explore <checkpoint.edn.gz | bundle> [out-dir] [--roots a,b] [--modules ns,..]
             [--lean file] [--loop file] [--loop-report file] [--tree-cap n] [--offline]
```

Run it from the repository root: it reads `scripts/proof-explorer.html`, and
checkpoint paths such as `artifacts/...` are relative to the root. The page goes to
`out-dir` (default `explorer`) as `index.html`, with the data inline, and
`data.json`, the same data for other tools. Open `index.html` from disk; it needs no
server.

## Start here

Explore a few theorems of a proof module on the default checkpoint:

```sh
lein explore artifacts/ahof/d63-eligibility-traces/checkpoint.edn.gz explorer --roots nnrat/add-zero-right,nnrat/multiply-one-left --modules rainbow.math.rational.nnrat.identities
```

```
wrote explorer/index.html and data.json: 33 declarations, 2 roots, 6 with kernel-computed examples, 0 Lean badges, 0 loop badges
```

or a proof bundle, such as the `identities.edn` that [bundles.md](bundles.md) makes:

```sh
lein explore identities.edn
```

```
wrote explorer/index.html and data.json: 49 declarations, 8 roots, 18 with kernel-computed examples, 0 Lean badges, 0 loop badges
claim nnrat/add-zero-left checked
claim nnrat/add-zero-right checked
...
```

(Output from v1.5.3.)

## Which checkpoint

Start with `artifacts/ahof/d63-eligibility-traces/checkpoint.edn.gz`. It is the
default checkpoint of `lein verify`, `lein show` and `lein lp-view`, a late
checkpoint on which every proof module in the repository installs. The other
`checkpoint.edn.gz` files under `artifacts/` are the recorded outputs of the
milestones that built the corpus, each the corpus as it stood after that milestone;
explore one to see what that milestone had proved.

Exploring a checkpoint replays it first: every declaration in it goes back through
the kernel, as `lein verify` does, and a checkpoint that does not replay is refused.
A proof bundle is replayed as `lein verify --bundle` does: its base checkpoint and
modules, then each of its declarations, then each claim is compared with its record
(the `claim ... checked` lines). A checkpoint has no claims, so it prints only the
`wrote` line.

## What the summary line counts

- **roots**: the declarations the page is about, listed on the left. For a bundle
  they are its claims; with `--roots a,b` they are the declarations you name; for a
  checkpoint without `--roots` they are every theorem in it.
- **declarations**: the roots and everything they depend on, transitively: the
  lemmas, definitions, inductive types and axioms their statements and proofs use.
  That is why 8 claims need 49 declarations. The dependencies come from the base
  too, not only from the bundle.
- **with kernel-computed examples**: declarations for which the page shows example
  values, each computed by the kernel (equations over natural numbers and
  nonnegative rationals).
- **Lean badges**: declarations marked `Lean ✓` because a Lean cross-check you pass
  with `--lean` accepted them. Without `--lean` this is 0.
- **loop badges**: declarations marked `loop` because they are proofs from a
  proving-loop record you pass with `--loop`. Without `--loop` this is 0.

## Size

Name the roots. Without `--roots`, the default checkpoint gives a page of every one
of its 1,721 theorems: 2,155 declarations, and about 36 MB on disk (`index.html` and
`data.json` are 18 MB each), which is slow to open, especially on a phone. The
`identities.edn` page above is about 450 KB in all. `--tree-cap n` limits the
steps shown per proof tree (default 600).

## Options

| option | what it does |
|---|---|
| `--roots a,b` | the declarations to show, by alias, comma-separated, no spaces |
| `--modules ns,..` | proof modules to install on a checkpoint first, by namespace; a root that a module adds needs that module. A bundle installs the base modules it records instead |
| `--lean file` | a Lean cross-check (EDN rows `{:id :verdict :lean-axioms :rainbow-axioms ...}`, or a map with them under `:results`); each declaration Lean accepted gets a Lean badge, and the page is refused if Lean's and Rainbow's axioms for it differ |
| `--loop file` | a proving-loop record (EDN, `[{:alias :how :proved {:type :proof}} ...]`); the kernel adds each proof before anything is drawn, and each gets a loop badge saying how it was found |
| `--loop-report file` | the proving loop's search telemetry for those proofs, shown beside them |
| `--tree-cap n` | the most proof steps shown per proof tree; default 600 |
| `--offline` | inline the graph libraries from the vendored copies in `scripts/` and use system fonts, so the page loads nothing from the network |

Without `--offline` the page loads three pinned scripts (Cytoscape, dagre,
cytoscape-dagre) from cdnjs.cloudflare.com and cdn.jsdelivr.net, each checked by an
integrity hash. Opened without a network, such a page says the graph could not be
drawn and still lists the declarations and their details. The vendored copies are
MIT-licensed; see `scripts/view-vendor-LICENSES.txt`.

Exit codes: 0 when the page is written and every claim checks, 1 when a claim does
not match its record or an input is refused (one `FAIL explore <what> -- <why> --
<what to check>` line, and nothing is written), 2 on a usage error.

## Reading the page

Each declaration's statement is printed from the kernel term by the same renderer as
`lein show` (see [bundles.md](bundles.md#reading-a-statement)); the kernel term is
what is checked. The colours in the graph's legend say whether a declaration is
axiom-free, uses an axiom, or is an axiom, a definition, or part of an inductive
type. The Tour button steps through a few chosen declarations. Nothing on the page
is trusted: every declaration was added by the kernel, and every example value was
computed by it.
