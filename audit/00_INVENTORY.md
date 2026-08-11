# Phase 0 — immutable formal inventory

## Snapshot boundary

- Audit root: `/Users/matthewwyatt/Documents/Codex/2026-07-12/can/formal/eep_rh`.
- Audit date: 2026-08-08 (America/Los_Angeles).
- This supplied tree is **not a Git checkout**: neither the audit root nor its supplied ancestors contains `.git`, so no repository revision or Git dirty-file list exists to report.  File paths, byte/line counts, SHA-256 hashes, and modification times in `FORMAL_FILE_LEDGER.tsv` are the reproducible snapshot identity.
- Lean toolchain: `leanprover/lean4:v4.33.0-rc1`; Mathlib manifest revision `5eec30bc56ed5a23be2e27c544a949ba0bceddeb`.
- Lake package has `autoImplicit := false` and `linter.unusedVariables := true`.
- Proof development files were not modified.  Writes are confined to the authorized `audit/00_*.md` through `audit/03_*.md`, `audit/FORMAL_FILE_LEDGER.tsv`, and `audit/FORMAL_*.tsv` artifacts.

## Measured scope

The `formal` assignment in `audit/MASTER_FILE_LEDGER.tsv` contains exactly 531 files:

| class | files | lines | inventory status |
|---|---:|---:|---|
| `EEPRH/AnalyticEEP/*.lean` | 365 | 117,170 | mechanically scanned; every row in formal ledger |
| `EEPRH/Tests/*.lean` | 166 | 4,135 | mechanically scanned; every row in formal ledger |
| total formal assignment | 531 | 121,305 | complete census |

The broader Lean tree contains 739 `EEPRH/**/*.lean` files and 196,880 lines.  The exact project-level RH bridge and two legacy analytic terminal routes outside `AnalyticEEP` are included separately below because terminal completeness requires them even though `MASTER_FILE_LEDGER.tsv` assigns the 531 analytic/test files to the formal reviewer.

Documentation inventory: `docs/` has 176 artifacts, of which 72 are Markdown.  Root documentation comprises four Markdown files.  Documentation is route/intent evidence only.

## Complete repository artifact inventory

`FORMAL_REPOSITORY_INVENTORY.tsv` records path, kind, bytes, lines, SHA-256, and UTC mtime for every supplied Lean module, documentation artifact, and build-identity file:

| kind | count |
|---|---:|
| Lean module (`EEPRH/**/*.lean`, `EEPRH.lean`, and the two root checks; `lakefile.lean` excluded) | 742 |
| documentation (`docs/**` plus four root Markdown files) | 180 |
| Lake/toolchain identity file | 3 |

Inside `docs/` there are 176 artifacts, 72 of them Markdown.  With the four root Markdown files the documentation census is 180 artifacts / 76 Markdown files.  The protocol's measured analytic scope is reproduced exactly: 365 files and 117,170 lines.

## Formal assignment ledger

`FORMAL_FILE_LEDGER.tsv` accounts for all and only the 531 rows whose reviewer column in `MASTER_FILE_LEDGER.tsv` contains `formal`.  Each row records the source hash/mtime, direct imports, RH/predicate/choice/unsafe-token counts, route family, and audit status.  Totals:

- 365 analytic modules + 166 focused tests = 531 files;
- 121,305 lines;
- 33 files contain 40 uncommented `RiemannHypothesis` tokens (some files contain multiple terminal theorems);
- 197 files contain 1,751 conservative predicate-family hits;
- four files contain four actual `Classical.choice`/`.some` selection sites under the conservative scanner; and
- zero files contain a local unsafe declaration.

The ledger deliberately calls a file `supporting_infrastructure_no_RH_target`, not "proved sound": semantic review belongs to the dependency and assumption ledgers.

## Import graph

`FORMAL_IMPORT_GRAPH.tsv` is the complete direct-import edge list for the supplied Lean tree.  It contains 2,239 edges: 2,021 project-to-project imports and 218 direct Mathlib/Core imports.  The graph is acyclic at the source-module level (Lean would reject an import cycle).  The terminal native reduction directly imports:

```text
NativeClassicalXiGlobalAgreement
NativeCriticalStripDependency
NativeXiMellinSelectionBoundary
NativeXiMellinReservoirBoundary
```

Only the first import is needed by the shortest `NativeXiCriticalLineLaw → RiemannHypothesis` body.  The other three supply alternate passivity/selection/reservoir aliases.

## Declaration inventory

`FORMAL_DECLARATION_LEDGER.tsv` is a comment-stripped, conservative superset of every declaration whose name or displayed header mentions RH, native Xi zeros/centeredness, admission, completion, closure, passivity, realization, selection, correlation/covariance, positive lifts/fibres/squares, graph or endpoint predicates, theta realization, energy/Green identity, determinant agreement, or weighted completion.  It has 920 declaration rows.  Overlapping family counts are:

| family | rows | family | rows |
|---|---:|---|---:|
| `RiemannHypothesis` | 48 | native/critical-line | 71 |
| Xi zero | 174 | admission/admissible | 95 |
| completion | 287 | closure/closed Euler | 158 |
| passivity | 18 | realization | 65 |
| selection | 99 | correlation/covariance | 27 |
| positive lift/fibre/square | 40 | graph | 17 |
| endpoint | 38 | theta realization | 4 |
| energy/Green identity | 55 | determinant/Xi/theta agreement | 3 |
| weighted completion | 8 | | |

This machine list intentionally over-includes benign analytic "completion" and "critical" declarations rather than risk omitting a premise alias.  Phase 3 supplies the semantic grouping.

## Terminal theorem and axiom census

The comment-stripped source scan finds 43 theorem declarations whose outer conclusion is exactly `RiemannHypothesis`, plus two RH equivalences, one RH-consuming realization constructor, and one `¬RH` obstruction.  `01_TERMINAL_THEOREMS.md` gives every name and exact binder list.  None is premise-free.

`FORMAL_TERMINAL_AXIOM_RESULTS.tsv` has 43 rows.  Direct cached compiler traces are present for 23 candidates; the remaining 20 are reconciled from their current source and `.ilean` dependency closure to the directly printed base terminals.  Every row yields:

```text
depends on axioms: [propext, Classical.choice, Quot.sound]
```

No candidate route reaches a project-specific axiom or `Lean.ofReduceBool`.  Explicit mathematical premises remain arguments and therefore do not appear in `#print axioms`.

The fresh replay driver `FORMAL_TERMINAL_AXIOM_CENSUS.lean` contains 43 explicit commands (SHA-256 `593bb8c920b972fa97859b7451bcd9233ed810549d5e3b47792b17181e791843`) and has eight deterministic partitions.  Aggregate and legacy-partition replays were attempted but stopped before declaration output because a stale Lean import job was already occupying the same dependency stack.  The driver and per-row partition map are persisted for later replay; this audit does not treat the stalled attempt as evidence.

## Unsafe declaration scan

A comment-stripped scan of all supplied Lean source found:

| construct | local declarations/usages |
|---|---:|
| `axiom` declaration | 0 |
| `opaque` declaration | 0 |
| `sorry` | 0 |
| `admit` | 0 |

There are 24 `native_decide` proof sites in Hat/CAP geometry modules outside the shortest RH dependency closure.  These inherit Lean's native evaluation trust boundary (`Lean.ofReduceBool`).  In particular, the stopped-first-passage carry/frontier branch is isolated by dedicated trust-audit files.  Per instruction, this audit did **not** replay or run the million-state/frontier computation.  No terminal RH candidate depends on that branch.

## Build-artifact status

Among the 531 formal-assigned sources, 488 have an `.olean` at least as new as source, nine focused-test `.olean`s are older than source, and 34 focused/audit `.olean`s are absent.  All analytic theorem modules used by the shortest dependency closure have current `.olean`/`.ilean` artifacts.  Missing/stale focused test artifacts are not silently counted as builds; their source is inventoried and their already-present traces are used only where the traced declaration and current theorem body agree.

## Reproduction commands

The audit used read-only source/artifact operations equivalent to:

```text
find EEPRH/AnalyticEEP -name '*.lean'
find EEPRH/Tests -name '*.lean'
rg -n --glob '*.lean' 'RiemannHypothesis' EEPRH
rg -n --glob '*.lean' '(axiom|opaque|sorry|admit)' EEPRH
rg -n --glob '*.lean' 'native_decide' EEPRH
```

Exact hashes, direct-import edges, declaration headers, and dependency edges are in the `FORMAL_*.tsv` artifacts, so no chat history is needed to reproduce the census.
