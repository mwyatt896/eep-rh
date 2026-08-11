# Phase 2 — dependency closure

## Candidate boundary

There is no apparently premise-free project candidate to close.  The shortest native route discovered in source is:

```text
NativeXiCriticalLineLaw
  → eepXi_critical_of_nativeXiCriticalLine
  → EEPRH.Hat.riemannHypothesis_of_eepXi_critical
  → RiemannHypothesis
```

The first node is an explicit universally quantified Xi-zero centeredness premise.  The deep-read closure, classification, complete source/import graph, and cumulative later-constructor search are recorded below.

## Method and closure size

The candidate was expanded using the compiler-produced `.ilean` declaration-reference metadata, recursively following each referenced project declaration from the owner declaration.  The result was reconciled against the theorem bodies and direct imports.  Machine artifacts are:

- `FORMAL_DEPENDENCY_CLOSURE.tsv`: every project declaration in the closure, defining module/path/line, G/E/A/B/C/O/D class, and project/external reference counts;
- `FORMAL_DEPENDENCY_GRAPH.tsv`: every project-to-project declaration edge in that closure; and
- `FORMAL_IMPORT_GRAPH.tsv`: the full source-module import graph.

Exact closure totals:

| measure | count |
|---|---:|
| project declarations | 302 |
| project declaration edges | 1,323 |
| external Mathlib/Core declaration references | 1,704 |
| project modules containing a used declaration | 24 |
| unresolved/missing `.ilean` modules | 0 |

The 24 closure modules contain 12,838 source lines.  The declaration ledger points to the exact 302 used declarations; unused declarations in those modules are not silently counted as dependencies.

## Classification of every project declaration

| class | count | content in this closure |
|---|---:|---|
| **G** authenticated geometric/Hat/CAP | 0 | no Hat/CAP geometry is used by the shortest terminal reduction |
| **E** native EEP arithmetic | 74 | native phase/Euler values, theta reciprocity, completed `nativeXiEEP` |
| **A** standard analytic/number-theoretic | 184 | Gamma/Mellin integrals, continuation, holomorphy, analytic uniqueness infrastructure |
| **B** arithmetic–classical bridge | 40 | native-to-complex maps, Euler/Gamma/Xi comparison and global equality |
| **C** conditional consequence/equivalence | 4 | `NativeXiCriticalLineLaw`, its transfer to `eepXi`, and the two terminal implications |
| **O** obstruction/counterexample | 0 | no obstruction is used to prove the terminal implication |
| **D** diagnostic packaging | 0 | no focused-audit declaration is used in the proof term |

`FORMAL_DEPENDENCY_CLOSURE.tsv` provides the per-declaration classification; the counts above are not a module-level approximation.

### Module groups in the closure

**E — native arithmetic construction**

- `NativeSpectralEulerHalfPlane`;
- `NativePositiveRealEulerEEP`;
- `NativeArithmeticThetaReciprocity`;
- `NativeRenormalizedEulerThetaBridge`; and
- `NativeCompletedXiEEP`.

**A — analytic infrastructure**

- `NativeHeatSemigroup`, `NativeRealGammaEEP`, `NativeSpectralGammaEEP`;
- `NativeSpectralThetaMellinBridge`, `NativeNormalizedOuterMellinAgreement`;
- `NativeSplitMellinContinuation`, `NativeNeutralReservoirIntegral`, `NativeXiOuterAgreement`;
- `NativePhaseAnalyticity`, `NativePhaseHolomorphy`, `NativePhaseRCLike`, `NativePhaseRationalReservoir`;
- `NativeXiHolomorphy`; and
- the analytic declarations of `EEPRH.EEPXiCompletion`.

**B — conservative comparison**

- `ClassicalAnalyticLegalHierarchyState`;
- `NativeClassicalEulerAgreement`;
- `NativeClassicalXiAgreement`;
- `NativeClassicalXiGlobalAgreement`;
- `NativeRiemannReduction.complexToNativePhase_transportedNativeXi`; and
- `EEPXiCompletion.eepXi_eq_zero_of_nontrivial_riemannZeta_zero`.

**C — the exact conditional boundary**

1. `NativeRiemannReduction.NativeXiCriticalLineLaw`;
2. `NativeRiemannReduction.eepXi_critical_of_nativeXiCriticalLine`;
3. `EEPRH.Hat.riemannHypothesis_of_eepXi_critical`; and
4. `NativeRiemannReduction.riemannHypothesis_of_nativeXiCriticalLine`.

## Deep-read path

The unconditional construction in the closure proceeds as follows:

```text
native Euler/Dirichlet value on Re(s) > 1                         [E]
  → theta–Mellin/Gamma normalization and pole cancellation             [E/A]
  → everywhere-defined reflected nativeXiEEP                           [E]
  → Euclidean native-field holomorphy                                  [A]
  → exact Euler-half-plane agreement with the classical eepXi          [B]
  → transport to built-in ℂ and analytic uniqueness on the plane       [A/B]
  → transportedNativeXi = EEPRH.Hat.eepXi globally                    [B]
```

The last unconditional project theorem used by the terminal route is the pointwise global comparison

```lean
theorem transportedNativeXi_eq_eepXi_apply (z : ℂ) :
  transportedNativeXi z = EEPRH.Hat.eepXi z
```

together with the coordinate identity

```lean
theorem complexToNativePhase_transportedNativeXi (z : ℂ) :
  complexToNativePhase (transportedNativeXi z) =
    nativeXiEEP z.re z.im
```

Neither theorem states or assumes a zero-location result.  They make the next premise mathematically transparent: `NativeXiCriticalLineLaw` is the critical-line law for a function globally identified with the completed classical Xi used by the terminal bridge.

The conditional suffix is only:

```text
hcritical : ∀ σ τ, nativeXiEEP σ τ = 0 → σ = 1/2            [C]
  → ∀ z, EEPRH.Hat.eepXi z = 0 → z.re = 1/2                 [C]
  → every nontrivial Mathlib riemannZeta zero has real part 1/2    [A/C]
  → RiemannHypothesis                                               [C]
```

## Circularity check

- None of the 298 G/E/A/B declarations in the candidate closure mentions `RiemannHypothesis` or `NativeXiCriticalLineLaw` in its type or proof body.
- The first occurrence of centeredness is the explicit input `hcritical`.
- `transportedNativeXi_eq_eepXi` is obtained by same-field analytic uniqueness from equality on `Re(s) > 1`; it does not use an equality of zero sets or RH.
- `eepXi_eq_zero_of_nontrivial_riemannZeta_zero` uses Gamma nonvanishing and the completed-zeta formula, not RH.
- There is no project axiom, `sorry`, `admit`, opaque theorem, native-decision certificate, hidden instance, or `Classical.choice` construction of `hcritical` in the closure.

Thus the chain is a valid **conditional reduction**, not an invalid formal implication and not an unconditional proof.

## Alternate terminal routes

All other 42 terminal theorems enter the same conditional suffix at one of three points:

1. directly construct/assume `NativeXiCriticalLineLaw`;
2. assume a predicate proved equivalent to it (passivity, selection, admission, weighted completion, positive fibre/square, role-scale/endpoint closure); or
3. assume a stronger realization/graph/operator structure that maps to such a predicate.

Importing a later route-summary module does not bypass the four C nodes above.  The premise name changes; the native Xi-zero centeredness obligation does not.

## Repository-wide cumulative constructor closure

The dependency audit was not limited to the import closure of the shortest route.  After computing that closure, every one of the 531 formal-assigned modules was searched in source order for a later declaration that could discharge an earlier premise.  The search covered:

- the exact immediate premise and every structure field of all 43 terminal RH theorems;
- every positive theorem conclusion for those names;
- all aliases and equivalences leading to `NativeXiCriticalLineLaw` or a written-out native/eepXi zero-location formula;
- every proposition family involving admission, weighted completion, passivity, selection, positive Green/energy, correlation, graph/endpoint closure, theta realization, and determinant/Xi agreement;
- all `Nonempty` producers upstream of `Classical.choice`; and
- every declaration and `example` in the 166 focused tests.

The two machine closures make the negative result independently checkable:

- `FORMAL_TERMINAL_PREMISE_CLOSURE.tsv` has one row for each of the 43 terminals, including its exact premise/fields, all located constructors and aliases, cross-run evidence, and verdict.  All 43 rows report no closed constructor.
- `FORMAL_CRITICAL_EQUIVALENCE_CLOSURE.tsv` follows 55 named predicates, structures, or quantified expressions through their exact occurrence sets and constructor inputs.  Four rows have closed constructors: three mechanics-only structures and `NativeXiMarkedCompressedForwardSelection`.  The latter is proved equivalent to `True` because compression discards the boundary channel; it is not the full selection required by any terminal.  The remaining 51 rows, including every load-bearing old gate, have no closed constructor.

This search includes all 117 files dated August 7–8 UTC in the file ledger (67 analytic sources and 50 tests).  No formal source is newer than the ledger.  The six late sources that mention RH contain only the already-censused conditional terminals for polarized closure/factorization, role-scale closure, endpoint observability, theta-weighted endpoint admission, and fixed-source theta realization.

### Later closed constructors and why they do not compose to RH

| closed declaration/result | what it establishes | missing edge to the terminal component |
|---|---|---|
| `nativeConditionalFoldCompletionBoundary` | finite conditional-Fold flatness plus the unrestricted probability-`L²` self-Fold obstruction | no weighted Euler–Mellin identification or passivity |
| `nativeFiniteConditionalGreenEulerMellinBridge cutoff point` | normalization, Green nonnegativity, and source-hierarchy coherence | all Green-ledger/passivity theorems still take `HasFiniteConditionalGreenEulerMellinIdentification` |
| `foldCAPHermitianFredholmRealization` | Hermitian finite prime-log generators, finite Fold determinant equality, heat trace/zeta, completed response/Xi and convergence on `Re(s) > 1` | no centered entire determinant family or locally uniform whole-plane convergence |
| `uncenteredNativeThetaReadout_eq_eepXi` | global normalized theta Mellin readout equals `eepXi` | function agreement does not locate zeros |
| `nativeThetaCAPRelativeResponse_eq_eepXi` | scalar relative response equals `eepXi` on `Re(s) > 1/2` | response uses a defined theta counterterm; it is not the Weyl response of a fixed independent self-adjoint source |
| fixed prime-log source colligation and Weyl/Herglotz calculus | one fixed positive self-adjoint operator and nonreal zero-freeness of its Weyl denominator | no constructor of `FixedSourceThetaCountertermRealization` identifying that denominator with the theta counterterm |
| canonical theta carriers, role-labelled transports, and positive reservoirs | closed carriers, nonzero states, exact Pythagorean identities | graph membership, endpoint limit, signed correlation, or weighted energy equality remains explicit |

The strongest tempting determinant composition is also blocked internally.  `NativeFoldCAPCenteredDeterminantBoundary.not_nonempty_directFoldCAPCenteredSpectralApproximation` proves that a multiplicatively normalized raw finite Fold response cannot converge to `eepXi` on the whole plane: every finite response vanishes at zero while `eepXi 0 = 1/2`.

### Waves 73–80 dependency reconciliation

The later route sequence successively changes the form of the missing edge but never supplies it:

```text
Wave 73 closed conditional-Fold/positive-Green carrier
  → Wave 74 explicit finite Green/Euler–Mellin identification
  ↔ earlier role-separated source/occurrence energy match
  → Wave 75 residual-zero formulation
  → Wave 76 proposed coarsened theta/Mellin intertwining
       (iff centered on a nonzero parent; refuted off center)
  → Wave 77 translation covariance
       (defect lies in visible range; proposed detail is zero)
  → Wave 78 canonical correlation identification / polarized boundary zero
       (not constructed)

Wave 79 global scalar theta/Mellin = eepXi
  + Wave 80 fixed self-adjoint source/Weyl calculus
  - missing fixed-source theta-counterterm realization identity
  → only a conditional RH terminal
```

In particular, the Wave-79 centered theta/Mellin=`eepXi` theorem is counted as closed and is not treated according to an older stale status.  Its presence strengthens the analytic comparison portion of the graph, but there is still no edge from function equality to critical-line zero location.

### Exact shortest undischarged node

No cumulative route produces a shorter independent premise than `NativeXiCriticalLineLaw`.  Every alternate route either reaches that node through a proved equivalence or requires a stronger realization whose fields imply it.  Therefore the globally shortest conditional suffix remains:

```text
NativeXiCriticalLineLaw
  → eepXi_critical_of_nativeXiCriticalLine
  → EEPRH.Hat.riemannHypothesis_of_eepXi_critical
  → RiemannHypothesis.
```

## Strongest boundary established by phases 0–3

- Strongest relevant unconditional result in this closure: the global pointwise identification of the constructed entire native completed function with `EEPRH.Hat.eepXi`, plus the exact injection of its coordinates.
- Strongest RH result: `riemannHypothesis_of_nativeXiCriticalLine`, conditional on the explicit universal native Xi-zero centeredness law.
- Shortest unresolved premise: `NativeXiCriticalLineLaw` itself.
