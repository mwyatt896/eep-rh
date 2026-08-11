# Phase 7 — adversarial reconstruction

## Scope and method

This review attempts to reconstruct the claimed Riemann-hypothesis argument
using only independently established geometric (`G`), EEP-arithmetic (`E`),
standard analytic (`A`), and genuinely proved arithmetic–geometry bridge
(`B`) declarations.  Conditional route summaries are treated as conclusions,
not as sources of their own premises.

The reconstruction is deliberately hostile to aliases.  Renaming an
admission, passivity, weighted-completion, positive-fibre, endpoint-closure,
or graph-admission predicate does not count as proving it.  A bridge is
accepted only when the project constructs an inhabitant from strictly weaker
facts.

This report is read-only with respect to the Lean source.  It records results
already machine-checked by the project and independent dependency checks made
during this audit.

## 1. Shortest reconstructed chain

The unconditional part of the shortest chain reaches the following objects.

1. The native completed function `nativeXiEEP` is constructed.
2. Its reflection law and its global comparison with the project's classical
   completed function `EEPRH.Hat.eepXi` are proved.
3. The comparison transports a **native critical-line theorem** to Mathlib's
   `RiemannHypothesis`.

The terminal step is:

```lean
theorem riemannHypothesis_of_nativeXiCriticalLine
    (hcritical : NativeXiCriticalLineLaw) :
    RiemannHypothesis
```

in `NativeRiemannReduction.lean`.  Its premise expands to

```lean
∀ σ τ : ℝ, nativeXiEEP σ τ = 0 → σ = 1 / 2.
```

The project does not construct this premise unconditionally.  Instead it
proves that the advertised geometric reformulations have exactly the same
logical strength:

- `NativeXiZeroModePassivity ↔ NativeXiCriticalLineLaw`;
- `NativeXiMellinModeSelection ↔ NativeXiCriticalLineLaw`;
- `EEPForwardAdmission ↔ NativeXiCriticalLineLaw`;
- `EveryClosedEulerInCompleteEEP ↔ NativeXiCriticalLineLaw`;
- the scalar-reservoir, paired-positive-fibre, endpoint-admission, graph-
  admission, and related closing predicates catalogued in the phase-3 ledger.

Thus the shortest reconstructed proof stops at the bridge

```text
authenticated Hat/CAP + native Euler/Xi construction
    ⇏ EEPForwardAdmission
    ↔ NativeXiCriticalLineLaw
    ⇒ RiemannHypothesis.
```

The middle implication is not presently derived.

## 2. Red-team test A — explicit off-critical primitive state

The project itself contains a symbolic countermodel to the claim that the
currently authenticated primitive CAP rules force positive weighted
admission.

### Construction

`NativeDirectedEulerCAPCells.lean` proves that the five arithmetic roles are
routed independently by the authenticated twenty-two-occurrence table.  For
an arbitrary source

```lean
EulerCAPCellKind → Fin 2 → PhaseScalar
```

it constructs `arbitraryFiveCellCurrent` and proves exact occurrence
coherence.  The special source `geometryOnlyClosedSource` places reciprocal
coordinates `(0, 1)` in the prime role and zero in the other four roles.  Its
completed current `geometryOnlyClosedCurrent` satisfies:

```lean
decodedFiveCellRoot geometryOnlyClosedCurrent 0 = 0
decodedFiveCellRoot geometryOnlyClosedCurrent 1 = 1.
```

Hence it has a closed outer coordinate and a nonzero Mellin mode.  The chosen
spectral point is

```lean
strictRightTestPoint = (1, 0),
```

so its real parameter is strictly greater than `1 / 2`.

### Machine-checked obstruction

The theorem

```lean
no_positiveRouting_for_geometryOnlyClosedCurrent
```

proves that no isometric injection followed by a contractive projection can
realize the required forward weighted transport of this state.  The stronger
theorem

```lean
no_finiteWindow_positiveGreenTelescoping
```

proves that no finite hierarchy window and no family of nonnegative detail
energies repairs the lossless identity.  The normalized Mellin mode remains
exactly the same nonzero test mode at every depth while the outer reciprocal
coordinate remains zero.

### Consequence

This countermodel does **not** exhibit an off-critical zero of the classical
zeta function.  It establishes the logically relevant negative result:

> authenticated CAP incidence, closedness, occurrence refinement, and legal
> Hat hierarchy coherence alone do not imply the RH-strength weighted
> admission law.

Any successful theorem restricted to the canonical Euler current must use an
additional arithmetic-specific fact that excludes this primitive freedom.
The current source tree names many equivalent forms of that fact but does not
derive one from the authenticated incidence rules.

## 3. Red-team test B — alias removal

The following substitutions leave the missing obligation unchanged.

| Removed name | Definitionally/equivalently surviving name | Result |
|---|---|---|
| `EEPForwardAdmission` | `CurrentDerivedMellinSelection` | Same predicate by `rfl` |
| `CurrentDerivedMellinSelection` | `NativeXiMellinModeSelection` | Same source-level selection predicate |
| Mellin selection | `NativeXiZeroModePassivity` | Proved equivalent |
| Zero-mode passivity | `NativeXiCriticalLineLaw` | Proved equivalent |
| Scalar detail ledger | Mellin selection | Proved equivalent; no independent detail channel |
| `EveryClosedEulerInCompleteEEP` | `NativeXiCriticalLineLaw` | Proved equivalent |
| Weighted-completion wrapper | forward admission | Proved equivalent |
| Paired positive fibre | critical-line law | Proved equivalent |

The apparently stronger `CompleteEEPAnalyticState` subtype contains
`weightedCompletion` as a field.  The zero program inhabits it
unconditionally, and an intrinsic Euler state is constructed when
`sigma ≤ 1 / 2`.  At an intrinsic Euler zero, nonemptiness of the subtype is
proved equivalent to `sigma ≤ 1 / 2`; universal intrinsic-Euler inhabitance
is then proved equivalent to the full native critical-line law.  Therefore
placing weighted completion in the type does not independently prove that
the Euler current inhabits the type at all zeros.

Removing any one bridge theorem therefore does not reveal a second
unconditional route.  The route reappears under a definitionally equal or
proved-equivalent alias, and still lacks a closed constructor.

## 4. Attempted reconstruction without conditional summaries

Using the primitive geometry and analytic construction directly yields:

- authenticated CAP occurrence refinement and cellular/signed conservation;
- coherent Hat hierarchy states at every scalar phase value;
- native Euler, theta, Gamma, pole, and completed-Xi constructions;
- native/classical completed-function agreement and reflection;
- several self-adjoint or unitary scale/operator carriers;
- finite and infinite Weyl/Herglotz responses for fixed-source models; and
- explicit obstruction theorems for primitive universal positive routing.

It does **not** yield any of the following without an additional premise:

- every native Xi zero has forward weighted admission;
- every native Xi zero has the required positive fibre or graph lift;
- the fixed source/Weyl response realizes the theta counterterm;
- the completed conditional Green energy equals the Euler–Mellin weighted
  defect; or
- a canonical endpoint residual closes in all phase-sensitive channels.

Each attempted endpoint above is either catalogued as an uninhabited
predicate, proved equivalent to the native critical-line law, or accompanied
by a counterexample showing why the weaker geometric rules do not imply it.

## 5. Adversarial conclusion

The adversarial reconstruction does not recover an unconditional proof of
RH.  It recovers a substantial unconditional native analytic construction,
an exact comparison/reduction to the classical completed function, and a
large family of logically equivalent conditional RH theorems.  The explicit
strict-right primitive current proves that the currently authenticated
Hat/CAP rules do not, by themselves, provide the missing positive
arithmetic–scale selection law.

This phase's result is therefore consistent with final-verdict category 2
(conditional reduction), subject to reconciliation with the independent
formal, geometry, and analytic audits.

## 6. Cumulative reconstruction from the later solved components

Because the completion ledger contains stale historical statuses, the audit
also reconstructed the strongest plausible composite proof from the *current*
source rather than from the wave summaries.

The following chain is genuinely unconditional:

```text
native Euler/theta/Gamma/pole arithmetic
  -> global centered-theta Mellin transform
  -> centered theta = centered Xi
  -> native Xi = project/classical completed Xi globally

source-addressed ten-slot Hat/CAP fibre
  -> conditional Fold + covariance memory
  -> Hermitian positive Green identity
  -> exact PF/conditional normalization

continuous multichannel CAP carrier
  -> dense core + closed maximal operator
  -> unconditional self-adjointness
  -> unitary Cayley transform
```

The stale Wave-45 comparison is therefore not a valid blocker:
`centeredThetaXiCAPComparison_proved` now supplies it.

The attempted composition then reaches two terms on the same advertised
parameter but with different theorem types:

```text
20 * sourceConditionalGreenEnergy + conditionalPFNormalizationSeam

sourceFacingDetailRadicand cutoff point pairedMellinHatMode
```

The equality between them is exactly
`HasFiniteConditionalGreenEulerMellinIdentification`.  The only global
source occurrences of that proposition are its definition, consequences
taking it as an argument, and equivalences/residual classifications.  No
later declaration constructs it for the canonical mode.  In particular,

```text
finiteResidual_eq_zero_iff_identification
```

does not prove that the residual is zero, and

```text
finiteIdentification_iff_roleSeparatedEnergyMatch
```

does not construct either side.

The independent operator reconstruction stops at the same boundary in a
different category: the canonical Xi-zero theta state is constructed and the
CAP operator is self-adjoint, but no theorem places that state in the fixed
operator graph.  The fixed-source Weyl reconstruction likewise constructs a
valid Herglotz response but does not construct a source whose response is the
theta counterterm.

## 7. Does source-addressed covariance change the earlier operator obstruction?

It changes the project materially but does not remove the terminal premise.
It supplies the previously absent shared arithmetic fibre, conditional
covariance, two-level coherence, positive Green energy, and exact
normalization.  Those are real repairs.  The later full-profile audit then
proves that authenticated refinement/coarsening preserves the parent
profile, whereas the desired nontrivial Mellin multiplier changes it.
Consequently the source-addressed branch cannot be substituted definitionally
for the fixed spectral generator.  The exact source proves this as
`canonicalThetaCoarsenedMellinIntertwining_iff_centered`, while the Cayley
branch separately proves a source-separated/existing-generator mismatch.

Thus the covariance branch closes earlier finite plumbing gaps but does not
derive canonical graph admission or the finite Euler--Mellin energy match.

## 8. Reconciled adversarial conclusion

The three independent reviews agree after accounting for later discharge of
stale ledger entries.  The strongest composite chain is valid up to one
explicit arithmetic--geometry identification/admission interface.  No closed
constructor of that interface exists in the 531-module audited source set.
This is a conditional reduction rather than an invalid implication: the
conditional Green, operator, and terminal theorems are formally sound when
their displayed premises are supplied.
