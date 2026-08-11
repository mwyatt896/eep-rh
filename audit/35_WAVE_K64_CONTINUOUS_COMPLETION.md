# Wave K6.4 continuous-completion audit

Date: 2026-08-11

## Verdict

Wave K6.4 is compiled on the corrected fused carrier.

The implementation does not equate the parameter-independent affine theta
source with the parameter-dependent Duhamel defect.  It first compiles the
honest positive chiral CAP incidence law

```text
source-aware mixed energy
  = K6.3 Duhamel port energy
    + 2 * ||affine source occurrence||^2
    - authenticated source/normal Green correlation.
```

The retained correlation is then identified exactly with the already
constructed finite cross-role CAP Green integral.  Thus the source, scale,
and return ports interact through a fixed physical metric without a
parameter-dependent normalization or a source=defect shortcut.

## Continuous completion

The diagonal sequence uses analytic cutoff `n` and collared depth `n`:

```text
collaredOrbitPositiveDuhamelAnalysis n
  (canonicalK63CollaredDefect sigma tau n n).
```

Lean proves that this is exactly the canonical finite positive Duhamel scale
defect.  At a native-Xi zero it converges strongly in the existing positive
`L2/PiLp` occurrence carrier to
`canonicalFusedThetaDuhamelPositiveCompletedInteriorOccurrence hzero`.
No second completion type is introduced.

Consequently the recovered two-ended energies converge exactly to

```text
2 * ||canonicalFusedThetaDuhamelPositiveCompletedInteriorOccurrence hzero||^2,
```

which is nonnegative.  The endpoint collar alone converges to zero by the
previously proved theta-Duhamel endpoint theorem.

## Source persistence and the two clocks

The source cutoff and the Duhamel completion are distinct clocks.  A
nonconstant logarithmically translated source is not claimed to converge
strongly.  Instead, K6.4 proves projective persistence on every fixed
positive source window: the completed windowed current is the product of
the completed Duhamel state with the constant cutoff source profile, the
product sequence converges strongly, and the source coordinate is proved
nonzero.

This is stronger than merely retaining a field name: every finite source
window survives as an actual nonzero Hilbert vector at the limit.  It also
avoids the false claim that the affine source is the disappearing endpoint
collar.

## Load-bearing declarations

- `canonicalK64MixedMetricPhysicalEnergy_expansion`
- `canonicalK64MixedMetricCorrelation_eq_greenIntegral`
- `canonicalK64PositiveThetaSourceOccurrence_parameter_independent`
- `canonicalK64MixedMetricPhysicalEnergy_nonnegative`
- `canonicalK64RecoveredPhysicalCurrent_eq_finite`
- `canonicalK64RecoveredPhysicalCurrent_tendsto`
- `canonicalK64RecoveredPhysicalEnergy_tendsto`
- `canonicalK64EndpointCollar_tendsto_zero`
- `canonicalK64WindowedPhysicalCurrent_tendsto`
- `canonicalK64WindowedLimit_sourcePort_ne_zero`
- `k64ContinuousCompletionCertificate`

## Files

- `EEPRH/AnalyticEEP/NativeCanonicalEulerCollaredAPDuhamelContinuousCompletionK64.lean`
- `EEPRH/Tests/NativeCanonicalEulerCollaredAPDuhamelContinuousCompletionK64Audit.lean`

## Verification

- production target: 4,149 jobs;
- focused audit target: 4,150 jobs;
- complete `EEPRH` umbrella: 4,619 jobs;
- all thirteen printed load-bearing declarations use exactly
  `propext`, `Classical.choice`, and `Quot.sound`;
- no `sorry`, `admit`, project axiom, or `native_decide` occurs in the new
  sources;
- a native-Xi-zero witness occurs only in the completion and endpoint-decay
  theorems, never in the finite mixed-metric incidence law.

Wave K6.5 remains unopened.  In particular, K6.4 does not claim that the
scalar Fold/return boundary already equals the completed mixed-metric bulk;
that final comparison must be derived, not inferred from convergence alone.
