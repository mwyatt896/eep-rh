# Audit 48: Gate A9 endpoint-vanishing reduction

## Result

The exact A8 endpoint difference has been compared with the compiled K6.4
limits.  The comparison does **not** close the endpoint: it reduces endpoint
vanishing to one precise full-radius affine-source convergence theorem which
is absent from K6.4.

## Filter correction

Both the K6.4 strong-current limit and the A8 endpoint telescope are
sequences indexed by `ℕ` and use `Filter.atTop`.  No `ℕ -> ℝ` pullback or
change of filters is required.  The obstruction is not a filter-type
mismatch.

## Exact bundled normal form

For every terminal radius and collared depth, Lean proves in the fixed
positive occurrence Hilbert carrier

```text
A9 endpoint difference N
  = K6.4 recovered Duhamel current N
    - full-radius affine theta-source occurrence N
    - radius-zero affine defect.
```

The full multi-port vector remains bundled.  No inner product is expanded,
no phase component is separated, and no new metric is introduced.

## Necessary and sufficient source limit

At a native-Xi zero, K6.4 proves that the recovered Duhamel current tends to
its completed interior occurrence.  Combining that theorem with continuous
subtraction gives the compiled equivalence

```text
A9 endpoint difference N -> 0
  iff
full-radius affine theta-source occurrence N
  -> completed Duhamel interior - radius-zero affine defect.
```

The same equivalence is exported directly for the finite A8 cocycle sum.
This is an exact reduction, not a newly assumed certificate.

## Why endpoint-collar decay is insufficient

K6.4 separately proves that the exposed Duhamel endpoint collar tends to
zero.  That collar is only one component in the Duhamel completion.  It is
not the growing full-radius affine theta-source occurrence appearing in the
A8 endpoint difference.

K6.4 retains the theta source projectively on every fixed positive source
window; it does not prove convergence of the full-radius source sequence to
the required affine target.  Therefore the endpoint-collar theorem cannot
be rewritten into A9 endpoint vanishing.

## Remaining bridge

Even after a future proof of the displayed source limit, the vector-valued
A8 endpoint telescope must still be connected to the scalar oriented Stokes
residual used by `HasCanonicalXiZeroOrientedAsymptoticStokesClosure`.  No such
bridge is introduced here.

Gate A9 therefore stops with two explicit obligations:

1. prove the full-radius affine-source convergence identified by the A9
   equivalence; and
2. prove a same-current map from the resulting vector endpoint statement to
   the scalar oriented Stokes residual.

No asymptotic Stokes closure or RH theorem is asserted.

## Verification

- Focused production build: **4,165 jobs**, successful.
- Focused production-and-audit build: **4,166 jobs**, successful.
- Complete `EEPRH` umbrella build: **4,645 jobs**, successful.
- Every printed load-bearing declaration uses only `propext`,
  `Classical.choice`, and `Quot.sound`.
- No `sorry`, project admission, filter cast, custom inner product, or
  parameter-dependent normalization occurs in A9.

## Files

- `EEPRH/AnalyticEEP/NativeCanonicalEulerXiZeroEndpointVanishingAuditA9.lean`
- `EEPRH/Tests/NativeCanonicalEulerXiZeroEndpointVanishingAuditA9Audit.lean`
- `docs/EEP_AUGMENTED_AFFINE_EDGE_CARRIER_PLAN.md`
