# Audit 46: Gate A7 finite metric and contraction stop condition

## Result

Gate A7 has a compiled finite incidence energy and a definitive strict-
contraction no-go theorem.  The A5 bound `||M_aff|| <= 1` is valid but cannot
produce decay of the genuine horizontal radius cocycle.

## Compiled finite energy

The energy is pulled through the existing maps into the certified occurrence
`PiLp 2` Hilbert norm:

```text
E_A7(phase, state)
  = 2 * ||M_aff(partial2_aug(state))||^2
  = 2 * ||state.source||^2
  >= 0.
```

This construction uses no custom metric, new inner-product instance,
coordinatewise summation, or parameter-dependent normalization.  The
promotion's established uniform estimate is re-exported as
`a7Promotion_uniform_norm_le_one`.

## Radius 0 -> 1 feasibility test

The actual horizontal affine radius cocycle is measured in the same
occurrence Hilbert space.  The compiled two-clock law makes it exactly
independent of vertical collared depth.  The earlier cross-clock
non-membership theorem also implies that the first cocycle is nonzero, so its
energy is strictly positive.

Lean therefore proves both:

```text
E_radius(sigma, tau, 0, depth + 1)
  = E_radius(sigma, tau, 0, depth)
```

and

```text
not exists q, 0 <= q and q < 1 and
  forall depth, E_radius(depth + 1) <= q * E_radius(depth).
```

The exact vertical factor is one.  This is mandatory stop condition 5 in the
augmented-carrier plan.

## Consequence

Gate A7 is not closed by contraction.  A valid continuation requires an
exact oriented-coboundary telescope, or a separately defined quotient or
residual with independently proved decay.  The nonexpansive A5 operator norm
and Cauchy--Schwarz alone do not supply either statement.

No asymptotic Stokes closure, source-aware boundary completion, or RH theorem
is asserted.

## Verification

- Focused production-and-audit build: **4,164 jobs**, successful.
- Complete `EEPRH` umbrella build: **4,641 jobs**, successful.
- Every printed load-bearing theorem uses only `propext`,
  `Classical.choice`, and `Quot.sound`.
- No `sorry`, project admission, native-evaluator certificate, custom metric,
  or radius-dependent contraction constant occurs in the A7 module.

## Files

- `EEPRH/AnalyticEEP/NativeCanonicalEulerXiZeroAllDepthContractionA7.lean`
- `EEPRH/Tests/NativeCanonicalEulerXiZeroAllDepthContractionA7Audit.lean`
- `docs/EEP_AUGMENTED_AFFINE_EDGE_CARRIER_PLAN.md`
