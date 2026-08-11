# Audit 47: Gate A8 exact-coboundary telescope feasibility

## Result

Gate A8 now has a compiled, correctly typed exact-coboundary feasibility
theorem and a bound-free finite telescope.  They expose a remaining coherent
Duhamel increment that the source-only A6 square cannot absorb.

## Typed boundary read

The collared boundary and all augmented carriers are already complex linear;
there is no scalar-ring cast to repair.  The A8 comparison map explicitly
composes the A6 augmented boundary, A5 occurrence promotion, authenticated
boundary-role transport, and positive CAP promotion.

Lean proves that this entire composite still reads only the independent
stationary-H source fibre.  The legacy face coordinate is preserved by A6,
but the current A5 read is geometrically blind to it.

## Exact finite normal form

For every spectral parameter, analytic radius, collared depth, and legal
phase, the compiled identity is

```text
horizontal affine radius cocycle
  = coherent Duhamel coefficient increment
  + A8 oriented stationary-H source coboundary.
```

The proof keeps every operation in the positive occurrence Hilbert carrier;
there is no coordinate expansion, custom metric, or parameter-dependent
normalization.

## Feasibility equivalence

The prior local-incidence theorem says that the coherent K6.1 range and the
stationary-H singleton range meet only at zero.  Applying it to the exact
normal form gives the compiled equivalence

```text
A8ExactCoboundaryAt phase sigma tau radius depth
  iff
canonicalK63CoefficientDefect sigma tau (radius + 1)
  = canonicalK63CoefficientDefect sigma tau radius.
```

Therefore the A6 geometric square supplies an exact horizontal coboundary
exactly when the consecutive coefficient-level Duhamel defects coincide.
That equality is not available from the current project and is not assumed.
The module also exports the corresponding no-witness theorem from any future
proof that the defects differ.

## Algebraic telescope

The horizontal sum is proved by structural `Finset.sum_range_succ`
induction, entirely inside the fixed occurrence carrier:

```text
sum (radius cocycle), radius < N
  = affine occurrence defect at N - affine occurrence defect at 0.
```

This is an endpoint difference, not an automatic zero.  Neither exactness nor
the A7 norm factor one proves endpoint annihilation.

## Consequence

Gate A8 is not closed.  The remaining admissible inputs are an independently
proved annihilation of the coherent Duhamel coefficient increment, or an
endpoint theorem that sends the displayed finite difference to zero.  No
asymptotic Stokes closure, source-aware completion certificate, or RH theorem
is asserted.

## Verification

- Focused production build: **4,164 jobs**, successful.
- Focused production-and-audit build: **4,165 jobs**, successful.
- Complete `EEPRH` umbrella build: **4,643 jobs**, successful.
- Every printed load-bearing declaration uses only `propext`,
  `Classical.choice`, and `Quot.sound`.
- No `sorry`, project admission, native-evaluator certificate, loose norm
  estimate, or parameter-dependent scalar correction occurs in A8.

## Files

- `EEPRH/AnalyticEEP/NativeCanonicalEulerXiZeroExactCoboundaryTelescopeA8.lean`
- `EEPRH/Tests/NativeCanonicalEulerXiZeroExactCoboundaryTelescopeA8Audit.lean`
- `docs/EEP_AUGMENTED_AFFINE_EDGE_CARRIER_PLAN.md`
