# Audit 55: Volterra-kernel universal positive-step obstruction

## Result

The proposed universal positive-step Volterra identity has been checked
against the explicit analytic definitions.  It does not hold.

The desired equation

```text
I * K(x) = centeredThetaDuhamelScaleMemory alpha a x
```

is equivalent to the additional lower-mode translation law

```text
I * K(x)
  = centeredThetaMode alpha (x - a)
      - centeredThetaLogMellinMultiplier alpha a
          * centeredThetaMode alpha x.
```

The right side is the exact Duhamel finite-translation defect already proved
in the project.  Nothing in that theorem identifies this interval memory
with the instantaneous source value on the left.

## Exact counterexample

At `alpha = 0` and `x = 0`, the free and forward phases are both one.  The
memory is therefore

```text
- integral (-a)..0 (centeredThetaLogKernel t),
```

which is real.  The proposed source is `I * centeredThetaLogKernel 0`, whose
imaginary part is strictly positive because the central theta kernel is
strictly positive.  Lean consequently proves that the pointwise identity is
false for every real step `a` at parameter zero.

This includes every positive step and, specifically, the positive physical
Hat step.  Thus there is no parameter-independent theorem establishing the
identity for all positive steps and all spectral parameters.

## Review of the supplied safeguards

The supplied piecewise-cell warning does not apply to this scalar integral.
`centeredThetaWeightedSource` is the product of a complex exponential with
the explicit continuous centered theta kernel.  It is not a 15-contact-state
piecewise Hat field, and the project already proves its continuity and the
fundamental-theorem-of-calculus identity for its interval integral.

Treating the free phase through its character laws is sensible proof
engineering, but character algebra cannot turn a real zero-parameter memory
into the nonzero imaginary central source.  Packaging the integral as a
convolution operator likewise changes no mathematical content.

The synthesis map from K6.1 can transport a proved equality.  It cannot
repair this counterexample or manufacture trace-class structure.  No valid
trace-class conclusion follows from bounded synthesis alone.

## Remaining honest target

This obstruction refutes the proposed universal theorem.  It does not by
itself decide whether the equation could hold for a specially constrained
nonzero parameter satisfying `nativeXiEEP sigma tau = 0`.  Proving that
restricted statement would require a new analytic theorem about the explicit
theta kernel and the zero parameter; it is not supplied by Hat incidence.

No Volterra premise, trace-class structure, asymptotic Stokes certificate,
critical-line law, or RH conclusion is introduced.

## Verification

- Focused production file: compiled successfully.
- Focused production-and-audit build: **4,173 jobs**, successful.
- Complete `EEPRH` umbrella build: **4,659 jobs**, successful.
- Axiom audit: every printed theorem depends only on `propext`,
  `Classical.choice`, and `Quot.sound`.
- No `sorry`, admission, arbitrary normalization, or project axiom is used.

## Files

- `EEPRH/AnalyticEEP/NativeCanonicalEulerXiZeroVolterraKernelResolution.lean`
- `EEPRH/Tests/NativeCanonicalEulerXiZeroVolterraKernelResolutionAudit.lean`
- `audit/55_XI_ZERO_VOLTERRA_KERNEL_RESOLUTION_STOP_CONDITION.md`
