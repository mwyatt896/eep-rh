# Wave K6.5 radius-coherent boundary residual audit

## Verdict

The exact finite K6.5 residual and its same-current decomposition are now
compiled.  The requested prior assemblies do not, however, prove its tail
convergence.  They reduce the target to two independent missing theorems.

The production definition is

```lean
k65BoundaryResidual sigma tau radius =
  canonicalK64MixedMetricPhysicalEnergy sigma tau radius -
    carrierPhysicalRoleScaleIncidenceGreenPairing
      (canonicalCarrier sigma tau)
```

At a native-Xi zero, Lean proves the pointwise identity

```text
k65BoundaryResidual(radius)
  = profileToScalarBoundaryGap(radius)
      - orientedTerminalResidual(radius).
```

This is the cancellation-before-limit formulation required by the two
different source and completion clocks.

## Reuse of the prior finite assemblies

The K6.4 mixed energy is definitionally the canonical fused-Hodge positive
interior energy:

```lean
canonicalK64MixedMetricPhysicalEnergy_eq_fusedHodgeInterior
```

The oriented residual theorem closes the native-Xi exterior channel and
therefore gives the finite decomposition:

```lean
k65BoundaryResidual_eq_profileGap_sub_orientedResidual
```

The older raw residual is also exposed explicitly:

```lean
k65BoundaryResidual_eq_profileGap_sub_rawResidual_sub_injected
```

The additional subtracted term is the once-injected source energy.  The raw
`fusedHodgeFiniteTerminalStokesResidual` counts that source twice; it cannot
serve as the terminal tail without the already compiled orientation
correction.

Independently, the scalar QECC source balance gives:

```lean
k65BoundaryResidual_eq_energy_add_bulk_sub_rootSource
```

Thus the named finite source balance is reused, but it exposes a retained
root-source trace rather than proving residual decay.

## Exact two-part stop condition

The sufficient constructor is now kernel-visible:

```lean
k65Completion_of_profileAgreement_and_orientedSeamClosure
```

It requires:

1. `HasK65OrientedSeamTailClosure`, the previously isolated oriented
   physical seam residual tending to zero; and
2. `HasK65ProfileToScalarBoundaryAgreement`, the finite profile boundary
   converging to the scalar QECC Fold/return pairing.

No inhabitant of either proposition is introduced.

The second premise is classified exactly by

```lean
k65ProfileToScalarBoundaryGap_tendsto_zero_iff
```

It is equivalent to equality between the completed profile Fold flux and
the scalar carrier pairing.  Their difference has the compiled normal form

```text
2 * m * (1 - m) *
  (||completed profile state||^2 - ||scalar collar mode||^2).
```

The repository contains no isometric crosswalk identifying these two
carrier norms.  This is not supplied by finite CAP Green--Stokes, by K6.2's
orbit analysis bound, or by K6.4's continuous Duhamel convergence.

## Consequence for the terminal route

The existing oriented-seam closure alone already feeds the earlier
profile-flux critical-line/RH suffix.  The scalar K6.5 target is stronger:
it additionally demands exact profile-to-scalar boundary agreement.  The
next mathematical decision should therefore be one of:

- construct an authenticated isometric crosswalk between the completed
  profile state and `carrierCollarMode`, then prove the oriented seam tail;
  or
- use the already compiled profile-flux suffix and avoid imposing the
  unnecessary scalar equality.

Neither option is completed by the present finite identities.

## Files and verification

- `EEPRH/AnalyticEEP/NativeCanonicalEulerCollaredAPK65BoundaryResidual.lean`
- `EEPRH/Tests/NativeCanonicalEulerCollaredAPK65BoundaryResidualAudit.lean`

Focused results:

- production target: 4,156 jobs;
- focused audit target: 4,157 jobs;
- complete `EEPRH` umbrella target: 4,623 jobs;
- all nine printed load-bearing theorems depend exactly on `propext`,
  `Classical.choice`, and `Quot.sound`;
- no `sorry`, `admit`, project axiom, critical-line premise, or RH premise
  is present in the new production module.

The source-aware K6.5 certificate remains uninhabited; no unconditional RH
theorem is claimed.
