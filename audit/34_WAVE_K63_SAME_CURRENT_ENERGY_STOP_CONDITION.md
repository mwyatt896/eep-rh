# Wave K6.3 same-current energy: compiled closure and exact stop condition

Date: 2026-08-11

## Verdict

Wave K6.3 has two distinct conclusions.

1. The genuinely fused, parameter-dependent scale-minus-return port now has
   a complete finite same-current theorem.  At every collared orbit depth,
   the K6.2 analysis map recovers the canonical positive Duhamel defect, its
   pulled-back energy is nonnegative, and that energy is exactly the existing
   canonical finite Duhamel physical energy.
2. The stronger requested identification with the older K5
   `canonicalFaceDrivenPhysicalKernelStokesEnergy` is not proved and must not
   be inserted as a rewrite.  The older K5 quantity is built from the fixed
   affine theta-source orbit and the ordinary coefficient Gram form; at fixed
   cutoff radius and collared depth it is independent of `(sigma,tau)`.  The
   fused Duhamel defect is parameter-dependent and is measured in the positive
   chiral CAP metric.  A direct universal equality would therefore force a new
   parameter-rigidity theorem.

This is the required K6.3 stop condition.  Wave K6.4 has not been opened.

## What compiled

Production:

- `EEPRH/AnalyticEEP/NativeCanonicalEulerCollaredAPDuhamelEnergyK63.lean`

Focused audit:

- `EEPRH/Tests/NativeCanonicalEulerCollaredAPDuhamelEnergyK63Audit.lean`

The production target builds in **4,148 jobs**.  The focused audit builds in
**4,149 jobs**.  The complete `EEPRH` umbrella, including both, builds in
**4,617 jobs**.

The principal compiled declarations are:

- `canonicalK63CoefficientDefect` -- the complete coefficient-level
  scale-minus-return port defect;
- `k61CoherentPositiveOccurrenceSynthesis_canonicalK63Defect` -- exact
  synthesis into the canonical positive Duhamel defect;
- `canonicalK63CollaredDefect` -- the same defect placed in every literal
  K6.2 collared orbit;
- `collaredOrbitPositiveDuhamelAnalysis_canonicalDefect` -- exact recovery at
  every collared depth;
- `collaredOrbitRecoveredDuhamelEnergy_nonnegative` -- unconditional finite
  positivity;
- `collaredOrbitRecoveredDuhamelEnergy_canonical` -- exact equality with
  `canonicalFusedThetaDuhamelFinitePhysicalEnergy`;
- `collaredDuhamelPortReturn_add_energy_eq_root_canonical` -- the same-current
  two-ended Green identity;
- `canonicalK63SameCurrentMellinRead`,
  `canonicalK63SameCurrentXiRead`,
  `canonicalK63SameCurrentDtNRead`, and
  `canonicalK63SameCurrentFiniteWeylRead` -- all analytic reads projected from
  one `canonicalCollaredDuhamelCurrent` record;
- `canonicalK5FixedSourceStokesEnergy_parameter_independent` -- the decisive
  old-K5 source-energy audit; and
- `fixedSourceK5EnergyAgreement_forces_parameter_independence` -- the formal
  statement of what the rejected direct identification would imply.

The bundled checkpoint is `k63SameCurrentPortEnergyCertificate`.

## The two energy forms are not interchangeable

| Feature | Older K5 source energy | Compiled K6.3 fused-port energy |
|---|---|---|
| State being measured | fixed affine theta-source orbit | scale port minus boundary-return port |
| Spectral dependence | independent of `(sigma,tau)` at fixed radius/depth | parameter-dependent through the fused Mellin transport |
| Metric | ordinary coefficient Gram on collared faces | pullback of the positive chiral CAP occurrence metric |
| Current provenance | fixed-source K4/K5 row | one three-port `CollaredDuhamelCurrent` |
| Status | positive finite theorem, but not the Duhamel energy | exactly equals canonical finite Duhamel physical energy |

The distinction is structural, not a normalization mismatch.  Multiplying
the fixed source form by an arbitrary scalar, erasing the return port, or
postulating an equality would violate the source-retention and no-scalar-
collapse checks.

## Exact next construction

Before K6.4, a repair wave must derive a **mixed-metric physical incidence
law** on the fused three-port carrier.  Its job is not to map the fixed source
alone to the Duhamel defect.  It must:

1. retain scale, boundary-return, and affine theta-source ports together;
2. derive the positive chiral CAP pairing from primitive collared Hat/AP
   incidence on that same record;
3. prove the corresponding finite Stokes form equals the compiled K6.3
   port energy; and
4. only then compare or replace the older ordinary-Gram K5 row.

The required theorem must be parameter-independent as an operator while its
input current may depend on `(sigma,tau)`.  This avoids the false fixed-source
identification isolated above.

## Axiom and premise audit

All sixteen load-bearing declarations printed by the focused audit use
exactly:

```text
[propext, Classical.choice, Quot.sound]
```

The K6.3 production and audit sources contain no `sorry`, `admit`, project
axiom, `native_decide`, Xi-zero hypothesis, admission premise, critical-line
premise, or RH theorem.

## Scope statement

This wave is a fully checked reduction and obstruction audit.  It is not an
unconditional Lean proof of RH, and it does not authorize opening the
continuous-completion wave until the mixed-metric physical incidence law is
constructed and compiled.
