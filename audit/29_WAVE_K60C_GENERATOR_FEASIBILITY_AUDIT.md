# Wave K6.0C generator-feasibility audit

Date: 2026-08-11

## Verdict

Wave K6.0C passes. One already-authenticated phase-5 collared generator has
a legal continuous source occurrence, exact sixfold child refinement,
structural orientation/chirality phase, retained affine theta-source port,
and strictly positive local source norm. No new collar choice or arbitrary
normalizing scalar was needed.

This is a bounded one-generator feasibility result. It is not the global K6
synthesis, an inverse-limit construction, or an RH theorem.

## Selected generator and child

The parent is `canonicalPhase5CollaredAPFace`: contact state zero, ambient
frame zero, positive side. The child is contact state three, frame five,
positive side. The following compiled theorems authenticate them:

- `primaryK60CParentFace_physical`;
- `primaryK60CChildState_physical`;
- `primaryK60CRefinementFrame_legal`;
- `primaryK60CChildFace_refines`;
- `collaredSubstitution2Integral_primaryK60CChild_parent`;
- `primaryK60CChildFace_raw_refinement`.

Thus the selected coefficient is the structurally derived integer `1`; it
is not an analytic tuning parameter.

## Orientation and chirality

`physicalCollarRoleTransitionPhase_eq_sideTransitions` proves for every role
and every child/parent collar state that the two-ended phase is the left AP
transition multiplied by the conjugate right AP transition. Its generator
specialization is `primaryK60C_orientation_chirality_agree`, and the phase
has norm one by `norm_primaryK60C_roleTransitionPhase`.

## Continuous source occurrence and energy

`primaryK60CContinuousOccurrenceAddress` is the existing typed legal patch
`thetaSourceOccurrencePatch`. The theorem
`primaryK60CContinuousOccurrenceAddress_legal` recovers the exact published
stationary-`H`, slot-zero address.

`primaryK60CGeneratorSynthesis` reuses the canonical singleton insertion.
It requires no arbitrary basis. Lean proves:

- its parent read is exactly `thetaSourceOccurrenceSeed` at the legal
  occurrence; and
- the sum of squared norms over all 180 collared faces is exactly the input
  profile norm squared.

The canonical K6.0B current reads the same fused affine theta source at this
face. `canonicalCollaredDuhamelCurrent_primaryThetaSource_norm_pos` proves
strict positivity at each cutoff `radius + 1`.

## Compilation and axiom audit

- production target: 4,143/4,143 jobs, success;
- focused audit target: 4,144/4,144 jobs, success;
- complete `EEPRH` umbrella: 4,607/4,607 jobs, success;
- checked declarations: fourteen;
- axiom envelope: `propext`, `Classical.choice`, `Quot.sound` only.

The production and audit sources contain no `sorry`, `admit`, project
`axiom`, `native_decide`, Xi-zero premise, admission premise, or
critical-line/RH definition.

## Scope boundary

The module proves that the authenticated local ingredients are mutually
compatible on one physical generator. K6.1 must still construct the global
bounded physical synthesis, prove its range/injectivity and norm law, and
then extend the generator commutation structurally. None of those global
claims is smuggled into this certificate.
