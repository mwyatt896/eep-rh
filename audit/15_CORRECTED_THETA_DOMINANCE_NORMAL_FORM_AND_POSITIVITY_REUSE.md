# Corrected theta dominance: local normal form and positivity-reuse audit

**Date:** 9 August 2026  
**Status:** compiled local theorem and source/dependency audit; no unconditional RH theorem

## Compiled result

The new module

- `EEPRH/AnalyticEEP/NativeCanonicalEulerQECCPhysicalThetaDominanceBoundary.lean`

computes the finite corrected hierarchy balance without a zero-location,
admission, critical-line, or RH premise.  For the intrinsic hierarchy
multiplier `m` and the same-current collar mode `C`, Lean proves

\[
  Q_{\rm physical}=2(1-m)^2\lVert C\rVert^2
\]

and

\[
  \operatorname{Trace}_{\rm root}
    =2(1-m)\lVert C\rVert^2.
\]

The named theorems are:

- `carrierPhysicalHierarchyPositiveBulk_eq_detail`;
- `carrierPhysicalHierarchyPositiveBulk_eq`;
- `carrierPhysicalHierarchyRootSourceTrace_eq`;
- `rootSourceTrace_nonnegative_iff_multiplier_le_one_at_zero`;
- `rootSourceTrace_nonnegative_iff_sigma_le_half_at_zero`;
- `hasPhysicalThetaSourceDominance_iff_multiplier_le_one_at_zero`; and
- `hasPhysicalThetaSourceDominance_iff_sigma_le_half_at_zero`.

At a native-Xi zero the collar is already proved nonzero.  Consequently,

\[
  Q_{\rm physical}\le \operatorname{Trace}_{\rm root}
  \quad\Longleftrightarrow\quad
  m\le1
  \quad\Longleftrightarrow\quad
  \sigma\le\tfrac12.
\]

The focused axiom audit reports only
`[propext, Classical.choice, Quot.sound]`.

Lean also proves the still weaker local equivalence

\[
  0\le \operatorname{Trace}_{\rm root}
  \quad\Longleftrightarrow\quad m\le1
  \quad\Longleftrightarrow\quad\sigma\le\tfrac12
\]

at a native-Xi zero.  Therefore a claimed positive
Dirichlet-to-Neumann root trace is not a routine consequence of positivity;
on the canonical source it already supplies the forward critical-line half.

## Audit of existing positive constructions

Three mature positive constructions were checked as possible reuse points.

### 1. Theta-normalized CAP energy

`NativeThetaNormalizedGlobalCAPEnergy` proves positive definiteness,
substitution-invariant weighted energy, completed trajectories, and finite
telescoping.  Its Euler/Mellin connection is nevertheless the explicit
proposition `ThetaNormalizedCAPMellinIntertwining`.  The module proves a
strict-right-zero contradiction *from* that proposition; it does not
construct it.

The file has no occurrence of `CanonicalEulerTileCarrier`,
`carrierPhysicalHierarchyPotential`, or
`correctedBoundaryScaleFluxMismatch`.  Its positive energy is therefore not
the corrected same-current Dirichlet energy merely by type or dependency.

### 2. Fixed-source Weyl/Herglotz response

`NativeEulerAPFixedSourceWeylResponse` and
`NativeEulerAPInfiniteFixedSourceWeylResponse` unconditionally construct a
parameter-independent self-adjoint source colligation, its finite and
infinite Weyl functions, convergence, positive Weyl mass, the Herglotz sign
identity, and nonvanishing away from the real spectral axis.

The required equality with the theta counterterm is still the explicit
proposition `FixedSourceThetaCountertermRealization` in
`NativeEulerAPFixedSourceThetaRealizationBoundary`.  No inhabitant is
constructed.  That realization implies strict-right zero-freeness and RH,
so using it as a bridge would reintroduce the terminal theorem as a premise.

These modules also have no dependency on the corrected carrier or physical
QECC hierarchy.

### 3. Continuous theta/CAP self-adjoint core

The continuous core is dense, closable, essentially self-adjoint, and has a
unitary Cayley transform.  The earlier analytic audit showed that canonical
Xi-zero graph admission/positive lift remains an explicit unconstructed
condition.  No later corrected-carrier module supplies that graph edge.

## Exact implication for further work

The remaining object cannot be another generic positive norm.  It must be a
parameter-independent positive Dirichlet-to-Neumann/Weil operator built on
the corrected tile-hull carrier, together with a proved same-current
intertwining theorem identifying:

1. its interior quadratic form with
   `carrierPhysicalHierarchyPositiveBulk`;
2. its boundary response with
   `carrierPhysicalHierarchyRootSourceTrace - XiReturnFlux`; and
3. its canonical source state with the corrected Euler--theta carrier.

Only after those three statements are derived from premises weaker than the
critical-line law may operator positivity be used to inhabit universal
physical theta-source dominance.  The compiled local equivalence is the
acceptance test for that construction.
