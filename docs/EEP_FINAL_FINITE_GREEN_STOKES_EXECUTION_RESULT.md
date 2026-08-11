# Finite Green--Stokes execution result

**Date:** 9 August 2026  
**Verification status:** the new production module and focused axiom audit
build successfully in Lean.

## Outcome

The first finite positive-cell route from the approved blueprint has been
executed on the corrected normalized EEP carrier.  It does not provide the
missing positive Green energy.

The normalized canonical source is lifted to every authenticated Hat/CAP
child occurrence.  The existing conditional expectation recovers the parent
packet exactly:

\[
P J_N=\operatorname{parent}_N.
\]

Because this is the genuine oriented lift, its ordinary occurrence detail is
zero:

\[
d_N=J_N-WPJ_N=0,
\qquad
\lVert d_N\rVert^2=0.
\]

The reason is structural.  The existing occurrence projection is block
diagonal in `(Euler role, parent)`.  It measures refinement variation inside
each role.  The corrected Green boundary instead compares the scale/collar
role with the boundary-return role.  That cross-role comparison is invisible
to the old projector.

![Finite execution result](visuals/physical_coloured_green_bridge/05_finite_green_stokes_execution_result.png)

## Unconditional Lean results added

The production module is
`EEPRH/AnalyticEEP/NativeCanonicalEulerPhysicalGreenAcceptance.lean`.
It proves:

- `normalizedCanonicalFaceCells_eq_root`;
- `authenticatedOccurrenceP_normalizedCanonicalOccurrenceState`;
- `normalizedCanonicalOccurrenceDetail_eq_zero`;
- `normalizedCanonicalOccurrenceBulkEnergy_eq_zero`;
- `normalizedPhase5OccurrenceAcceptanceData`;
- `localFoldAddition_does_not_force_greenNonnegative`;
- `phase5Certificate_and_localFold_do_not_force_greenNonnegative`; and
- `correctedBoundary_eq_zero_of_eq_ordinaryOccurrenceBulk`.

The focused audit is
`EEPRH/Tests/NativeCanonicalEulerPhysicalGreenAcceptanceAudit.lean`.
Its reported axiom set is only:

```text
[propext, Classical.choice, Quot.sound]
```

No Xi-zero, critical-line, admission, passivity, or RH premise appears in the
new acceptance theorems.

## Finite countermodel

Lean constructs the local Fold/addition state

\[
M=-1,
\quad W=1,
\quad N=1,
\quad C=WM=-1,
\quad B=N+C=0,
\quad m=2.
\]

It satisfies the primitive collar product, boundary sum, and positive-scale
conditions, but

\[
D=2m(1-m)C^2-2B^2=-4<0.
\]

Therefore primitive Fold/addition legality plus the algebraic phase-5
occurrence certificate does not force the needed nonnegative Green sign.
This countermodel is not asserted to be a classical Xi zero; it isolates the
finite logical insufficiency of those premises.

## Exact next construction

The surviving finite route requires a new operator derived from physical CAP
incidence:

\[
\partial_{rs,N}:
\mathcal H_{\mathrm{occ},N}
\longrightarrow
\mathcal H_{\mathrm{role/scale},N}.
\]

It must:

1. be fixed before `sigma`, `tau`, Xi, or a desired sign is examined;
2. have authenticated off-diagonal entries joining the scale/collar and
   boundary-return occurrences;
3. preserve the phase-5 physical collar under refinement;
4. define a genuinely positive energy
   \(Q_N^{rs}=\lVert\partial_{rs,N}J_N\rVert^2\); and
5. satisfy the independently proved finite identity

\[
D_N=Q_N^{rs}+E_{\Xi,N}+\Phi_{N+1}-\Phi_N.
\]

The existing physical-crosswalk interface is still uninhabited, so the
matrix cannot honestly be declared from the current algebraic recurrence
alone.  Once the physical crosswalk and this off-diagonal connection are
constructed, the existing telescoping, Xi boundary closure, reflection, and
Mathlib reduction provide the remaining suffix.

## Current proof status

This execution strengthens and clarifies the project, but it is not an
unconditional Lean proof of RH.  It rejects one concrete non-circular
candidate for the missing positive energy and specifies the smaller, exact
geometric construction that would have to replace it.
