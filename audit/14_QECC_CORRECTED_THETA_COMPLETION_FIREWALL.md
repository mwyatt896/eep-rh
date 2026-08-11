# Corrected physical theta router, completion square, and proof firewall

**Date:** 9 August 2026  
**Status:** compiled and axiom-audited checkpoint; not an unconditional RH theorem

## New compiled modules

- `EEPRH/AnalyticEEP/NativeCanonicalEulerQECCPhysicalCorrectedThetaRouter.lean`
- `EEPRH/AnalyticEEP/NativeCanonicalEulerQECCPhysicalCorrectedThetaCompletion.lean`
- `EEPRH/AnalyticEEP/NativeCanonicalEulerQECCPhysicalCorrectedThetaFirewall.lean`
- their focused audit modules under `EEPRH/Tests/`

Every audited terminal theorem reports only
`[propext, Classical.choice, Quot.sound]`.

## What is now closed

The corrected normalized carrier supplies one phase-valued hierarchy
potential

\[
  U_n=m^n C,
\]

and Lean proves that:

1. `U_n` reads the normalized tile-native collar at every finite tile depth;
2. its Hilbert readout is exactly the physical QECC hierarchy potential;
3. its finite difference is exactly the physical inward differential;
4. all internal finite seams telescope; and
5. the completed boundary channel closes at a native Xi zero.

The independent bilateral theta completion is now connected to this same
carrier by the exact equation

\[
  C+\tfrac12
  =2\bigl(\Theta_{\rm lower}+\Theta_{\rm upper}\bigr)
  =\Xi_{\rm EEP}.
\]

Both theta primitives have their already proved opposite-end tail limits.

## Decisive correction

At an Xi zero,

\[
  C=-\tfrac12\ne0.
\]

Therefore the retained Green--Stokes root source is not a disappearing
outer theta tail.  Bilateral completion closes the exterior Xi seam while
leaving the neutral source reservoir visible.  Removing that reservoir
would be another carrier collapse.

The older conditional Green--Euler--Mellin normalization theorem remains
valid, but its final arithmetic energy identification is an explicit
predicate on the earlier source-addressed/multiplicative carrier.  It does
not prove the corrected source estimate.

## Exact remaining theorem

Define universal corrected source dominance by

\[
  \forall s,\quad
  \Xi_{\rm EEP}(s)=0
  \Longrightarrow
  Q_{\rm physical}(s)
  \le \operatorname{Trace}_{\rm root}(s)
      -\operatorname{Flux}_{\Xi\rm-return}(s).
\]

Lean now proves

\[
\boxed{
  \text{universal corrected source dominance}
  \iff
  \text{nonnegative corrected coloured Green at every Xi zero}
  \iff
  \text{native critical-line law}.
}
\]

The relevant declarations are:

- `EveryNativeXiZeroHasPhysicalThetaSourceDominance`;
- `everyPhysicalThetaSourceDominance_iff_everyCorrectedGreenNonnegative`;
- `everyPhysicalThetaSourceDominance_iff_nativeXiCriticalLineLaw`; and
- `riemannHypothesis_of_everyPhysicalThetaSourceDominance`.

The last theorem is conditional and keeps the remaining premise visible.
No closed inhabitant of universal source dominance is constructed here.

## Valid continuation

A valid continuation must construct a positive, source-aware
Dirichlet-to-Neumann/Weil form for the corrected tile-hull current and prove
its sign from arithmetic--geometric--topological data that do not already
encode Xi-zero location.  Another incidence relabeling, tail wrapper,
admission structure, or boundary equality would only restate the compiled
firewall equivalence.
