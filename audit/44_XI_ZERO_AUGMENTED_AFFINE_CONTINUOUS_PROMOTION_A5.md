# Audit 44: augmented affine continuous promotion (Gate A5)

## Result

The continuous-promotion portion of Gate A5 is closed.  The full physical
hull/fractile restriction reaches a precise stop condition and remains open.

The A4 coordinate permutation is now a Mathlib
`LinearIsometryEquiv.piLpCongrLeft`.  Its continuous-linear form acts on the
entire authenticated legal-occurrence carrier and agrees definitionally with
the raw A4 transport.  It preserves norms and has operator norm at most one.

The global augmented operator is

```text
M_aff phase =
  occurrenceReindex phase
    o pathSingletonInsertion phase
    o augmentedSourceProjection.
```

For every phase and augmented edge state, Lean proves

```text
M_aff phase state = thetaSourceOccurrenceSeed state.source
||M_aff phase state|| = ||state.source||
||M_aff phase|| <= 1.
```

Consequently the promoted operator is path independent, and the constant one
is independent of the spectral parameters, analytic radius, and collared
depth.

## Domain and support audit

The legal-occurrence index is finite.  Each coordinate contains the existing
continuous logarithmic `L²` profile, but the A5 operator only permutes the
finite outer coordinates and never evaluates an integral or changes a fibre
function.  Therefore no new measurability theorem, compact-support cutoff, or
filter-based construction is required for continuity.

The output is proved to lie in
`StationaryHAuthenticatedBoundarySubspace`, the range of the published
stationary-H singleton insertion.  It vanishes at every legal occurrence
other than `thetaSourceOccurrencePatch`.  This is a stronger support statement
than a loose cutoff estimate and rules out radius-dependent support growth.

For a current satisfying `IsPhysicalAugmentedAffineEdgeCurrent`, the promoted
output is exactly the existing `fusedCrossRoleThetaSourceProfile` from that
same shallow current.  This closes local source-incidence compatibility.

## Mandatory stop condition

The local physical-incidence predicate is not the same thing as a global
physical Hat-hull/fractile theorem.  The repository now contains the exact
productive-branch closure, but the source tables still do not construct:

1. a concrete `CAPPhysicalHullCoupling`, including physical rerooting and the
   equivariant Minkowski-torus coordinate; or
2. a `CAPDirectedEdgePairPhysicalCrosswalk` for the genuine stationary-H seed
   occurrence and contracted fractile refinement predicates.

The production module defines `A5PhysicalHullFractileControl` to state these
two required data together, but supplies no value.  Arbitrary predicates such
as `True` are explicitly not accepted as a physical replacement.  Therefore
the following are not claimed:

- restriction of `M_aff` to the actual Hat hull;
- the rectangular boundary/refinement naturality square;
- the first cross-clock incidence law or radius telescope;
- asymptotic Stokes closure or RH.

## Reviewer safeguards

- The operator is constructed directly from already bundled isometries and a
  continuous projection; no raw-function continuity proof is needed.
- Norm control is first proved on the reindexing and singleton components,
  then on the augmented composite.
- No continuous integral is transported, so no new Borel-measurability
  obligation exists at this gate.
- The strict authenticated singleton range replaces an artificial compact
  hull-cutoff indicator.

## Files

- `EEPRH/AnalyticEEP/NativeCanonicalEulerXiZeroAugmentedAffineContinuousPromotionA5.lean`
- `EEPRH/Tests/NativeCanonicalEulerXiZeroAugmentedAffineContinuousPromotionA5Audit.lean`

## Verification

The focused production-and-audit build completes in **4,162 jobs**.
The complete `EEPRH` umbrella build completes in **4,637 jobs**.

All printed load-bearing declarations use exactly the permitted subset of:

```text
propext, Classical.choice, Quot.sound
```

A source-hygiene scan finds no `sorry`, `admit`, project `axiom`, or
`native_decide` declaration in either new Lean file.
