# Audit 45: augmented discrete commuting square A6

## Result

Gate A6 now has a compiled **discrete source-aware** commuting square.  The
new module does not alter any legacy K4/K5 carrier and does not coerce finite
permutation data into the incompatible continuous `CAPPhysicalHullCoupling`
type.

## Compiled objects

- `CAPDiscreteHullCoupling` packages the exact A4 occurrence transport,
  selected stationary-H seed transport, global seam-read path independence,
  and the finite typed-address crosswalk.
- `A6DiscreteDirectedEdgePairCrosswalk` certifies the first and recurrent
  `F/H` addresses from primitive generator lemmas.  It is intentionally
  separate from `CAPDirectedEdgePairPhysicalCrosswalk`; no contracted-fractile
  realization is asserted.
- `a6AugmentedCollaredBoundaryLinear` carries the literal rectangular
  `collaredAPBoundaryLinear : C2_col -> C1_col` in the first coordinate and
  preserves the affine source fibre in the second coordinate.
- `a6AugmentedFaceRefinementLinear` applies the complete 180-face
  `collaredAPTopologicalInflationLinear` and leaves the source fibre fixed.
- `a6AugmentedCommutingSquare` proves the operator identity

  ```text
  M_aff o partial2_aug = partial_occ o M_aff_edge
  ```

  as an equality of top-level complex linear-map compositions.
- `a6AugmentedCommutingSquare_allDepths` proves the same equality after every
  finite iterate of the complete face substitution.

## Mandatory scope boundary

The theorem `stationaryHAffineContinuousPromotion_geometric_blind` proves
that `M_aff` depends only on the stationary-H source fibre.  Hence the square
is not an independently derived substitution law on the 2,430 geometric
edges.  It does not construct the legacy continuous hull coupling,
contracted-fractile crosswalk, radius `0 -> 1` noncoherent cocycle identity,
asymptotic Stokes closure, or RH theorem.

## Verification

- Focused production-and-audit build: **4,163 jobs**, successful.
- Local seed/first/loop generator theorems: no axioms.
- All printed load-bearing transport, boundary, refinement, and square
  declarations depend only on `propext`, `Classical.choice`, and
  `Quot.sound`.
- No `native_decide` certificate is used by the new A6 module.
- Full `EEPRH` umbrella build: **4,639 jobs**, successful.

## Files

- `EEPRH/AnalyticEEP/NativeCanonicalEulerXiZeroAugmentedCommutingSquareA6.lean`
- `EEPRH/Tests/NativeCanonicalEulerXiZeroAugmentedCommutingSquareA6Audit.lean`
- `docs/EEP_AUGMENTED_AFFINE_EDGE_CARRIER_PLAN.md`
- `audit/45_XI_ZERO_AUGMENTED_DISCRETE_COMMUTING_SQUARE_A6.md`
