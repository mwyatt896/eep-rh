# Augmented stationary-H affine edge carrier plan

**Status:** Gates A1--A4, the bounded continuous-promotion subwave of A5, and
the discrete source-aware rectangular square of A6 are compiled.  A6 keeps
the literal 180-face/2,430-edge collared boundary in the augmented carrier
and proves an operator-composition identity at every finite face-substitution
depth.  Its promoted occurrence read depends only on the new stationary-H
source fibre; Lean also proves it is blind to the legacy geometric edge
coordinate.  Therefore the physical hull/fractile chain map, cross-clock
Stokes incidence, asymptotic closure, and RH conclusion remain open.

## 1. Reason for the augmentation

The compiled cross-clock feasibility theorem proves that the first
analytic-radius affine cocycle is outside the range of the coherent K6.1
occurrence synthesis.  Therefore no edge read of the form

```text
K6.1 coherent synthesis o coefficient-level edge analysis
```

can provide the missing cross-clock incidence law.

The existing 2,430-edge carrier contains collared geometric coefficients.
The independently authenticated stationary-H theta source is a complete CAP
coefficient profile placed at a legal Hat occurrence.  It must be retained
as a separate source fibre instead of being inferred from the old geometric
coordinates.

## 2. Non-breaking carrier architecture

No existing K3--K6 carrier is changed.  The new module defines a separate
flat product wrapper

```text
AugmentedAffineEdgeState =
  CollaredAPEdgeProfileState x StationaryHSourceEdgeFiber
```

where `StationaryHSourceEdgeFiber` is the already used complete continuous
CAP coefficient Hilbert space.  An augmented current contains the existing
`CollaredDuhamelCurrent` and one value of this product.  A separate
Prop-valued physical-incidence predicate ties

1. the shallow current to the compiled K6.0B physical equations;
2. the geometric edge coordinate to the exact K4 cellular row; and
3. the source fibre to the existing cross-role theta source profile.

The explicit forgetful projection returns the old K4 current.  Thus all
compiled K4/K5 theorems remain untouched.

## 3. Execution gates

### Gate A1 -- flat augmented carrier

- Define the source fibre, product edge state, and augmented current.
- Use the existing product normed complex-module instances.
- Do **not** assert that the legacy 2,430-edge function carrier already has a
  Mathlib `InnerProductSpace` instance: it does not.  When the metric is needed
  in Gate A7, construct either an explicit finite `PiLp 2` realization or an
  explicit incidence energy form and prove its relationship to the product
  norm.  No synthetic inner-product instance may be introduced merely to make
  type-class search succeed.
- Do not introduce `Sigma`, nested dependent subtypes, or a global carrier
  refactor.

### Gate A2 -- physical incidence and forgetfulness

- Define the physical-incidence predicate separately from the data.
- Construct the canonical augmented state.
- Prove canonical physicality.
- Prove forgetting recovers the literal K4 current and its exact K4/K5
  kernel state.

### Gate A3 -- generator-local stationary-H read

- Construct the stationary-H occurrence insertion from the published legal
  source address.
- Compose it with the existing boundary-role transport and positive CAP
  promotion.
- Prove its canonical read is exactly the existing K6.4 source occurrence.
- Do not yet assert alternate-child path independence.

### Gate A4 -- transported path independence

For alternate legal H-child paths `p` and `q`, prove equality only after the
canonical frame/chirality transports:

```text
T(frame p) (J_H p) = T(frame q) (J_H q).
```

Raw child occurrences remain distinct.

**Compiled result.**  The primitive slots are `[2, 0, 1]` and their frames are
`[5, 3, 1]`.  The old diagonal role transport alone is proved insufficient.
A generator-local occurrence permutation transports the complete multi-port
profile to the published stationary-H coordinate, after which every analytic
read equals the existing A3 read.  Common rigid normalization also makes the
oriented left-F seam read identical.  The bundled seam/profile read is
therefore path-independent.  The full recurrent A/B contact ledgers remain
different, so this is not raw-collar equality and does not yet assert the
physical hull/fractile crosswalk needed by A5.

### Gate A5 -- continuous promotion and rectangular refinement naturality

**Compiled continuous subwave.**  The A4 permutation is bundled through
`LinearIsometryEquiv.piLpCongrLeft`, so it is a structural reindexing of the
finite legal-occurrence axis and never unfolds or integrates the internal
logarithmic `L²` fibre.  Composing the path-specific isometric singleton
insertion with the augmented carrier's second projection gives
`stationaryHAffineContinuousPromotion`.  For every phase and augmented state:

```text
M_aff phase state = thetaSourceOccurrenceSeed state.source
||M_aff phase state|| = ||state.source||
||M_aff phase|| <= 1.
```

The output lies in the range of the published stationary-H insertion and is
zero at every other legal occurrence.  On an existing locally physical
augmented current it reads the literal cross-role theta source from that same
current.

**Open physical subwave / stop condition.**  A full restriction to the actual
Hat hull and contracted fractile boundary still needs a concrete
`CAPPhysicalHullCoupling` and a
`CAPDirectedEdgePairPhysicalCrosswalk` for the genuine geometric occurrence
and refinement predicates.  The exact productive-branch closure is already
compiled elsewhere; it does not by itself supply either of these two
crosswalks.  The legacy types are intentionally not inhabited by the
discrete A6 data.  Until the missing geometry is constructed, do not claim a
physical hull/fractile boundary/refinement square.

### Gate A6 -- discrete source-aware rectangular square

**Compiled discrete subwave.**  A separate `CAPDiscreteHullCoupling` records
the exact A4 occurrence permutation, selected-seed transport, seam-read path
independence, and a generator-local typed-address crosswalk.  The address
crosswalk deliberately does not inhabit the stronger historical
`CAPDirectedEdgePairPhysicalCrosswalk`, whose documentation requires genuine
physical-hull and contracted-fractile realization.

The augmented face state and boundary are

```text
A6AugmentedFaceState = C2_col x H_source
partial2_aug(face, source) = (partial2_col face, source).
```

The complete face substitution advances the 180-face coordinate by
`S2_col` and leaves the affine source fibre fixed.  Lean proves, as an
identity of top-level complex linear-map compositions and at every finite
depth,

```text
M_aff o partial2_aug = partial_occ o M_aff_edge.
```

The scope theorem `stationaryHAffineContinuousPromotion_geometric_blind`
shows that this square transports only the independent source branch.  It is
not an independently derived 2,430-edge substitution map and does not close
the physical cross-clock incidence.

### Gate A6b -- first cross-clock incidence (open)

Prove that the radius `0 -> 1` augmented boundary read equals the complete
noncoherent affine cocycle, including the stationary-H source increment.

### Gate A7 -- uniform metric law

**Compiled feasibility result / stop condition.**  The finite incidence
energy is pulled directly from the established occurrence `PiLp 2` norm:

```text
E_A7(phase, face, source)
  = 2 * ||M_aff(partial2_aug(face, source))||^2
  = 2 * ||source||^2 >= 0.
```

The promotion retains its parameter- and depth-independent operator bound
`||M_aff|| <= 1`.  However, this is only nonexpansiveness.  For the actual
horizontal analytic-radius cocycle, Lean proves

```text
E_radius(sigma, tau, r, n + 1) = E_radius(sigma, tau, r, n).
```

At the first radius step (`r = 0`) this common energy is strictly positive,
because the cocycle is outside the coherent K6.1 range and therefore is not
zero.  Consequently no strict depth-independent constant `q < 1` can satisfy
`E(n + 1) <= q * E(n)`, even locally at radius `0 -> 1`.

This triggers mandatory stop condition 5.  Gate A7 can proceed only by
constructing the other allowed branch:

- an exact oriented coboundary identity; or
- a mathematically different estimate acting on a quotient/residual for
  which genuine decay is derived rather than inferred from `||M_aff|| <= 1`.

Finite-dimensional boundedness and Cauchy--Schwarz alone are not sufficient.

### Gate A8 -- radius telescope and closure

**Compiled feasibility reduction / stop condition.**  The discrete collared
boundary is already complex linear, so no integer-to-complex base change is
missing.  The type-correct comparison with the horizontal positive
occurrence cocycle is the composite

```text
augmented face --partial2_aug--> augmented edge
  --M_aff--> occurrence --boundary role--> occurrence --positive CAP--> positive occurrence.
```

The compiled A6/A5 composite is nevertheless source-only.  At every radius
and depth, Lean proves the exact normal form

```text
horizontal cocycle
  = coherent Duhamel coefficient increment
  + oriented stationary-H source coboundary.
```

The coherent K6.1 range and the authenticated stationary-H singleton range
intersect only at zero.  It follows that an exact A6 coboundary witness exists
if and only if

```text
canonicalK63CoefficientDefect(sigma, tau, r + 1)
  = canonicalK63CoefficientDefect(sigma, tau, r).
```

No theorem presently supplies this analytic-radius equality, and it is not
inferred from the geometric commuting square.  Separately, structural
induction proves the finite telescope

```text
sum (horizontal cocycle r), r < N
  = affineOccurrenceDefect N - affineOccurrenceDefect 0.
```

Thus exact telescoping yields an endpoint difference, not zero.  Gate A8 is
stopped until an independent coefficient-increment annihilation theorem, or
an endpoint-vanishing theorem for this exact difference, is proved.  The
asymptotic Stokes closure predicate and terminal RH suffix remain open.

### Gate A9 -- endpoint-vanishing audit

**Compiled exact reduction / stop condition.**  K6.4 and A8 are both
`ℕ`-indexed `atTop` sequences, so no sequential pullback into a real-valued
radius filter is necessary.  Expanding the complete bundled A8 endpoint in
the existing positive occurrence Hilbert carrier gives

```text
endpointDifference N
  = recoveredDuhamelCurrent N
    - positiveThetaSourceOccurrence N
    - radiusZeroAffineDefect.
```

At a native-Xi zero, K6.4 supplies convergence of the first term to the
completed Duhamel interior.  Lean therefore proves the exact equivalence

```text
endpointDifference N -> 0
  iff
positiveThetaSourceOccurrence N
  -> completedDuhamelInterior - radiusZeroAffineDefect.
```

The K6.4 endpoint-collar theorem does not discharge the right-hand side: the
endpoint collar is a disappearing Duhamel component, whereas the affine
theta source is a separate growing-cutoff sequence which K6.4 retains only
projectively on fixed windows.  No full-radius source convergence theorem is
present.  A future source-limit proof must also be followed by a same-current
bridge from this vector endpoint statement to the scalar oriented Stokes
residual.  Gate A9 stops at those two explicit obligations.

## 4. Mandatory stop conditions

Stop without introducing a certificate field if any of the following occurs:

1. the source fibre cannot be derived from the authenticated stationary-H
   occurrence;
2. alternate paths agree only after discarding collar or chirality data;
3. the refinement square requires a parameter-dependent scalar correction;
4. the norm constant depends on the spectral parameters;
5. the all-depth factor is one without an exact telescoping coboundary; or
6. an arbitrary basis or project-specific admission is required; or
7. a Gate-A7 metric cannot be constructed from the finite incidence data
   without an arbitrary basis or parameter-dependent normalization.
8. endpoint-collar decay is used as a substitute for the distinct
   full-radius affine-source limit required by Gate A9.

## 5. Verification protocol

Each bounded subwave receives a focused build, `#check` coverage,
`#print axioms`, and a source-hygiene scan.  The permitted axiom envelope is
`propext`, `Classical.choice`, and `Quot.sound` only.  New files are not
committed until their focused build is green.
