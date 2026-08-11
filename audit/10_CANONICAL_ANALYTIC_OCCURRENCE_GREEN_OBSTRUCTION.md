# Corrected analytic occurrence-Green residual audit

**Scope.** Read-only adversarial audit of
`NativeCanonicalEulerAnalyticOccurrenceGreen.lean`, the generated additive
carrier in `NativeCanonicalEulerTileCarrier.lean`, and the corrected Fold
tangent/three-sector in `NativeCanonicalEulerAnalyticFoldSector.lean`.

**Verdict.** The presently defined
`canonicalFiniteGreenEulerMellinResidual` cannot vanish for every
`(sigma,tau)`.  A concrete reflected pair gives a strict obstruction.  The
current `canonicalOccurrenceDetail` is a positive PF occurrence variance of
the five role values; it is not the finite difference of the corrected Fold
current along hierarchy scale.  It must therefore remain a useful occurrence
diagnostic, but it is **invalid as the universally closing Green detail**.

No implementation file was changed and no frontier, numerical, or large
build job was run for this audit.

**Formal companion.**  The reflected-pair calculation is now written as a
separate audit module in
`EEPRH/Tests/NativeCanonicalEulerAnalyticOccurrenceGreenObstructionAudit.lean`.
It formalizes source/detail/readout reflection, proves the endpoint Mellin
mode nonzero from strict theta-density positivity, derives the exact residual
difference, and concludes that the two reflected residuals cannot both
vanish.  It deliberately does not modify or strengthen the production
occurrence module.

## 1. The definitions under audit

The corrected carrier is the subtype of the unique additive analytic source:

```lean
def CanonicalEulerTileCarrier (sigma tau : ℝ) :=
  { source : EulerCAPCellKind -> Fin 2 -> PhaseScalar //
      SatisfiesCanonicalEulerAnalyticJunction sigma tau source }
```

and every inhabitant is the generated canonical carrier.  See
`NativeCanonicalEulerTileCarrier.lean:45-61`.

Its source coefficients are

\[
M=J(s),\qquad
W=\tfrac14s(s-1),\qquad
N=\tfrac12,\qquad
C=WM,\qquad
B=N+C.
\]

The ten reciprocal source entries are defined in
`NativeCanonicalEulerAnalyticPacket.lean:45-63,86-95`, and their additive
junction legality is defined at lines 97-122.

The occurrence construction places those ten values on ten distinct Hat
children and takes the ordinary PF orthogonal remainder:

```lean
def canonicalOccurrenceDetail (carrier) :=
  mellinOccurrenceDetail 0 (canonicalOccurrenceSeed carrier)
```

See `NativeCanonicalEulerAnalyticOccurrenceGreen.lean:85-113`.  Its
Pythagorean and variance identities are valid and unconditional; see lines
162-203 and 284-321.

The residual is then defined by subtraction:

\[
R(s)=\|D_{\mathrm{occ}}(s)\|^2-
\left((1-m(s)^2)\|\psi(s)\|^2+2\|B(s)\|^2\right),
\]

where

\[
m(s)=\eta^{\sigma-1/2},
\qquad
\psi(s)=\mathsf{pairedMellinHatMode}(\sigma,\tau).
\]

This is exactly
`canonicalFiniteGreenEulerMellinResidual_eq` in
`NativeCanonicalEulerAnalyticOccurrenceGreen.lean:394-405`.  The later
`canonicalFiniteGreenEulerMellin_ledger` at lines 444-457 is an exact ledger,
but it is tautological with respect to closure because `R` was defined as the
difference of its two sides.

## 2. Concrete reflected-pair obstruction

Take the two canonical spectral points

\[
s_0=(0,0),\qquad s_1=(1,0).
\]

### 2.1 Their complete additive sources agree

Critical reflection gives

\[
J(1,0)=J(0,0)
\]

by `pairedMellinIntegral_reflection` in
`NativeCompletedXiEEP.lean:115-124`.  At both points,

\[
W=\tfrac14s(s-1)=0,
\quad C=0,
\quad N=B=\tfrac12.
\]

Consequently the entire ten-entry source field is the same:

\[
(M,W,N,C,B)_{s_0}=(M,W,N,C,B)_{s_1}
  =(J,0,\tfrac12,0,\tfrac12).
\]

It follows definitionally, after the reflection rewrite, that the following
are identical at `s0` and `s1`:

* `canonicalOccurrenceSeed`;
* `canonicalOccurrenceDetail` and its norm;
* `canonicalCarrierMellinMode` and its norm; and
* `canonicalCarrierBoundaryMode` and its norm.

The Mellin-mode reflection theorem is already packaged as
`pairedMellinHatMode_reflection` in
`NativeXiMellinEnergy.lean:194-200`; the boundary reflection theorem is
`nativeXiEEP_reflection` in `NativeCompletedXiEEP.lean:145-154`.

### 2.2 Their hierarchy multipliers do not agree

By `hierarchyMultiplier` in
`NativeCriticalStripDependency.lean:98-102`,

\[
m(s_0)=\eta^{-1/2},\qquad m(s_1)=\eta^{1/2}.
\]

The project proves `1 < etaReal` as `one_lt_etaReal`; it is used directly by
the strict-monotonicity theorem at
`NativeCriticalStripDependency.lean:128-141`.  Therefore

\[
m(s_1)^2-m(s_0)^2=\eta-\eta^{-1}>0.
\]

### 2.3 The residuals have a strictly positive difference

Subtracting the two copies of
`canonicalFiniteGreenEulerMellinResidual_eq` cancels every term except the
hierarchy multiplier term:

\[
R(s_1)-R(s_0)
=\bigl(m(s_1)^2-m(s_0)^2\bigr)\|\psi(s_0)\|^2.
\]

The mode `psi(s0)` is nonzero.  At `tau=0`,
`nativePhaseRotation 0 = 1`, while each direct and reflected factor in
`normalizedThetaMellinDensity` is strictly positive for `scale > 1`:

* the density is defined in `NativeSplitMellinContinuation.lean:57-63`;
* its paired sum and integrability are at lines 616-631; and
* strict positivity of the nonconstant theta remainder is
  `renormalizedArithmeticTheta_pos` in
  `NativeRenormalizedEulerThetaBridge.lean:158-169`.

Hence `pairedMellinIntegral 0 0` has strictly positive real coordinate, so it
is nonzero; faithfulness of the Hilbert realization is
`pairedMellinHatMode_eq_zero_iff` in
`NativeXiMellinEnergy.lean:185-193`.

Thus

\[
R(s_1)-R(s_0)>0.
\]

In particular, `R(s0)` and `R(s1)` cannot both be zero.  This is a concrete
canonical counterexample to universal residual closure.  It uses no Xi zero,
critical-line premise, numerical approximation, or arbitrary current.

The small missing convenience lemma in the current source is the packaged
Lean statement `pairedMellinHatMode 0 0 != 0`; its proof is the direct
positive-integral argument above.  Its absence does not alter the algebraic
obstruction.

## 3. Why the mismatch is structural

`canonicalOccurrenceDetail` depends only on the ten source values.  The
complete additive source is invariant under critical reflection.  Therefore
this detail is reflection invariant.

The target Green defect is not reflection invariant: it contains the oriented
hierarchy factor `m(s)`, which is inverted by reflection.  No identity about
the raw PF variance of a reflection-invariant source can manufacture that
orientation-dependent term.

This is exactly the distinction made by the corrected carrier plan:

* the **base source** gives role values and ordinary occurrence variance;
* the **Fold/scale tangent** gives the change of that source under one oriented
  hierarchy step.

The current residual compares the first object with an energy expression for
the second object.

## 4. Smallest honest replacement

Let

\[
m=\mathsf{hierarchyMultiplier}(\sigma,\tau),\qquad
\psi=\mathsf{canonicalCarrierMellinMode}(P).
\]

The smallest scale detail is the actual finite difference

\[
D_{\mathrm{scale}}=(1-m)\psi.
\]

On the corrected additive Fold carrier this is obtained from

```lean
canonicalAnalyticFoldTangent sigma tau
  ((1 - m) * M) 0 0
```

after applying `phaseRealScale` to type the real coefficient and projecting
its prime/Mellin component.  The corrected tangent constructor and its chain
rule are already proved in
`NativeCanonicalEulerAnalyticFoldSector.lean:44-75,117-144`; its endpoint is
in the proper analytic sector by
`analyticEndpointOf_canonicalAnalyticFoldTangent_mem` at lines 293-324.

At Hilbert level the exact existing definition is

```lean
scalarScaleCollarDetail m psi
```

from `NativeEulerCAPScaleCollarGreenFactorization.lean:55-66`.

Crucially, this positive detail must retain its oriented scale port:

```lean
scalarScaleCollarPort m psi
```

because the exact all-plane identity is

\[
\|\psi\|^2-\|m\psi\|^2
=\|D_{\mathrm{scale}}\|^2
 +\Phi_{\mathrm{scale}},
\qquad
\Phi_{\mathrm{scale}}
=2m(1-m)\|\psi\|^2.
\]

This is already proved as
`signedGreenFlux_scalarScaleCollarPort` and
`scalarScaleCollarGreenIdentity` in
`NativeEulerCAPScaleCollarGreenFactorization.lean:68-99`.

It would be incorrect to demand

\[
\|D_{\mathrm{scale}}\|^2=(1-m^2)\|\psi\|^2
\]

on the whole parameter plane.  The right side changes sign; the signed port
is the exact term that a positive square cannot absorb.

### 4.1 The additive exterior boundary must also come from a tangent

The corrected Fold sector proves

\[
\delta C=M\,\delta W+W\,\delta M,
\qquad
\delta B=\delta N+\delta C,
\qquad
\delta\Phi=\delta B-\delta C=\delta N.
\]

See `NativeCanonicalEulerAnalyticFoldSector.lean:44-75,146-220`.
Therefore the boundary term should be the signed flux of
`tangentOuterBoundaryPort` applied to an explicitly selected legal additive
Fold tangent, using `outerCAPNormalFlux_eq` in
`NativeEulerCAPAugmentedSignedGreen.lean:50-107,135-161`.

If the intended source-return direction is required to reproduce exactly the
old `2 * ||B||^2` term, the minimal legal tangent is

```lean
canonicalAnalyticFoldTangent sigma tau 0 0 B
```

because its collar variation is zero and its boundary and normal traces are
both `B`.  This makes its exterior signed flux exactly
`2 * ||traceMode B||^2` and makes the source-facing flux its negative.

That source-return direction is deterministic from the corrected carrier,
but it is not currently named or justified as the chosen physical tangent.
If instead one chooses the natural radial source variation `(deltaM,deltaW,
deltaN)=(M,0,N)`, then `deltaC=C`, `deltaB=B`, and the normal trace is `N`, so
the actual boundary flux is the cross term `2 Re <B,N>`, not `2 ||B||^2`.
The implementation must select and state the primitive direction before it
states the Green ledger; it must not hard-code the desired norm term first.

The smallest corrected one-cell ledger therefore consists of:

1. the scale-tangent detail `D_scale`;
2. its signed scale port;
3. the signed exterior port of the chosen corrected additive Fold tangent;
4. the visible transported Mellin mode `m psi`; and
5. the ordinary PF occurrence variance retained separately as a diagnostic,
   not identified with the entire scale defect.

## 5. Search for an existing exact theorem

No existing module supplies this exact construction on the corrected additive
carrier.

A repository-wide search for any of

* `canonicalEulerAnalyticSource`;
* `NativeCanonicalEulerAnalyticPacket`;
* `canonicalAnalyticFoldTangent`; or
* `canonicalOccurrenceDetail`

finds the corrected carrier only in:

* `NativeCanonicalEulerAnalyticPacket.lean`;
* `NativeCanonicalEulerTileCarrier.lean`;
* `NativeCanonicalEulerAnalyticFoldSector.lean`;
* `NativeCanonicalEulerAPStokesExecution.lean`; and
* `NativeCanonicalEulerAnalyticOccurrenceGreen.lean`.

`NativeCanonicalEulerAPStokesExecution.lean` proves an AP cellular-degree
obstruction, not a Green detail or scale-port theorem.

The following older results are reusable generic mechanics, but none is an
instantiation on the corrected additive carrier:

| Existing theorem/object | Exact location | Audit classification |
|---|---|---|
| `scalarScaleCollarDetail`, `scalarScaleCollarPort`, `scalarScaleCollarGreenIdentity` | `NativeEulerCAPScaleCollarGreenFactorization.lean:55-99` | Correct generic scale ledger; instantiate on corrected Mellin mode |
| `finiteEulerAuthenticatedScaleCollarGreenIdentity` | same file, lines 131-165 | Old finite authenticated carrier |
| `gradedGreenDetail`, `gradedGreenPort`, `gradedGreen_oneCellIdentity` | `NativeEulerCAPGradedGreenColligation.lean:57-126` | Degree-two/old-carrier specialization |
| `variationAt`, `outerCAPNormalFlux_eq`, `tangentOuterBoundaryPort` | `NativeEulerCAPAugmentedSignedGreen.lean:50-107,135-161` | Correct generic tangent boundary mechanics |
| `multiplicativeEulerBoundaryTangent` and its trace/flux theorems | same file, lines 315-424 | Old multiplicative law `B=O*C`; not compatible with corrected additive law `B=N+C` |
| `primitiveBalancedGreenDetail` and its provenance | `NativeEulerCAPPrimitiveBalancedGreenRouting.lean:46-124` | Derived from the old multiplicative boundary tangent |
| `authenticatedOccurrenceDetail` | `NativeEulerCAPAuthenticatedOccurrenceHilbert.lean:280-340` | Ordinary occurrence conditional-expectation detail; contains no hierarchy orientation |

Thus there is no forgotten theorem that proves the current residual zero on
the corrected additive carrier.  There are, however, all the generic pieces
needed to state the corrected signed ledger without inventing another metric.

## 6. Required formal follow-up

The bounded next implementation should prove, in order:

1. reflection equality of the complete canonical additive source;
2. `pairedMellinHatMode 0 0 != 0` by positivity of the paired integral;
3. the exact reflected residual-difference formula;
4. non-universal closure of the current residual;
5. Fold-tangent provenance of `scalarScaleCollarDetail m psi`;
6. the selected additive exterior tangent and its exact signed flux; and
7. the corrected finite signed Green ledger.

Only after that ledger is explicit should the project test whether its
external ports telescope or factor through the Xi boundary.  The current
`canonicalFiniteGreenEulerMellinResidual` should not be used as a Wave-D exit
criterion asserting universal zero.
