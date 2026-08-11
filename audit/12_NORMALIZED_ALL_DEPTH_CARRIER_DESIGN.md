# Normalized all-depth decoder and Fold-legal canonical carrier

## Scope and verdict

This is a source-level mathematical design audit.  It proposes no production
edit and reports no compilation result.

**Verdict.**  The current canonical carrier already contains all geometric
data needed for an all-depth semantic decoder.  The missing ingredient is a
depth-dependent trivialization of the two reciprocal scale channels:

\[
  N_d(u_+,u_-)
    = (\eta_-^d u_+,\eta_+^d u_-),
  \qquad
  \eta_+={3+\sqrt5\over2},\quad
  \eta_-={3-\sqrt5\over2},\quad
  \eta_+\eta_-=1.
\]

If `D` is `closedCAPCoordinatesToReciprocal` and `R` is
`refineClosedCoordinates`, then the exact one-step law is

\[
  D(Rx)=(\eta_+D(x)_0,\eta_-D(x)_1).
\]

Consequently `N (d+1) (D (R x)) = N d (D x)`.  Applying this to every role of
`completedCurrent carrier` gives the root source at every depth, hence the
existing corrected nonlinear laws

\[
  c=a p,\qquad b=o+c
\]

hold at every depth after normalized decoding.

The raw decoder does **not** preserve those laws.  This is structural, not a
missing simplification: multiplication squares the scale weight, while the
current refinement gives the collar only one copy of that weight; addition
also attempts to add the contracting pole/collar channel to the expanding
boundary channel.  Two polarization channels diagonalize the linear CAP
substitution, but they are not closed under nonlinear Fold.  Either normalize
to degree zero (the minimal correction recommended here), or introduce a
genuine tensor/role grading.  Merely retaining the two raw polarizations does
not fix the problem.

No zero condition, Green identity, positivity, spectral admission,
critical-line statement, or RH claim enters this design.

## 1. Exact source surface audited

The relevant current facts are:

1. `NativeEulerCAPTileFirst.lean:126-154` defines the occurrence-derived
   coordinate substitution

   ```lean
   def refineClosedCoordinates
       (coordinates : Fin 2 -> AP.XiCoeff R) :
       Fin 2 -> AP.XiCoeff R :=
     ![
       (3 - AP.xi) * coordinates 0 + coordinates 1,
       (2 * AP.xi) * coordinates 0 + AP.xi * coordinates 1
     ]
   ```

   and proves that it is exactly concrete CAP face-current refinement.
   `NativeEulerCAPTileFirst.lean:327-352` lifts this role by role, while
   `NativeEulerCAPTileFirst.lean:496-530` makes it the coherence law of
   `CompletedClosedEulerCAPCurrent`.

2. `NativeCanonicalEulerCAPCoordinates.lean:65-90` defines the encoder and
   decoder.  `closedCAPCoordinatesToReciprocal_roundtrip` at lines 92-133 is
   only the root chart left-inverse theorem.  This lightweight namespace does
   not currently state a decoder/refinement intertwining theorem.

3. `NativeCanonicalEulerAnalyticPacket.lean:76-115` puts prime, Archimedean,
   pole, and collar in reciprocal channel `1`, and the outer boundary in
   channel `0`.  Its corrected all-strip equations are precisely

   ```lean
   source collarCell 1 =
     source archimedeanCell 1 * source primeCell 1

   source boundaryCell 0 =
     source poleCell 1 + source collarCell 1
   ```

   together with the three authenticated primitive values and the five typed
   zero slots.  The source is legal and unique at lines 117-179.

4. `NativeCanonicalEulerAnalyticPacket.lean:183-213` completes the encoded
   root by authenticated CAP refinement, but proves semantic decoding and
   Fold legality only at depth zero.

5. `NativeCanonicalEulerTileCarrier.lean:83-161` packages the same completed
   current and proves exact closed-coordinate provenance at every depth.
   Its semantic readouts remain root-only at lines 172-217.  The provenance
   record at lines 219-263 therefore contains an all-depth **coordinate**
   field, but no all-depth decoded-source or Fold-legality field.

6. There is a useful precedent, but not a theorem about the present canonical
   packet.  `NativeIntrinsicEulerCAPCurrent.lean:132-139` defines the same
   diagonal reciprocal refinement, and lines 285-307 prove encoder/refinement
   commutation and decoded diagonal scaling for an **encoded** reciprocal
   pair.  `NativePrimitiveEulerCAPIntertwining.lean:127-160` proves the exact
   expanding-times-contracting cancellation used by the channel-1
   normalizer.  `NativeEulerCAPInterRoleJunction.lean:339-446` then normalizes
   both channels of the older finite junction, proves successor invariance,
   proves equality back to its root source, and only then derives all-depth
   junction legality.  Finally,
   `NativeEulerCAPAuthenticatedRoleOccurrenceRouting.lean:106-131` recovers
   that older nonlinear source.  Its boundary Fold is multiplicative, whereas
   the present corrected analytic boundary is additive.  It also reaches the
   result through `NativeIntrinsicEulerCAPCurrent`, which the lightweight
   canonical coordinate module deliberately does not import.  The formula is
   a valid proof pattern, not an available closure of the present gap.

Two notions of legality must remain separate:

- every layer is a legal closed CAP face current by `TileFirst` coherence;
- a decoded five-role scalar packet is Fold-legal only if it satisfies
  `SatisfiesCanonicalEulerAnalyticJunction`.

Normalization changes only the second readout.  It does not replace or
modify any face current, occurrence table, or refinement proof.

## 2. Diagonalization of the current decoder

Write an arbitrary closed-coordinate pair as

\[
  x_0=A+B\xi,\qquad x_1=C+E\xi,
\]

over `PhaseScalar`, with `\xi^2=\xi-1`.  The current decoder first reads

\[
  s=A,\qquad f=\operatorname{re}(-\xi x_0+x_1)=B+C,
\]

and returns

\[
  D(x)=(f+\eta_+s,\ f+\eta_-s).
\]

Applying the displayed `refineClosedCoordinates` matrix gives

\[
\begin{aligned}
  A' &= 3A+B+C=3A+f,\\
  B' &= 2B-A+E,\\
  C' &= -2B-E,\\
  E' &= 2A+2B+C+E,
\end{aligned}
\]

so the decoder's companion pair transforms by

\[
  (f,s)\longmapsto(f',s')=(-A,\ 3A+f).
\]

Both Hat roots satisfy `z^2 - 3*z + 1 = 0`.  Therefore

\[
\begin{aligned}
  f'+\eta_+s'
    &= -A+\eta_+(3A+f)
     = \eta_+(f+\eta_+A),\\
  f'+\eta_-s'
    &= -A+\eta_-(3A+f)
     = \eta_-(f+\eta_-A).
\end{aligned}
\]

This calculation yields a fact stronger than the older intrinsic theorem:
the intertwining law holds for **every** ambient closed-coordinate pair, not
only for a pair first produced by `reciprocalToClosedCAPCoordinates`.  The
decoder is not injective on the full four-coordinate ambient space, but its
kernel is refinement-invariant.  Root recovery still uses the existing
roundtrip theorem because the canonical seed lies in the encoded image.

### Proposed coordinate-level declarations

These belong in `NativeCanonicalEulerCAPCoordinates` (or in a new lightweight
module importing it), not in an older intrinsic-current namespace.

```lean
/-- The two diagonal reciprocal refinement multipliers. -/
def canonicalReciprocalRefinement
    (value : Fin 2 -> PhaseScalar) : Fin 2 -> PhaseScalar :=
  ![
    phaseRealScale etaReal * value 0,
    phaseRealScale etaConjReal * value 1
  ]

/-- The conjugate root satisfies the same Hat polynomial. -/
theorem etaConjReal_relation :
    etaConjReal ^ 2 - 3 * etaConjReal + 1 = 0 := by
  -- unfold etaConjReal; use (Real.sqrt 5)^2 = 5
  ...

/-- Global decoder/refinement intertwining, with no encoded-image premise. -/
theorem closedCAPCoordinatesToReciprocal_refine
    (closed : Fin 2 -> AP.XiCoeff PhaseScalar) :
    closedCAPCoordinatesToReciprocal
        (refineClosedCoordinates closed) =
      canonicalReciprocalRefinement
        (closedCAPCoordinatesToReciprocal closed) := by
  -- fin_cases channel; simp [definitions, QuadraticAlgebra.re_mul];
  -- use etaReal_relation / etaConjReal_relation; ring
  ...
```

This proof needs only the displayed substitution, the quadratic-algebra
multiplication formula, and the two Hat-root polynomial identities.  It does
not need the encoder, an analytic source, or a completed current.

## 3. Exact channel and role weights

Put `lambda = etaReal` and `mu = etaConjReal`.  Then
`lambda * mu = 1`, `lambda ≠ mu`, `lambda > 1`, and `0 < mu < 1`.
Iterating the preceding theorem gives

\[
  D(R^d x)_0=\lambda^dD(x)_0,
  \qquad
  D(R^d x)_1=\mu^dD(x)_1.
\]

For the canonical root packet, abbreviate

\[
  P=M(\sigma,\tau),\quad
  A=W(\sigma,\tau),\quad
  O=N=\tfrac12,\quad
  C=AP,\quad
  B=O+C.
\]

The exact raw and normalized weights are:

| role | selected slot | root value | raw depth-`d` value | normalization multiplier | normalized value |
|---|---:|---:|---:|---:|---:|
| prime | channel 1 | `P` | `mu^d P` | `lambda^d` | `P` |
| Archimedean | channel 1 | `A` | `mu^d A` | `lambda^d` | `A` |
| pole/neutral | channel 1 | `O` | `mu^d O` | `lambda^d` | `O` |
| collar | channel 1 | `C = A*P` | `mu^d C` | `lambda^d` | `C` |
| boundary | channel 0 | `B = O+C` | `lambda^d B` | `mu^d` | `B` |

All five unused typed slots remain zero under raw refinement and under
normalization.  In Lean, the coefficients are the embedded phase values
`phaseRealScale (etaReal ^ d)` and
`phaseRealScale (etaConjReal ^ d)`.  The table suppresses that embedding only
for readability.

The normalization weights are forced by channel scale, not by spectral
parameter or role.  Their cancellation is exact because

\[
  \operatorname{phaseRealScale}(\lambda^d)
  \operatorname{phaseRealScale}(\mu^d)=1.
\]

### Proposed all-depth definitions and linear theorems

```lean
/-- Raw semantic decoder of one concrete closed-coordinate pair. -/
def rawClosedCAPDecoder
    (closed : Fin 2 -> AP.XiCoeff PhaseScalar) :
    Fin 2 -> PhaseScalar :=
  closedCAPCoordinatesToReciprocal closed

/-- Opposite-root trivialization of the two reciprocal channels. -/
def normalizedClosedCAPDecoder
    (depth : Nat)
    (closed : Fin 2 -> AP.XiCoeff PhaseScalar) :
    Fin 2 -> PhaseScalar :=
  ![
    phaseRealScale (etaConjReal ^ depth) *
      closedCAPCoordinatesToReciprocal closed 0,
    phaseRealScale (etaReal ^ depth) *
      closedCAPCoordinatesToReciprocal closed 1
  ]

/-- Normalize-after-refine equals normalize at the preceding depth. -/
theorem normalizedClosedCAPDecoder_refine
    (depth : Nat)
    (closed : Fin 2 -> AP.XiCoeff PhaseScalar) :
    normalizedClosedCAPDecoder (depth + 1)
        (refineClosedCoordinates closed) =
      normalizedClosedCAPDecoder depth closed := by
  ...

/-- Iterated raw scale formula. -/
theorem closedCAPCoordinatesToReciprocal_refine_iterate
    (depth : Nat)
    (closed : Fin 2 -> AP.XiCoeff PhaseScalar) :
    closedCAPCoordinatesToReciprocal
        ((refineClosedCoordinates^[depth]) closed) =
      ![
        phaseRealScale (etaReal ^ depth) *
          closedCAPCoordinatesToReciprocal closed 0,
        phaseRealScale (etaConjReal ^ depth) *
          closedCAPCoordinatesToReciprocal closed 1
      ] := by
  ...

/-- Iterated normalized decoder is the root decoder. -/
theorem normalizedClosedCAPDecoder_refine_iterate
    (depth : Nat)
    (closed : Fin 2 -> AP.XiCoeff PhaseScalar) :
    normalizedClosedCAPDecoder depth
        ((refineClosedCoordinates^[depth]) closed) =
      closedCAPCoordinatesToReciprocal closed := by
  ...
```

`normalizedClosedCAPDecoder_refine` is global.  The last theorem does not say
that arbitrary ambient coordinates can be reconstructed from their decoded
pair; it says only that the decoded quotient is constant in the normalized
trivialization.

## 4. The naive decoder is not Fold-legal

Define the raw role source at depth `d` by decoding the actual carrier layer
without the inverse scale:

```lean
def rawDecodedSourceAt
    {sigma tau : Real}
    (carrier : CanonicalEulerTileCarrier sigma tau)
    (depth : Nat) :
    EulerCAPCellKind -> Fin 2 -> PhaseScalar :=
  fun kind =>
    closedCAPCoordinatesToReciprocal
      (((completedCurrent carrier).coordinateLayer depth).coordinate kind)
```

The raw source has the exact table in section 3.  Substitution into the two
nonlinear rows gives the following defects.

### 4.1 Collar product

At depth `d`,

\[
\begin{aligned}
 C_d-A_dP_d
   &=\mu^d C-(\mu^dA)(\mu^dP)\\
   &=(\mu^d-\mu^{2d})C.
\end{aligned}
\]

Thus the raw collar equation is not homogeneous.  At depth one it would
require `mu*C = mu^2*C`.  Since `mu` is nonzero and not one, this is false
whenever the canonical collar value is nonzero.

A useful explicit negative theorem is:

```lean
theorem rawDecodedSourceAt_one_collar_not_fold
    {sigma tau : Real}
    (carrier : CanonicalEulerTileCarrier sigma tau)
    (hcollar : analyticEulerCollarSource sigma tau ≠ 0) :
    rawDecodedSourceAt carrier 1 collarCell 1 ≠
      rawDecodedSourceAt carrier 1 archimedeanCell 1 *
        rawDecodedSourceAt carrier 1 primeCell 1 := by
  ...
```

This conditional counterexample is stronger and cleaner than selecting a
spectral point whose Mellin integral then needs a separate nonvanishing
proof.  It shows exactly why no unconditional raw all-depth Fold theorem can
follow from the present scale law.

### 4.2 Additive boundary

At depth `d`,

\[
\begin{aligned}
 B_d-(O_d+C_d)
   &=\lambda^d B-\mu^d(O+C)\\
   &=(\lambda^d-\mu^d)B.
\end{aligned}
\]

The problem is now cross-polarization rather than multiplication: addition
is homogeneous only between terms of the same scale degree.

There is an unconditional concrete counterexample inside the current
analytic packet.  At `(sigma,tau)=(0,0)`, the pole-product weight is zero, so
`C=0` and `B=O=analyticEulerNeutralSource`.  The latter is proved nonzero in
`NativeCanonicalEulerAnalyticPacket.lean:242-249`.  At depth one the proposed
raw boundary equation is

\[
  \lambda O=\mu O,
\]

which contradicts `lambda ≠ mu` and `O ≠ 0` in the native phase field.

The direct theorem signatures should be:

```lean
theorem rawDecodedCanonicalSourceAt_one_boundary_failure :
    rawDecodedSourceAt (canonicalCarrier 0 0) 1 boundaryCell 0 ≠
      rawDecodedSourceAt (canonicalCarrier 0 0) 1 poleCell 1 +
        rawDecodedSourceAt (canonicalCarrier 0 0) 1 collarCell 1 := by
  ...

theorem rawDecodedCanonicalSourceAt_one_not_legal :
    ¬ SatisfiesCanonicalEulerAnalyticJunction 0 0
      (rawDecodedSourceAt (canonicalCarrier 0 0) 1) := by
  ...
```

The second theorem can already be contradicted by the authenticated pole row
(`mu*O ≠ O`); the first theorem should nevertheless be retained because it
records the corrected boundary-sum obstruction itself.

### 4.3 Complete raw defect profile

For reference, the five nontrivial raw defects are

\[
\begin{array}{c|c}
\text{row}&\text{depth-}d\text{ defect}\\ \hline
\text{prime authentication}&(\mu^d-1)P\\
\text{Archimedean authentication}&(\mu^d-1)A\\
\text{pole authentication}&(\mu^d-1)O\\
\text{collar Fold}&(\mu^d-\mu^{2d})C\\
\text{boundary sum}&(\lambda^d-\mu^d)B.
\end{array}
\]

Therefore a raw decoded layer generally fails even the primitive source
calibration, in addition to the two nonlinear rows.  CAP cellular closedness
is unaffected; these are failures only of the semantic junction predicate.

## 5. Fold-legal normalized carrier

The corrected all-depth semantic source should be a derived projection of
the existing carrier, not a replacement current and not a second freely
supplied packet.

```lean
def normalizedSourceAt
    {sigma tau : Real}
    (carrier : CanonicalEulerTileCarrier sigma tau)
    (depth : Nat) :
    EulerCAPCellKind -> Fin 2 -> PhaseScalar :=
  fun kind =>
    normalizedClosedCAPDecoder depth
      (((completedCurrent carrier).coordinateLayer depth).coordinate kind)

/-- Exact all-depth recovery of the unique carrier source. -/
@[simp]
theorem normalizedSourceAt_eq_rootSource
    {sigma tau : Real}
    (carrier : CanonicalEulerTileCarrier sigma tau)
    (depth : Nat) :
    normalizedSourceAt carrier depth = rootSource carrier := by
  ...

/-- The corrected nonlinear packet is legal at every CAP depth. -/
theorem normalizedSourceAt_legal
    {sigma tau : Real}
    (carrier : CanonicalEulerTileCarrier sigma tau)
    (depth : Nat) :
    SatisfiesCanonicalEulerAnalyticJunction sigma tau
      (normalizedSourceAt carrier depth) := by
  rw [normalizedSourceAt_eq_rootSource]
  exact rootSource_legal carrier

/-- All-depth normalized boundary readout. -/
@[simp]
theorem normalizedSourceAt_boundary
    {sigma tau : Real}
    (carrier : CanonicalEulerTileCarrier sigma tau)
    (depth : Nat) :
    normalizedSourceAt carrier depth boundaryCell 0 =
      nativeXiEEP sigma tau := by
  ...

/-- All-depth normalized Mellin readout. -/
@[simp]
theorem normalizedSourceAt_mellin
    {sigma tau : Real}
    (carrier : CanonicalEulerTileCarrier sigma tau)
    (depth : Nat) :
    normalizedSourceAt carrier depth primeCell 1 =
      pairedMellinIntegral sigma tau := by
  ...
```

The recovery proof has two short routes:

1. use `completedCurrent_coordinateLayer`, the iterated normalized decoder
   theorem, and `closedCAPCoordinatesToReciprocal_roundtrip`; or
2. use `completedCurrent.refine_coherent`, prove normalized readout constant
   from depth `d+1` to `d`, and induct to `completedCurrent_root_decode`.

The first route exposes the full coordinate provenance and is preferable in
the carrier-facing theorem.  The second is a useful generic lemma for any
`CompletedClosedEulerCAPCurrent` whose root need not be in the encoder image.

### Certificate rather than duplicate carrier

`CanonicalEulerTileCarrier` is a singleton-valued legal-root subtype, and its
`completedCurrent` is already forced from that source.  Defining a second
carrier subtype would duplicate no data and risk another source/carrier seam.
If one bundled endpoint is desired, add a proposition-valued certificate:

```lean
structure HasNormalizedAllDepthCarrier
    {sigma tau : Real}
    (carrier : CanonicalEulerTileCarrier sigma tau) : Prop where
  decodeRoot :
    forall depth,
      normalizedSourceAt carrier depth = rootSource carrier
  foldLegal :
    forall depth,
      SatisfiesCanonicalEulerAnalyticJunction sigma tau
        (normalizedSourceAt carrier depth)
  boundaryRead :
    forall depth,
      normalizedSourceAt carrier depth boundaryCell 0 =
        nativeXiEEP sigma tau
  mellinRead :
    forall depth,
      normalizedSourceAt carrier depth primeCell 1 =
        pairedMellinIntegral sigma tau

theorem normalizedAllDepthCarrier
    {sigma tau : Real}
    (carrier : CanonicalEulerTileCarrier sigma tau) :
    HasNormalizedAllDepthCarrier carrier := by
  ...
```

This certificate extends `HasTileNativeSourceProvenance` without changing
the actual current.  A new module such as
`NativeCanonicalEulerNormalizedTileCarrier.lean` can import
`NativeCanonicalEulerTileCarrier` and keep the root module acyclic.

## 6. Are the two polarization channels enough?

### 6.1 Enough for linear refinement and normalized semantics

Yes.  They are exactly the two eigenchannels of the companion substitution.
The opposite-root factors give a canonical inverse trivialization.  For the
current scalar junction, all Fold inputs and outputs are selected typed
slots, so after normalization every selected value is literally its root
value.  No third channel is needed to prove
`normalizedSourceAt_legal`.

This is the recommended meaning of “Fold-legal at every depth”: geometry
refines in its native two-channel carrier, while semantic comparison uses the
canonical normalized trivialization.

### 6.2 Not enough for a raw refinement-equivariant product

No.  Give the expanding and contracting eigenvectors degrees `+1` and `-1`,
so refinement weights are `lambda` and `lambda^-1`.  A nonzero equivariant
bilinear product must add degrees.  The possible products of the two existing
weights are

\[
  \lambda^2,\qquad \lambda\mu=1,\qquad \mu^2,
\]

none of which is `lambda` or `mu`.  Equivalently, the set of degrees
`{+1,-1}` is not closed under addition.  In particular the current collar
placement asks for

\[
  (-1)+(-1)=-1,
\]

which is impossible for a nonzero product.  No reassignment using only
`+1` and `-1` can solve `grade(c)=grade(a)+grade(p)`, because the right side
is always `-2`, `0`, or `2` while the left side must be `-1` or `1`.

This provides the abstract impossibility statement behind the concrete
collar counterexample:

```lean
/- Intended algebraic statement, after defining the two-dimensional
   reciprocal representation and an intertwining bilinear map. -/
theorem no_nonzero_two_polarization_fold
    (mul : Reciprocal2 -> Reciprocal2 -> Reciprocal2)
    (hbilinear : IsBilinearMap ... mul)
    (hequivariant :
      forall x y,
        canonicalReciprocalRefinement (mul x y) =
          mul (canonicalReciprocalRefinement x)
              (canonicalReciprocalRefinement y)) :
    mul = 0 := by
  ...
```

This theorem is optional for the minimal implementation; the explicit raw
collar failure is the required regression test.

### 6.3 What an additional grading would require

A raw Fold-equivariant carrier must include tensor degrees.  A robust model is
a `Z`-graded family `V_n` on which one refinement acts by `lambda^n`, with

\[
  V_i\cdot V_j\subseteq V_{i+j}
\]

and addition allowed only inside a common degree.  For this one fixed syntax,
one could add only the needed degrees, for example:

- keep prime and Archimedean at degree `-1`;
- put the collar at degree `-2`;
- put pole and boundary at degree `-2` so that `b=o+c` is homogeneous.

But a degree `-2` sector is not a third eigenvector of the current
two-dimensional CAP coordinate substitution.  It must be constructed as a
tensor-square/external graded carrier and supplied with new occurrence and
closedness theorems.  Alternatively, put the two multiplicative inputs in
degrees `+1` and `-1`, and put collar, pole, and boundary in a new degree-zero
sector.  That is still an enlarged carrier, not a reinterpretation of the
current two channels.

For arbitrary role-dependent correction exponents, let the current raw
geometric degrees be

\[
  e_P=e_A=e_O=e_C=-1,\qquad e_B=+1,
\]

and multiply role `r` at depth `d` by `lambda^(q_r d)`.  The net degrees
`n_r=e_r+q_r` must satisfy

\[
  n_C=n_A+n_P,\qquad n_B=n_O=n_C.
\]

The complete solution is

\[
\begin{aligned}
 n_P&=u,& q_P&=u+1,\\
 n_A&=v,& q_A&=v+1,\\
 n_C=n_O=n_B&=u+v,
   &q_C=q_O&=u+v+1,\\
 &&q_B&=u+v-1.
\end{aligned}
\]

If the correction may depend only on channel, then prime, Archimedean, pole,
and collar all have one common net degree `t`, while boundary has degree `s`.
The collar forces `t=2t`, hence `t=0`; the boundary sum forces `s=t=0`.
Therefore the unique channel-only solution is

\[
  q_{\text{channel 1}}=+1,\qquad
  q_{\text{channel 0}}=-1,
\]

which is exactly the normalized decoder above.  This uniqueness is a strong
reason to prefer normalization over an ad hoc role-specific rescaling.

## 7. Recommended implementation order and acceptance tests

No implementation was performed in this audit.  If production work is
authorized later, the smallest non-circular route is:

1. In the lightweight canonical coordinate layer, prove the conjugate-root
   polynomial and the global decoder/refinement intertwiner.
2. Define the opposite-root normalized decoder and prove its one-step and
   iterated invariance on arbitrary closed coordinates.
3. In a carrier-facing module, define `rawDecodedSourceAt` and
   `normalizedSourceAt` from `completedCurrent`; accept no independent source
   argument.
4. Prove `normalizedSourceAt_eq_rootSource` from coordinate provenance and
   the existing root roundtrip.
5. Derive all-depth typed Fold legality, boundary, and Mellin readouts by
   rewriting to `rootSource`.
6. Add the explicit depth-one raw boundary counterexample at `(0,0)` and the
   conditional nonzero-collar counterexample.
7. Optionally package these theorems in
   `HasNormalizedAllDepthCarrier`; do not introduce a second completed
   current.

Acceptance tests should check all of the following:

- the normalized decoder is invariant for an arbitrary ambient coordinate
  pair, not merely for an encoded seed;
- root roundtrip is used only for source recovery;
- normalized readout is exactly `rootSource`, role by role and channel by
  channel, at every natural depth;
- `SatisfiesCanonicalEulerAnalyticJunction` holds at every depth after
  normalization;
- raw collar and raw boundary defect formulas reduce to the scale mismatches
  displayed above;
- the `(0,0)`, depth-one raw boundary theorem is negative and unconditional;
- concrete CAP layer/refinement equalities are unchanged;
- no theorem mentions an Euler zero, critical-line premise, positivity,
  Green/Euler--Mellin identification, determinant, or RH.

## Final design conclusion

An all-depth Fold-legal corrected carrier is available without changing the
current geometry: keep `CanonicalEulerTileCarrier` and its completed native
CAP current, then add the unique channel-only opposite-root normalization to
its semantic decoder.  That normalized decoder recovers the unique root
packet at every depth and therefore preserves both the nonlinear collar
product and the additive completed boundary exactly.

The naive raw decoder cannot do this.  Its collar has degree `-1` while the
product of its two inputs has degree `-2`, and its boundary has degree `+1`
while both summands have degree `-1`.  Two raw polarizations do not close
under Fold.  A genuinely raw equivariant Fold would require an enlarged
graded/tensor carrier; normalization is the minimal and mathematically forced
repair for the existing two-channel canonical carrier.
