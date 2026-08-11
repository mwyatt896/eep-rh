# Updated unconditional-RH plan: reuse the proved Green machinery on the corrected carrier

**Status:** superseded as execution order by `EEP_UNCONDITIONAL_RH_PHYSICAL_COLLARED_GREEN_PLAN.md`; retained as the algebraic reuse baseline
**Date:** 9 August 2026  
**Authority:** current Lean source overrides older roadmap labels and diagrams

## 1. Executive answer

The project does **not** need another Green theory, another Mellin
construction, another Xi construction, or another spectral reduction.

Earlier waves already proved three complementary finite mechanisms:

1. the source-addressed conditional-Fold fibre has an exact positive
   Hermitian Green/Pythagorean metric;
2. the mixed arithmetic/scale product complex has an exact mapping-cone
   boundary law and telescoping hierarchy memory; and
3. the corrected normalized tile-native carrier puts Mellin, Xi, Fold scale,
   collar, boundary return, and refinement on one current.

The remaining task is to form their **typed composition**.  The old positive
projection was block diagonal in arithmetic role, while the corrected Green
boundary compares two different roles: the scale/collar occurrence and the
boundary-return occurrence.  Consequently the old positive energy becomes
zero on the normalized occurrence lift and cannot measure the corrected
cross-role flux.

The exact new finite object is therefore the off-diagonal role/scale
differential

\[
  \partial_{rs,N} :
  \mathcal H_{\mathrm{corrected},N}
  \longrightarrow
  \mathcal H_{\mathrm{role/scale},N},
\]

obtained by combining the already proved phase-5 signed incidence row with
the already proved conditional-Fold Hilbert metric.  Its positive bulk energy
is

\[
  Q_{rs,N}(s)=\|\partial_{rs,N}J_N(s)\|^2\ge 0.
\]

The one genuinely new identity to prove is

\[
  D(s)=Q_{rs,N}(s)+E_{\Xi,N}(s)
       +\Phi_{N+1}(s)-\Phi_N(s),
\]

where

\[
  D(s)=2m(s)(1-m(s))\|C_s\|^2-2\|B_s\|^2.
\]

Here `E_Xi,N` contains only the exposed completed-Xi seam and cutoff tails.
At a native Xi zero those errors tend to zero.  Telescoping then gives
`D(s) >= 0`.  Since `B_s = 0`, `m(s) > 0`, and `C_s != 0`, this implies
`m(s) <= 1`, hence `Re(s) <= 1/2`; reflection gives equality.  The existing
terminal theorem then yields Mathlib's `RiemannHypothesis`.

![High-level comparison: the corrected Green strategy](visuals/updated_green_reuse_plan/01_high_level_what_changed.png)

## 2. What was already proved, and why it did not yet close this route

| Existing construction | Closed result | Why it is not yet the final theorem | Reuse action |
|---|---|---|---|
| Conditional-Fold Green fibre | Exact Hermitian Pythagorean identity and nonnegative conditional Green energy | It measures variation inside one role/parent block | Reuse its metric after applying the new role/scale differential |
| Mixed cross-role scale interval | `mixedTotalBoundaryDefect_zero` and exact hierarchy-memory boundary | This is the linear `d^2=0` mapping-cone identity; the canonical local seam closes iff centered | Reuse its differential and telescoping, not its closure predicate |
| Earlier finite Euler--Mellin Green bridge | Exact boundary-corrected ledger | Its load-bearing identification is the premise `HasFiniteConditionalGreenEulerMellinIdentification`, equivalent to the old role-separated energy match | Discharge that interface by the new corrected-carrier finite identity; do not assume it |
| Same-current theta router | Positive occurrence ledger and exterior Xi port | The completed positive Euler/Mellin identity remains an explicit predicate | Reuse the source and boundary traces only |
| Corrected same-current Fold Green | Exact scale tangent, signed Green flux, Mellin read, and Xi boundary on one carrier | Signed identity alone has no positivity conclusion | Supply positivity through the combined off-diagonal differential |
| Phase-5 coloured AP seam | Exact `+X` scale and `-X` return occurrences, stable algebraic refinement, and corrected mismatch readout | Opposite arrows cancel linearly but carry different role/scale currents | Use the signed row as the off-diagonal incidence row |
| Ordinary normalized occurrence lift | Exact parent recovery | Its block-diagonal detail is identically zero | Retain it as the base current, but replace the measuring projection |
| Coloured-Green selection suffix | Nonnegative corrected flux at every Xi zero implies critical line and Mathlib RH | Its finite approximation constructor is not inhabited | This is the already complete terminal suffix |

The remembered cross-role “closure” is therefore real, but it is not the
missing result:

- `mixedTotalBoundaryDefect_zero` proves that the **full augmented product
  boundary** closes identically because its memory side is defined as the
  upper-minus-lower face;
- `canonicalMixedScaleCellClosesAt_iff_centered` proves that the exposed
  **canonical arithmetic/scale seam itself** closes exactly at the center;
- the current proof needs neither to assume that seam is zero nor to prove
  equality of the two flux meters.  It needs the weaker, geometric statement
  that the corrected oriented flux is a nonnegative bulk energy plus
  telescoping/exterior terms.

## 3. The corrected finite construction

### Step A — Define the combined role/scale Hilbert carrier

Use the normalized canonical current at depth `N`, retaining:

- all five Euler roles;
- both reciprocal channels;
- authenticated CAP occurrences and parent labels;
- the phase-5 `+X` scale and `-X` boundary-return colours; and
- the hierarchy-memory coordinate.

No scalar serializer and no free hierarchy multiplier may be accepted by the
constructor.  The parameter enters only through the canonical Euler current.

### Step B — Construct the off-diagonal differential

Define `canonicalRoleScaleDifferential N` from:

- the phase-5 signed incidence row `[+X_scale, -X_return]`;
- the existing mixed product boundary/coboundary;
- the source-addressed conditional-Fold weights; and
- the exact refinement address of the chosen algebraic seam.

The operator must be fixed before `sigma`, `tau`, a Xi zero, or a desired
sign is inspected.  It must have a genuinely nonzero off-diagonal
scale-to-return block.  Its adjoint Laplacian

\[
  L_{rs,N}=\partial_{rs,N}^{*}\partial_{rs,N}
\]

is automatically positive.

### Step C — Reuse the old Green metric on the new differential

Define

\[
  Q_{rs,N}(s)=
  \langle J_N(s),L_{rs,N}J_N(s)\rangle
  =\|\partial_{rs,N}J_N(s)\|^2.
\]

Prove `Q_rs_N_nonnegative` directly from the Hilbert norm.  This is where
the earlier conditional-Fold Green construction is reused correctly: its
metric supplies positivity, while the new differential supplies the
cross-role information the old block-diagonal projector forgot.

### Step D — Prove one finite Green--Stokes identity

Expand the combined incidence matrix on one finite collared CAP cell and
prove, before assuming any zero,

\[
  \operatorname{Green}_{rs}(J_N)
  =Q_{rs,N}+E_{\Xi,N}+\Phi_{N+1}-\Phi_N.
\]

The left side must rewrite to the already proved
`roleScaleGreenPairing ... hMiddleRoleScaleBoundary`, hence to the corrected
normal form `D(s)`.  The proof should use finite sums, adjointness, the
conditional-Fold covariance identity, and the mixed mapping-cone boundary
law.  It must not use `nativeXiEEP = 0`, critical-line centering, passivity,
or an equality manufactured from the desired norm defect.

![Lower-level comparison: the missing finite operator](visuals/updated_green_reuse_plan/02_finite_operator_detail.png)

### Step E — Prove refinement covariance and telescope

Show the differential commutes with normalized refinement and that internal
role/scale seams cancel between adjacent collars.  Reuse the existing memory
telescoping theorem to obtain

\[
  D(s)=\sum_{n<N}Q_{rs,n}(s)+E_{\Xi,N}(s)+\Phi_N(s)-\Phi_0(s)
\]

in the chosen normalization, or the equivalent one-depth formulation used
by `CanonicalEulerPositiveGreenApproximation`.

### Step F — Close the analytic tails

Use the already proved normalized all-depth recovery, theta/Mellin
convergence, and Xi boundary agreement to prove that at `nativeXiEEP = 0`

\[
  E_{\Xi,N}(s)+\Phi_{N+1}(s)-\Phi_N(s)\longrightarrow0.
\]

This step should instantiate, not redefine,
`CanonicalEulerPositiveGreenApproximation`.

### Step G — Invoke the existing terminal suffix

The constructor from Steps A--F gives
`EveryNativeXiZeroHasNonnegativeCorrectedColouredGreen`.  Then reuse:

1. `nativeXiCriticalLineLaw_of_everyZero_colouredGreen_nonnegative`;
2. native Xi reflection; and
3. `riemannHypothesis_of_everyZero_colouredGreen_nonnegative`.

The final target is a closed theorem:

```lean
theorem eep_riemannHypothesis : RiemannHypothesis := by
  exact riemannHypothesis_of_finitePhysicalColouredGreen
    canonicalEulerPositiveGreenApproximation
```

with no admission, energy-match, critical-line, Xi-location, or RH premise.

![Updated end-to-end EEP to RH pipeline](visuals/updated_green_reuse_plan/03_end_to_end_pipeline.png)

## 4. Acceptance tests

The new finite constructor is accepted only if all of the following hold.

1. **Fixed operator:** the differential is defined without `sigma`, `tau`,
   Xi, or a desired defect.
2. **Correct carrier:** every input is projected from the normalized
   tile-native canonical carrier; no free scalar amplitude or multiplier.
3. **Genuine role mixing:** an explicit off-diagonal scale/return matrix entry
   is nonzero.
4. **Positive metric:** the bulk term is definitionally a Hilbert norm square
   or a proved positive Gram form.
5. **Finite theorem first:** the Green--Stokes identity is proved at every
   finite depth before any limiting or zero argument.
6. **Same-current boundary:** the exterior term rewrites to the carrier's
   native Xi boundary, not a separately encoded Xi scalar.
7. **Refinement covariance:** the role/scale differential commutes with the
   normalized hierarchy transition.
8. **No circular alias:** the construction does not assume any existing
   predicate proved equivalent to Mellin selection or the critical-line law.
9. **Countermodel rejected geometrically:** the explicit expanding local
   Fold state from Wave 82 must fail the new authenticated role/scale cell
   conditions for a concrete incidence reason.
10. **Closed terminal theorem:** `#print axioms eep_riemannHypothesis` contains
    no project-specific axiom or uninhabited project premise.

## 5. Physical-Hat scope boundary

The phase-5 convention and its 15-state pointed-polygon refinement automaton
are already closed algebraic constructions.  They are sufficient for an EEP
defined with that convention as primitive data.

To claim additionally that this role/scale seam is forced by the published
physical Hat/fractile hull, a separate
`CAPDirectedEdgePairPhysicalCrosswalk`/border-forcing theorem is still needed.
That geometric crosswalk must not be confused with the finite positive Green
identity above.  The unconditional RH route needs the latter; the stronger
“derived solely from the published Hat hull” provenance claim needs both.

## 6. Shortest implementation order

1. Define the finite off-diagonal role/scale differential and prove it is
   fixed and genuinely mixing.
2. Compute its Gram energy on the corrected canonical current.
3. Attempt the one-cell Green--Stokes identity immediately.
4. If the residual is an old energy-match/admission predicate, stop and expose
   it; do not enter completion.
5. If the finite identity closes, prove refinement covariance and telescope.
6. Instantiate `CanonicalEulerPositiveGreenApproximation`.
7. Compile the closed RH theorem and run the terminal axiom audit.

This order reuses all prior successful work while putting the only genuinely
new algebraic calculation first.
