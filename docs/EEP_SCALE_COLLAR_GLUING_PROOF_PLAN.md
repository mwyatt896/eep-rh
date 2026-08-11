# The scale-collar gluing theorem

## Executive statement

The completed program presently has two independently constructed boundary
observables:

\[
\Gamma_E(N,s,n)
  = \text{the exterior Euler/Fold trace},
\]

and

\[
\Gamma_S(N,s,n)
  = (1-m_s)\psi_{N,s,n}
  = \text{the interscale collar trace}.
\]

The first becomes zero at a native Xi zero.  The second becomes zero on a
nonzero state exactly when \(\operatorname{Re}(s)=1/2\).  The exact remaining
theorem is therefore not another energy factorization.  It is a local
arithmetic--geometric identification showing that these two traces are the
outer and inner fluxes of **one legal, divergence-free CAP seam current**.

![The scale-collar gluing theorem](figures/scale_collar_gluing_theorem.png)

## Physical intuition

Two gauges that separately read zero need not describe the same pipe.  Their
readings become related only after proving that they are the two oriented
faces of one watertight wall and that no source or sink lies inside that
wall.

The tiling version is identical:

1. the Euler trace and scale trace must use the same authenticated boundary
   label;
2. they must occur with opposite orientations;
3. the coefficient transported across their common annulus must be the same
   Euler coefficient; and
4. every internal labelled edge must cancel with its oppositely oriented
   neighbour.

![Boundary closure versus gluing](figures/boundary_closure_vs_gluing.png)

Ordinary aperiodicity and extendability guarantee that the geometric annulus
can continue.  The new theorem must additionally prove that the *specific
Euler current* is divergence-free on that annulus and that its two boundary
readouts are exactly \(\Gamma_E\) and \(\Gamma_S\).

## Exact finite object

For cutoff \(N\), spectral point \(s\), and hierarchy depth \(n\), define an
intrinsic seam current

\[
J^{\mathrm{seam}}_{N,s,n}
\]

on an authenticated annular collection of labelled CAP occurrences.  It is
constructed from only:

- the existing prime, Archimedean, pole, collar, and boundary cells;
- the twenty-two labelled occurrence table;
- Fold and its already-proved tangent chain rule;
- orientation reversal and chirality;
- inflation/deflation incidence; and
- the independently defined Euler source coefficients.

The constructor may not inspect whether Xi is zero, whether
\(\operatorname{Re}(s)\leq1/2\), or whether a desired norm inequality holds.
It may not divide by Xi or define a reservoir as the square root of a desired
defect.

## Intended proof

### Theorem 1 — shared boundary typing

Construct two boundary-occurrence embeddings

\[
i_E:\mathcal B_E\to\mathcal B_{\mathrm{CAP}},
\qquad
i_S:\mathcal B_S\to\mathcal B_{\mathrm{CAP}}.
\]

Prove from the collared occurrence table that the outer seam occurrences and
inner seam occurrences have the same CAP edge type and opposite orientation.
This is a finite equality of authenticated labels—not an equality of their
eventual scalar values.

Lean target:

```lean
theorem nativeScaleSeam_sharedBoundaryLabel :
    seamOuterLabel cutoff point depth =
      reverseLabel (seamInnerLabel cutoff point depth)
```

### Theorem 2 — local divergence law

Define the current on every oriented seam edge by applying the existing Euler
source routing and Fold tangent to that labelled occurrence.  Prove at every
seam cell \(c\):

\[
\operatorname{div}_{\mathrm{CAP}}
  J^{\mathrm{seam}}_{N,s,n}(c)=0.
\]

The proof must reduce to the signed entries of the authenticated incidence
matrix and the already-proved Fold Leibniz rule.  It is the one genuinely new
finite symbolic calculation.

Lean target:

```lean
theorem nativeScaleSeam_local_divergence_zero
    (cell : seamCells cutoff point depth) :
    capDivergence (nativeScaleSeamCurrent cutoff point depth) cell = 0
```

### Theorem 3 — identify the two readouts

Prove, by unfolding the primitive source cells rather than defining the
result into the readout, that

\[
\begin{aligned}
\operatorname{Flux}_{\mathrm{outer}}
  J^{\mathrm{seam}}_{N,s,n}
  &=\Gamma_E(N,s,n),\\
\operatorname{Flux}_{\mathrm{inner}}
  J^{\mathrm{seam}}_{N,s,n}
  &=\Gamma_S(N,s,n).
\end{aligned}
\]

The second equality is where the multiplier \(1-m_s\) must emerge from the
arithmetic coefficient transported through the Hat refinement seam.  It may
not be stipulated as a field of the seam structure.

Lean targets:

```lean
theorem nativeScaleSeam_outer_readout :
    outerFlux (nativeScaleSeamCurrent cutoff point depth) =
      junctionBoundarySource cutoff (spectralPointComplex point)

theorem nativeScaleSeam_inner_readout :
    innerFlux (nativeScaleSeamCurrent cutoff point depth) =
      finiteEulerAuthenticatedScaleCollarDetail cutoff point depth
```

### Theorem 4 — finite discrete Stokes identity

Sum the local divergence law over the finite annulus.  Every internal edge
appears twice with opposite orientation, so it cancels.  Only the two exterior
components remain:

\[
0=\sum_c\operatorname{div}J(c)
  =\Gamma_E(N,s,n)-\Gamma_S(N,s,n).
\]

Hence

\[
\Gamma_E(N,s,n)=\Gamma_S(N,s,n).
\]

Lean target:

```lean
theorem nativeScaleSeam_finite_gluing :
    junctionBoundarySource cutoff (spectralPointComplex point) =
      finiteEulerAuthenticatedScaleCollarDetail cutoff point depth
```

This theorem must be proved for the intrinsic Euler seam, not for every
arbitrary CAP current.  Earlier counterexamples show that the unrestricted
statement is false.

### Theorem 5 — refinement and telescoping

Prove that seam construction commutes with one authenticated Hat refinement:

\[
W_nJ^{\mathrm{seam}}_{N,s,n}
  =J^{\mathrm{seam}}_{N,s,n+1}.
\]

Then use structural induction.  Internal scale collars cancel between
successive annuli, leaving the same outer/inner equality at every finite
depth.  This step reuses the now-correct \(\ell^2\) fixed carrier and the
existing scale-collar completion theorem.

### Theorem 6 — analytic and hierarchy completion

Pass \(N,n\to\infty\) using the existing Euler cutoff convergence and fixed
CAP completion.  Required new estimates are limited to boundedness and
convergence of the seam trace maps.  The result is

\[
\Gamma_E(s)=\Gamma_S(s)
\]

for the completed intrinsic Euler current.

### Theorem 7 — zero, nonvanishing, and reflection

At a native Xi zero,

\[
\Gamma_E(s)=0.
\]

Gluing gives

\[
\Gamma_S(s)=(1-m_s)\psi_s=0.
\]

The existing nonvanishing theorem gives \(\psi_s\neq0\), hence \(m_s=1\),
and the existing multiplier theorem gives

\[
\operatorname{Re}(s)=\frac12.
\]

Reflection supplies the same conclusion in the opposite chiral orientation,
and the existing native-to-Mathlib bridge gives the Riemann Hypothesis.

## Non-circular acceptance tests

The construction is accepted only if all of the following hold:

1. `nativeScaleSeamCurrent` is defined before any zero hypothesis;
2. no constructor contains `RiemannHypothesis`, a critical-line premise, or
   forward admission;
3. no coefficient divides by Xi;
4. no detail is defined as `sqrt (desired energy deficit)`;
5. the two readouts are theorems proved from the occurrence table;
6. the local divergence theorem is a finite symbolic identity;
7. refinement and completion are proved independently; and
8. the focused axiom audit contains only Lean's standard logical axioms.

## Decisive interpretation

If Theorems 1--6 are derived from the authenticated Hat/CAP rules, then the
intuition that the gluing is part of the tiling rules is correct in the exact
sense required by the argument.  If the local coefficient calculation in
Theorem 2 or either readout calculation in Theorem 3 fails, then the two
boundaries are not the same native seam in the current construction; adding
their equality as a definition would insert the critical-line theorem rather
than prove it.

The finite shared-edge and local-divergence calculations are therefore the
decisive next work—not another global energy identity.

## Intended Lean module order

1. `NativeEulerCAPScaleSeamOccurrences.lean`
2. `NativeEulerCAPScaleSeamCurrent.lean`
3. `NativeEulerCAPScaleSeamLocalDivergence.lean`
4. `NativeEulerCAPScaleSeamFiniteStokes.lean`
5. `NativeEulerCAPScaleSeamRefinement.lean`
6. `NativeEulerCAPScaleSeamCompletion.lean`
7. `NativeEulerCAPScaleSeamRiemannReduction.lean`
8. focused dependency and axiom audits

## Execution result

The common-carrier and one-cell Stokes parts have now been implemented in
`NativeEulerCAPScaleSeamGluing.lean` and included in the main `EEPRH`
umbrella.

The formalization proves:

1. the exterior Euler/Fold boundary and inward-oriented scale collar inhabit
   one authenticated positive five-role carrier;
2. an oriented one-cell annular current exists exactly when the two boundary
   states glue;
3. a closed Euler/Fold boundary makes the complete exterior state zero;
4. at a closed boundary, gluing is exactly scale-collar closure;
5. for a nonzero parent, this is exactly
   \(\operatorname{Re}(s)=1/2\); and
6. the universal closed-boundary seam law is equivalent to the finite
   critical-line assertion.

The authenticated occurrence calculation also exposes the decisive failure
of Theorems 1--3 under the *current* primitive incidence type.  The published
twenty-two occurrences are instantiated separately for every arithmetic
role.  Coarsening is role-local:

\[
  (P x)_{k,p}
  = \sum_{j\in\operatorname{Child}(p)} w_{p,j}
      x_{k,(p,j)}.
\]

No term on the right changes the role label \(k\).  The actual exterior trace
is supported only on `boundaryCell`, whereas the signed scale collar is a
five-role state.  Therefore the present table contains no authenticated
shared edge that can identify these two independently constructed traces.

This is not a failure of finite Stokes, refinement, telescoping, or
completion; all of those become routine after a shared seam exists.  It is a
failure of the required local arithmetic label coupling to be present in the
current primitive data.  Adding the equality directly would be circular,
because the formal equivalence proves that it is already the finite
critical-line statement.

## Executed cross-role construction

The authenticated cross-role scale-incidence complex has now been
constructed in Lean.  Its two local 2-cells are not postulated gluing cells;
they are the linearizations of the two already-authenticated Fold laws

\[
  c=a p,
  \qquad
  b=o c.
\]

For a variation

\[
  \delta=(\delta p,\delta a,\delta o,\delta c,\delta b),
\]

the resulting boundary map is

\[
  \partial_{\mathrm{Fold}}\delta
  =
  \begin{pmatrix}
    \delta c-(p\,\delta a+a\,\delta p)\\[2mm]
    \delta b-(c\,\delta o+o\,\delta c)
  \end{pmatrix}.
\]

Every role is paired with the same published CAP occurrence label before
this boundary is evaluated.  Thus the construction supplies the previously
missing cross-role edges without identifying unrelated occurrences, and it
uses no zero, critical-line, passivity, or RH premise.

The exact calculation separates two motions.

### Fold-graded scale motion

If the primitive inputs \(p,a,o\) have degree one, the Fold equations force

\[
  \deg(c)=2,
  \qquad
  \deg(b)=3.
\]

Consequently the infinitesimal motion with role weights

\[
  (1,1,1,2,3)
\]

has zero cross-role boundary for every parameter.  This is proved in Lean as
`gradedFoldScaleVariation_legal`.

### Uniform hierarchy motion

The previously proposed scale collar moves all five roles with the same
coefficient \(q\).  Substitution into the independently derived Fold boundary
gives the exact defects

\[
  \partial_{\mathrm{Fold}}(q p,q a,q o,q c,q b)
  =(-q c,-q b).
\]

Therefore uniform motion is legal exactly when

\[
  q c=0,
  \qquad
  q b=0.
\]

For the hierarchy coefficient

\[
  q=1-\eta^{\sigma-1/2},
\]

a closed exterior boundary \(b=0\), and a nonzero collar \(c\ne0\), this is
equivalent to

\[
  q=0
  \quad\Longleftrightarrow\quad
  \sigma=\frac12.
\]

This equivalence is proved both on the abstract junction and occurrence by
occurrence in the authenticated complex.

## Consequence for the proposed gluing proof

The requested cross-role complex now exists, but its primitive boundary map
does **not** reproduce the uniform hierarchy trace away from the center.  It
reproduces the Fold-graded trace.  The mismatch is already local, so
refinement, telescoping, inverse-limit completion, or an appeal to choice
cannot remove it: those operations preserve a local boundary identity; they
do not change its degree weights.

Thus the statement

\[
  \text{``the uniform hierarchy motion is a legal native Fold current''}
\]

is, for a closed state with nonzero collar, exactly the critical-line
statement.  Treating it as another primitive gluing rule would insert the
desired conclusion.

The remaining non-circular possibility is more specific than an unspecified
cross-role complex: construct a geometry-derived **scale connection** whose
locally authenticated correction converts uniform hierarchy transport into
Fold-graded transport while preserving the required Euler/Mellin readout.
Such a connection must be defined from additional Hat/CAP incidence data,
must have its own flatness or conservation theorem, and must be proved before
using any zero or centeredness condition.  No such connection is present in
the current primitive CAP table.

The machine-checked implementation is in
`NativeEulerCAPCrossRoleScaleIncidence.lean`, with an independent axiom audit
in `NativeEulerCAPCrossRoleScaleIncidenceAudit.lean`.
