# Execution report: source-addressed conditional Fold two-cell

## Executive result

The approved repair has been constructed and machine checked.  Arithmetic
roles are no longer represented by five disjoint one-hot copies of a Hat
occurrence.  Instead, every role is an observable on the same authenticated
fibre of locally indistinguishable child occurrences.  Pointwise EEP Fold is
therefore meaningful before coarsening, and conditional expectation gives
the exact coarse law

\[
  \mathbb E[XY]
  =
  \mathbb E[X]\,\mathbb E[Y]
  +
  \mathbb E[(X-\mathbb E[X])(Y-\mathbb E[Y])].
\]

The second term is the missing scale-memory channel.  It is not inserted as
an arbitrary witness: it is the covariance of two concrete fields on one
authenticated Hat child fibre.

Lean now verifies all of the following.

- The H-metatile child fibre is exactly the ten-element source-address space
  `EulerCAPCellKind × Fin 2`.
- Every canonical arithmetic role is read from the same source-addressed
  field.
- The two native Fold signatures
  \((p,a)\mapsto c\) and \((o,c)\mapsto b\) hold pointwise.
- Coarsening either Fold produces its parent Fold plus the exact covariance
  memory.
- The two-level tower law is an exact law of total covariance.
- The graded Fold two-cell has zero curvature on both Fold faces.
- The real finite fibre carries an exact positive Green/Pythagorean law.
- Exact arbitrary-depth Fold is continuous on the existing complete uniform
  evaluation carrier.
- The same pointwise product is not uniformly bounded on unrestricted
  probability `L²`; a normalized stationary spike gives a formal
  counterexample.

The last result fixes the completion architecture rather than invalidating
the finite construction.  Evaluation and energy must be related carriers:

\[
  \text{complete uniform Fold carrier}
  \quad\longleftrightarrow\quad
  \text{positive Hilbert/Green carrier}.
\]

This is the standard functional-analytic distinction behind
`L² · L² ⊆ L¹`: unrestricted Hilbert energy is not itself a Banach algebra,
whereas the uniform carrier is.

## 1. The source-addressed Hat fibre

For a parent metatile `P`, a field is a function

\[
  X:\operatorname{ChildSlot}(P)\longrightarrow \mathbb C.
\]

The conditional expectation is the authenticated substitution-density
average.  Its detail channel is

\[
  D_PX=X-\mathbb E_P[X].
\]

For the H metatile, the child-slot fibre is proved equivalent to

\[
  \{p,a,o,c,b\}\times\{0,1\}.
\]

The first coordinate is the arithmetic source role and the second is the
actual local occurrence of that role.  This is a genuine ten-slot Hat fibre,
not an abstract arithmetic product added after the geometry.

## 2. Exact conditional Fold

Fold is pointwise multiplication on the shared fibre:

\[
  (X\mathbin{\mathsf{Fold}}Y)(u)=X(u)Y(u).
\]

Lean proves

\[
  \mathbb E_P[X\mathbin{\mathsf{Fold}}Y]
  =
  \mathbb E_P[X]\mathbb E_P[Y]
  +
  \mathbb E_P[D_PX\mathbin{\mathsf{Fold}}D_PY].
\]

This explains why the earlier one-hot encoding was conservative.  If prime
and Archimedean data occupy disjoint copies, their pointwise product is zero.
When they are observables on the same completion fibre, their product is
nontrivial and the information lost by coarsening survives exactly as
covariance.

At two refinement levels, the implementation proves the corresponding law
of total covariance.  Fine covariance decomposes into covariance inside each
child fibre plus covariance of the child means.  Thus scale memory is
coherent rather than reset independently at each level.

## 3. The graded arithmetic two-cell

Each arithmetic role is assigned its native Fold degree:

\[
  \deg p=\deg a=\deg o=1,
  \qquad
  \deg c=2,
  \qquad
  \deg b=3.
\]

The occurrence character combines this degree with the authenticated
orientation/chirality character.  The canonical role fields then satisfy
pointwise

\[
  X_c=X_pX_a,
  \qquad
  X_b=X_oX_c.
\]

Their coarse versions are

\[
  \mathbb E[X_c]
  =\mathbb E[X_p]\mathbb E[X_a]+\operatorname{Cov}(X_p,X_a),
\]

\[
  \mathbb E[X_b]
  =\mathbb E[X_o]\mathbb E[X_c]+\operatorname{Cov}(X_o,X_c).
\]

The two Fold curvatures are defined as the difference between the left and
right sides of these identities.  Lean proves both curvatures are exactly
zero.  This is the finite flatness theorem requested by the construction
plan.

## 4. Positive finite Green law

On real observables, define probability energy and detail energy by

\[
  \|X\|_{2,P}^{2}=\mathbb E_P[X^2],
  \qquad
  \mathcal G_P(X)=\mathbb E_P[(D_PX)^2].
\]

Lean proves the exact identity

\[
  \|X\|_{2,P}^{2}
  =
  \mathbb E_P[X]^2+\mathcal G_P(X),
  \qquad
  \mathcal G_P(X)\ge0.
\]

Consequently coarsening is contractive on the visible mean.  This is a
positive finite Green theorem derived from the authenticated conditional
expectation; it contains no Xi zero, spectral parameter, or RH premise.

## 5. Completion boundary and resolution

The finite positive law does not make unrestricted `L²` into a multiplicative
completion.  Along a stationary branch of probability `q<1`, choose the
normalized spike supported on a depth-`n` cylinder.  Its energy is one, while
the energy of its self-product is

\[
  q^{-n},
\]

which is unbounded.  Lean proves this exact counterexample.

The existing uniform multiplicative completion supplies the correct
evaluation carrier.  It is complete, pointwise Fold is continuous, and the
finite-scale embeddings preserve both values and products exactly.  The
positive conditional Green carrier remains the correct energy/readout
carrier.  The formal result is therefore a two-carrier resolution, not a
single-carrier compromise.

## Acceptance-test outcome

| Gate | Result |
|---|---|
| Genuine H source-address fibre `5 × 2` | **Passed** |
| Parameter-independent source address | **Passed** |
| Shared-fibre pointwise Fold | **Passed** |
| Exact mean-product-plus-covariance identity | **Passed** |
| Exact two-level total-covariance law | **Passed** |
| Native role degrees and chirality character | **Passed** |
| Pointwise `p·a=c` and `o·c=b` | **Passed** |
| Coarse Fold with canonical covariance memory | **Passed** |
| Zero-curvature graded Fold two-cell | **Passed** |
| Positive finite Green/Pythagorean law | **Passed** |
| Exact continuous Fold on uniform completion | **Passed** |
| Unrestricted same-carrier `L²` Fold | **Refuted by exact spike theorem** |
| Two-carrier completion architecture | **Passed** |
| Euler--Mellin flux equals completed conditional Green form | **Not derived** |
| Unconditional RH conclusion | **Not proved** |

## Formal artifacts

Primary modules:

- `EEPRH/AnalyticEEP/NativeEEPSourceAddressedConditionalFold.lean`
- `EEPRH/AnalyticEEP/NativeEEPGradedConditionalFold2Cell.lean`
- `EEPRH/AnalyticEEP/NativeEEPConditionalFoldCompletionBoundary.lean`
- `EEPRH/AnalyticEEP/NativeEEPConditionalFoldTwoCarrierResolution.lean`
- `EEPRH/AnalyticEEP/NativeEEPConditionalFoldPositiveGreen.lean`

Focused audits:

- `EEPRH/Tests/NativeEEPSourceAddressedConditionalFoldAudit.lean`
- `EEPRH/Tests/NativeEEPGradedConditionalFold2CellAudit.lean`
- `EEPRH/Tests/NativeEEPConditionalFoldCompletionBoundaryAudit.lean`
- `EEPRH/Tests/NativeEEPConditionalFoldPositiveGreenAudit.lean`

Verification:

- focused positive-Green construction and audit: **passed, 3,912 jobs**;
- aggregate `EEPRH` build: **passed, 4,392 jobs**;
- focused axiom audits report only `propext`, `Classical.choice`, and
  `Quot.sound`;
- no million-state or numerical frontier run was invoked;
- the new construction and audit files contain no `sorry`, local `axiom`,
  `admit`, or `opaque` declaration.

## Exact remaining theorem

The finite arithmetic--geometry coupling is now explicit and positive.  The
remaining RH-strength statement is no longer a missing Fold, address,
flatness, completion, or Green form.  It is the arithmetic-specific global
identification

\[
  \boxed{
  \text{completed conditional Hat/CAP Green form on the canonical Euler current}
  =
  \text{parameter-weighted Euler--Mellin flux}.}
\]

That equality must be derived from the canonical Euler source and the
analytic theta/Mellin realization.  Defining the Green value to be the
desired flux, or restricting the carrier to states satisfying it, would
insert the critical-line statement.  The present execution instead supplies
the geometric side independently, together with its exact finite positivity,
flatness, hierarchy memory, and correct completion architecture.

## Follow-on execution: finite conditional-Green/Euler--Mellin bridge

The follow-on construction was executed on 2026-08-07.

The native phase-valued Green identity, the PF/Hilbert occurrence carrier,
and the finite Euler source now meet in one checked normalization theorem:

\[
  \|D^{\mathrm{PF}}_{s,n}\|^2
  =20\,\mathcal G^{\mathrm{cond}}_{s,n}
    +\Delta^{\mathrm{norm}}_{s,n}.
\]

The factor $20$ is exactly ten authenticated source addresses times the
native trace-mode energy factor two.  The normalization seam is explicit
because the uniform conditional mean and square-root PF coarsening are
provably different maps.

Lean then derives the finite boundary-corrected ledger

\[
  \|\psi\|^2+2\|\beta_{s,n}\|^2
  =\|T_s\psi\|^2+
    20\,\mathcal G^{\mathrm{cond}}_{s,n}
    +\Delta^{\mathrm{norm}}_{s,n}
\]

from one explicitly named arithmetic identification.  When the exterior
Euler boundary $\beta_{s,n}$ closes, the ledger is positive and makes
$T_s$ contractive.  On a nonzero mode this implies
$\operatorname{Re}(s)\le 1/2$.

The dependency audit also proves that the named identification is exactly
the earlier ten-role source/occurrence energy match.  It is not generated by
the current Fold, covariance, or PF-refinement laws.  Thus the follow-on work
completes the normalization and finite Green mechanics, but does not produce
an unconditional RH theorem.

Additional primary modules:

- `EEPRH/AnalyticEEP/NativeEEPConditionalFoldHermitianGreen.lean`
- `EEPRH/AnalyticEEP/NativeEEPConditionalGreenPFNormalizationBoundary.lean`
- `EEPRH/AnalyticEEP/NativeEEPSourceAddressedTwoCarrierIntertwiner.lean`
- `EEPRH/AnalyticEEP/NativeEEPSourceAddressedEulerHierarchy.lean`
- `EEPRH/AnalyticEEP/NativeEEPConditionalGreenEulerMellinFiniteBridge.lean`

The focused builds and axiom audits pass with only standard Lean/Mathlib
axioms.  No numerical or million-state frontier was invoked.
