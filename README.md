# EEP–RH Lean formalization

This project machine-checks the logical spine connecting:

1. a unified global EEP state;
2. complement recovery of the full local-and-global state;
3. exclusion of an expanding hierarchy mode; and
4. the resulting abstract critical-line conclusion.

The project intentionally separates:

- theorems proved from explicit definitions;
- published Hat/EEP inputs that still need full foundational formalization;
- and analytic facts about the Riemann zeta function.

## Isolated native EEP boundary

`EEPRH/NativeEEP.lean` is the new-math-only import boundary.  It excludes the
older RH-facing modules, classical complex/Gamma/zeta/Xi comparison layer,
and spectral-determinant assumptions.  Its current machine-checked closure
includes:

- complete hierarchy-series and quadratic `3`-adic Hat arithmetic;
- exact typed Fold, chirality, inflation, deflation, and recovery laws;
- an exact carry-free first-slot interface between the ternary and binary
  hierarchy carriers, together with a global obstruction to extending that
  interface across canonical scalar `2`, and an all-depth graded monomial
  carrier where the two Fold laws commute exactly;
- PF Hilbert and multiplicative uniform completions, with a proved
  normalization obstruction separating the two;
- a complete normed commutative real star-algebra carrying continuous
  fixed-width Fold;
- intrinsic positive-real and two-coordinate spectral Euler products on
  `σ > 1`, with explicit Möbius inverses.  The spectral Euler value is now
  realized as one projectively compatible all-level legal Hat hierarchy
  state with faithful root evaluation, an injective completed encoding,
  phase-conjugation covariance, root Fold, nonvanishing, and convergence of
  finite Euler products in the completed carrier;
- finite EEP Fourier theory and continuous nonperiodic infinite Hat-scale
  renormalization/reflection kernels, with a proof that the finite cyclic
  delta-to-constant rule cannot extend unchanged on the same infinite
  `ℓ²` carrier and a positive finite-support transform into the correct
  algebraic dual-function carrier, now extended rigorously from native
  `ℓ¹(ℤ)` inputs to bounded continuous two-channel phase functions with
  absolute convergence, the sharp uniform norm bound, and exact
  translation/phase-rotation covariance.  Native real two-channel
  orthogonality also gives exact coefficient recovery and injectivity on
  the full `ℓ¹` source, plus normalized Parseval energy on the finite-support
  core.  Completing that isometry yields a genuine norm-preserving native
  `ℓ²(ℤ) → L²` transform and an isometric equivalence onto its closed
  character-generated image.  A concrete nonzero constant second-channel
  state is orthogonal to every native character, proving that this closed
  image is proper and that the transform is not surjective onto the larger
  unconstrained two-channel `L²` carrier.  The exact one-channel boundary is
  also formalized: the central hierarchy kernel is fixed, the finite Poisson
  family has operated reciprocal-time covariance, bare PF equality is
  precisely the coarse sector away from the fixed point, and an EEP-native
  countermodel proves that automatic two-channel self-duality does not imply
  a one-channel functional equation.  The downstream critical-strip
  implication is now exact as well: one-channel reflection plus Hat
  zero-mode passivity forces centered zeros, while a separate explicit
  reflected kernel with off-center zeros proves that reflection alone is
  insufficient.  A total reflective completion agreeing with the proved
  determinant on `σ > 1` would already be zero-free on the two outer
  half-planes, but constructing that Euler-coupled completion and proving
  its zero-mode passivity remain open.  The native theta--Mellin audit also
  proves why the present ingredients do not already give that completion:
  the current unrenormalized logarithmic Gaussian mass is positive, even,
  period one, and nondecaying, while the proved outer Gamma--Euler data plus
  reflection admit distinct critical-strip fillers.  The required
  constant-mode-subtracted arithmetic theta remainder is now constructed:
  it decays in the completed legal-Hat carrier, its quadratic frequencies
  are represented as EEP Fold squares, and its full Mellin transform is
  identified with the native Gamma--Euler value on `σ > 1`.  The chosen
  \(n^2\) clock is not claimed to be a Hat substitution spectrum.  The
  restored full theta also satisfies exact reciprocal Poisson symmetry with
  the correct neutral reservoir.  The phase-aware split Mellin construction,
  integrated neutral cancellation, and parameter-dependent integration are
  now complete: they give an everywhere-defined, natively differentiable
  pole-free \(\Xi_{\mathrm{EEP}}\) with exact one-channel reflection and
  exact agreement with the normalized outer Gamma--Euler expression on
  `σ > 1`.  Canonical isometric transport from the native Euclidean phase
  field to `ℂ`, followed by analytic uniqueness, now proves global equality
  with the classical completed function.  The exact native critical-line
  law and zero-mode-passivity-to-RH implications are also packaged, but no
  proof of the required zero-mode passivity is supplied.  Thus any
  critical-line conclusion still requires that independent theorem; and
- a bounded non-scalar two-channel spectral Euler action on the infinite Hat
  scale Hilbert carrier, plus an exact proof that its present constant
  non-real residual is noncompact and therefore cannot itself supply the
  usual Fredholm determinant, together with a genuinely scale-varying finite
  replacement, an infinite compact scale-decaying residual, and a convergent
  nonzero product of its exact local determinant factors.  Canonical finite
  block determinants now converge to that product, which is proved strictly
  positive; only the absent library-level trace-class/Fredholm-determinant
  interface prevents assigning the corresponding standard API name.  A
  real-parameter native profile also has compact-locally uniform determinant
  convergence and a continuous strictly positive limit; it is deliberately
  not by itself identified with an Euler/Xi profile.  On the proved
  half-plane `σ > 1`, the intrinsic spectral Euler value now supplies an
  EEP-specific amplitude whose exact finite determinants converge locally
  uniformly to a strictly positive native determinant profile.  The infinite
  identity-plus-compact transfer itself has an explicit bounded inverse and
  is proved bijective, a unit, and Fredholm.  The complete real-parameter
  operator family is globally Lipschitz, has explicit contractive inverses,
  and realizes the parameterized finite determinant products exactly.

The exact status, including every remaining analytic boundary, is maintained
in `EEP_NATIVE_COMPLETION_LEDGER.md`.  The isolated audit is:

```sh
lake build EEPRH.NativeEEP
lake env lean EEPRH/NativeAxiomAudit.lean
```

This native boundary proves substantial EEP mathematics, including an
everywhere-defined intrinsic Xi function, native holomorphy, exact critical
reflection, and its global Hat-operator realization.  It does not prove a
critical-line theorem or RH.  The present positive Euler determinant profile
is also proved not to equal the Xi norm profile.

Outside that isolated boundary,
`EEPRH/AnalyticEEP/ClassicalAnalyticLegalHierarchyState.lean` supplies the
conservative comparison in the safe direction: each classical complex value
is embedded injectively into the native phase carrier and realized by exact
PF-refined legal Hat states at every finite level and in the common
completion.  This is a pointwise value realization for arbitrary functions,
not a theorem transporting holomorphicity, analytic continuation, a
functional equation, Xi, or RH.

`EEPRH/AnalyticEEP/NativeClassicalEulerAgreement.lean` strengthens that
comparison on the unconditional Euler half-plane.  For
\(\sigma>1\), the faithfully inserted classical
\(\zeta(\sigma+i\tau)\) value is proved equal to the native spectral EEP
Euler value, at the root, at every finite legal Hat level, and in the common
completion.  This remains a half-plane theorem; it does not supply analytic
continuation or a completed Xi object.

`EEPRH/AnalyticEEP/NativeSpectralGammaEEP.lean` constructs the corresponding
two-channel spectral Gamma factor directly from the native EEP heat
integrand.  It converges for every \(\sigma>0\), has exact phase-conjugation
symmetry, and agrees with the positive-real native Gamma factor at
\(\tau=0\).  `EEPRH/AnalyticEEP/NativeSpectralGammaRecurrence.lean` proves
the full two-channel recurrence by direct native improper integration by
parts:
\[
\Gamma_{\mathrm{EEP}}(\sigma+1,\tau)
=(\sigma+\tau\iota)\Gamma_{\mathrm{EEP}}(\sigma,\tau).
\]
`EEPRH/AnalyticEEP/NativeSpectralGammaHolomorphy.lean` proves analytic
parameter dependence intrinsically on the EEP phase carrier: pointwise
derivatives, exact kernel norms, local integrable majorants for both the
kernel and derivative, and differentiation under the Bochner integral yield
native differentiability throughout \(\operatorname{Re}s>0\).  A comparison
with classical complex Gamma remains a separate conservative-boundary
obligation.

Separately, `EEPRH/AnalyticEEP/NativeArithmeticThetaReciprocity.lean`
identifies the restored arithmetic theta with the full integer Gaussian
orbit and proves its exact reciprocal law, including the neutral-channel
reservoir created by subtracting the constant mode.  The scalar equality is
supplied by Mathlib's proved real Gaussian Poisson theorem and is then
faithfully realized through native EEP Fold and exact completed legal Hat
hierarchies.  It is therefore Gaussian reciprocity represented in EEP, not
a derivation of Poisson summation from Hat substitution geometry.

`NativeThetaHatScaleIntertwiningBoundary.lean` records a necessary design
constraint on the remaining arithmetic/geometry coupling.  The arithmetic
theta modes have square frequencies \(n^2\), whereas one Hat inflation has
the irrational area scale \(\Lambda=(7+3\sqrt5)/2\).  Lean proves that no
nonzero square mode can be sent to another integral square merely by
multiplication with \(\Lambda\).  Thus a successful scale intertwiner must
mix legal Hat child channels or use a larger Hat-native frequency module; a
simple relabeling of the classical theta modes cannot supply it.

`NativeHatFrequencyModule.lean` constructs the rank-two carrier generated by
the published Hat PF unit.  Frequencies are integral pairs representing
\(\mathbb Z[\eta]\), and Hat inflation is the exact bijection
\((a,b)\mapsto(-b,a+3b)\).  The two real embeddings scale by the expanding
and contracting Hat roots, giving a positive-definite Minkowski energy and
an exact anisotropic Gaussian covariance law.  This is a Hat-scale algebraic
frequency action; identifying it with the collared hull's actual dynamical
or Fourier spectrum remains a separate return-vector/cohomology theorem.

`NativeHatFrequencyTheta.lean` completes that carrier analytically.  The Hat
Minkowski form uniformly dominates the Euclidean energy on
\(\mathbb Z^2\), so every positive-time, positive-weight Hat Gaussian is
summable by comparison with a product of two ordinary integral Gaussians.
Because inflation is an integral equivalence, the full theta series has an
exact anisotropic inflation/reindexing law.

`NativeHatFrequencyThetaBoundary.lean` then identifies exactly which
arithmetic theta this construction supplies.  The integral energy
\(2a^2+6ab+7b^2\) is unimodularly equivalent to
\(2x^2+2xy+3y^2\), a binary quadratic form of discriminant \(-20\).
The ordinary square Gaussian occurs only on the proper subline
\((n,0)\); explicit additional Hat modes lie outside it.  Moreover, that
subline is not inflation-invariant, and the irreducible Hat inflation
polynomial has no integral eigenfrequency.  Thus no nonzero rank-one
integral carrier can be both the ordinary square-mode line and closed under
native Hat inflation.  Lean also rules out every nonzero integral linear
projection to a rank-one clock that intertwines inflation with an integral
scale multiplier.  Consequently, the
scale-stable completion is a genuine rank-two quadratic theta, not a hidden
reindexing of the one-dimensional Riemann theta.  Relating this new theta to
the original Euler/Xi object would require an additional arithmetic
projection or child-channel mixing theorem; that theorem is not inferred
from convergence or inflation covariance.

`NativeHatThetaOrbitChannels.lean` supplies the first exact PF-orbit channel
construction.  Instead of requiring the ordinary square-mode line to remain
fixed, it follows that line through its full forward orbit under the Hat PF
action.  At hierarchy depth \(n\), the expanding and contracting
coordinates are exactly \(\eta_+^n m\) and \(\eta_-^n m\), so the resulting
channel is an ordinary integral Gaussian theta at the explicit effective heat
time
\[
t\bigl(\eta_+^{2n}+\eta_-^{2n}\bigr).
\]
These real heat multipliers obey the intrinsic integral recurrence:
\(w_0=2\), \(w_1=7\), and
\(w_{n+2}=7w_{n+1}-w_n\).
The base channel, with the proved factor-of-two heat normalization, is exactly
the ordinary full arithmetic theta, and one Hat inflation advances channel
\(n\) to channel \(n+1\).  This resolves the immediate rank-one indexing
obstruction without a false invariant projection.  It does not prove that
the orbit lines are legal local Hat child channels, define a fixed Hilbert
carrier, construct a bounded coisometric aggregation, or show that an
Euler/Xi zero mode obeys the required energy selection law.

`NativeHatFrequencyCohomologyBridge.lean` now removes the first ambiguity in
that sentence.  The pair \((a,b)\) is proved to be exactly the integral Hat
coefficient \(a+b\eta\), and the canonical physical `Hat.encode` map embeds
this rank-two module injectively into the published rank-four \(H^1\)
carrier.  Frequency inflation intertwines exactly with the published Hat
substitution; every diagonal theta-orbit channel is literally an iterated
cohomological substitution orbit.  The same identity is proved after the
Anderson--Putnam basis change for the published cellular substitution
matrix.  Thus the PF orbit is intrinsic Hat cohomology, not a free-standing
recurrence.  Identifying this isotropic \(H^1\) polarization with actual
continuous eigencharacters or return-vector frequencies of the collared hull
still requires pattern-equivariant character data not present in the current
formal source.

`HatHull/CAPReturnFourierModule.lean` now completes the algebraic side of
that promotion using the published CAP return-module formulas.  It
constructs the nested biquadratic carrier
\(\mathbb Z[\xi,\phi]=\mathbb Z[\xi,\eta]\), proves the equality of those
generated subrings, formalizes
\[
t_0=3\phi+2-\xi=\eta(1+\xi)(\phi-\xi),
\]
and constructs the principal return module
\(t_0\mathbb Z[\xi,\phi]\) with exact inflation and deflation invariance.
The existing \(\mathbb Z[\eta]\) Hat frequency module embeds injectively and
equivariantly into this carrier, with exact Hat-cohomology and published
Anderson--Putnam substitution covariance.  The physical normalized Fourier
module \((2i/\sqrt{15})\mathbb Z[\xi,\phi]\) and its scale covariance are
also formalized.  What remains topological is the published
overlap-coincidence/cut-and-project theorem identifying this algebraic module
with the actual continuous dynamical spectrum of the completed CAP hull;
the present repository does not yet construct that hull, its
\(\mathbb R^2\)-action, or the maximal-equicontinuous-factor character map.
Transporting the resulting physical wave vectors to the original polygonal
Hat representative also requires the published CAP-to-Hat reprojection
theorem; the two physical spectra are not treated as literally identical.

`HatHull/CAPControlPointSource.lean` now formalizes every CAP
control-point ingredient printed explicitly in the local BGS source.  This
includes the exact five-edge CAP shape cochain, its decomposition in the
published cocycle basis, its reduction by an explicit coboundary, and its
substitution eigenlaw at \(\eta=\phi^2\).  The published H/T/P/F
metatile-frequency vector is linked mechanically to the repository's exact
incidence data and satisfies the required Perron--Frobenius law.  The
physical \(Q(\sqrt3,\phi)\) layer realizes the normalized control indices
\(\xi,-\xi,1,1\), hence the printed reference points
\(i\phi\xi,-i\phi\xi,i\phi,i\phi\), together with six-orientation closure,
24 oriented classes, and exact rotation/inflation covariance.  The source
does not print the complete \(24\times24\) finite displacement family
\(D_{ij}\).

`HatHull/CAPDisplacementDerivation.lean` now extracts everything the
authenticated affine recipe determines before the CAP-specific source
calibration.  It gives a bijective indexing of the 24 oriented CAP classes,
selects the exact 22 typed child occurrences from the 29-placement recipe,
and proves their typing, finiteness, rotation law, and inflation covariance.
Figure 6 does authenticate the black marked corner as the first boundary
vertex of each reference CAP metatile, so marked-corner identification is
not missing.  The module transcribes the exact oriented
\(A/B/X/F/L\) boundary-step paths from that corner and proves that every
closed H/T/P/F path has total displacement zero.  Their boundary lengths are
respectively \(9,3,8,9\).  In particular, the CAP H/P/F boundaries are not
indexed by the \(6,4,5\) straight coarse sides used by the original affine
H/P/F recipe.

`HatHull/CAPSourceDisplacementTable.lean` and
`HatHull/CAPPlacementInterpreter.lean` now close that finite calibration.
For an occurrence, the BGS displacement is
\[
d=\operatorname{childCP}-\eta\,\operatorname{parentCP}
\]
in the parent reference orientation.  The former module transcribes all 22
such reference-orientation occurrences in exact
\[
Q(a,b;c,d)=\frac{\sqrt3}{2}(a+b\phi)
 +\frac{i}{2}(c+d\phi)
\]
coordinates and as integral \(\mathbb Z[\xi,\phi]\) hierarchy digits.  The
integral table is the primary executable hierarchy data and its realization
equation is definitional.  The phase is authenticated independently by the
colored-edge ordering and printed \(\sigma_2\) substitution matrix: the
uncolored H outline alone has threefold symmetry and cannot distinguish
orientations \(o,o+2,o+4\).

The latter module groups the elementary CAP paths into the official coarse sides,
executes all 29 official rigid placements exactly, and cross-authenticates
every selected occurrence.  Child types and relative orientations agree
with the source substitution, all children of each H/T/P/F parent reconstruct
one common inflated parent control point, and Lean proves the exact equation
\[
\operatorname{childCP}
 =\eta\,\operatorname{parentCP}
   +R_{\operatorname{parent}}d
\]
for all 22 occurrences.  Thus the finite \(D_{ij}\) occurrence ledger,
parent anchors, orientation calibration, and placement interpreter are now
complete.  No floating-point geometry enters these proofs.  The
human-readable \(Q(a,b;c,d)\) equality and exhaustive 29-placement
cross-check are isolated finite native-evaluation certificates.  The later
hierarchy recurrence reduces through the integral digit table and does not
depend on those certificates; the axiom audit records this boundary
explicitly.

`HatHull/CAPMinkowskiTorus.lean` advances the source calculation one layer
further.  It constructs the joint physical/internal four-real-coordinate
embedding, proves that it is injective, realizes the published four
integral basis vectors as an explicit additive equivalence with the whole
CAP coefficient carrier, and constructs
the exact integral dual pairing whose physical projection is
\((2i/\sqrt{15})\mathbb Z[\xi,\phi]\).  Its quotient is currently an
algebraic quotient only.

`HatHull/CAPMinkowskiDeterminant.lean` proves that the four published
Minkowski images are a real basis: their \(4\times4\) matrix has determinant
\(+15/4\), absolute determinant \(15/4\), induces a real-linear
equivalence, and spans all of \(\mathbb R^4\).

`HatHull/CAPMinkowskiTopologicalLattice.lean` now packages that integer
image as a genuine discrete, full-rank \(\mathbb Z\)-lattice, proves it is
exactly the earlier range-defined subgroup and is linearly equivalent to
the standard integer lattice, and gives it rank four.  The subgroup is
closed, and its quotient is proved to be a compact topological additive
group with a continuous, open, surjective quotient map.  This completes the
topological torus itself; identifying it as a factor of the completed CAP
hull remains separate.

`HatHull/CAPCutAndProjectDensity.lean` proves the other two algebraic-
topological axioms of the published cut-and-project scheme.  Both conjugate
quadratic roots are irrational; the images
\(\mathbb Z+\mathbb Z\eta_\pm\) are dense in \(\mathbb R\); and the two
independent \(1,\xi\) channels remain dense after the exact triangular
physical and internal coordinate changes.  Consequently both projections
of the genuine CAP Minkowski lattice are dense in \(\mathbb R^2\).
No window, hull, model-set equality, or spectral conclusion is used.

`HatHull/CAPMinkowskiDualRealization.lean` completes the character side of
the compact torus.  It constructs the continuous inclusion of the physical
plane, the induced canonical torus shift, and continuous complex characters
from every normalized CAP dual coefficient.  Coefficient addition becomes
pointwise character multiplication, and evaluation on a physical
translation is proved exactly equal to
\(\exp(2\pi i\langle k,x\rangle)\).  Thus the previously abstract
`NormalizedCAPDualRealization` is now concrete for any hull factor using
this canonical shift.  This result supplies the torus characters; it does
not construct the hull-to-torus factor itself.

`HatHull/CAPMinkowskiShiftDensity.lean` proves that this canonical
physical \(\mathbb R^2\)-shift is dense in the compact torus.  The proof
uses the already-established density of the lattice's internal projection
and reduces every joint physical/internal approximation modulo the genuine
CAP lattice to a purely physical representative.  Consequently, any
continuous equivariant map from a nonempty compact CAP hull to this torus is
automatically surjective.  The remaining factor obligation is therefore
only to construct the compact hull and one continuous equivariant torus
coordinate map; onto-ness no longer has to be proved separately.

`HatHull/CAPHierarchyTransversal.lean` constructs the rooted hierarchy
transversal directly from the 22 legal typed CAP child occurrences.  It is
the closed inverse-limit language of infinite legal child addresses over a
22-letter finite discrete alphabet, hence is nonempty and compact.  Its
finite-depth cylinders are clopen, its legal observations have finite range,
and the address model is explicitly equivalent to the existing coherent
hierarchy-branch model.  Dropping the first hierarchy letter gives a
continuous one-sided shift.  The module also constructs the unconditional
product of this transversal with the CAP Minkowski torus, but proves why
that product is not yet the physical hull: physical translation changes
only the torus coordinate and freezes the hierarchy address.

`HatHull/CAPTransversalNoGo.lean` sharpens this boundary to a theorem.
The hierarchy-address transversal is totally disconnected, while the
physical translation plane is connected.  Every continuous map from
\(\mathbb R^2\) into the address space is therefore constant.  In particular,
every continuous plane action placed directly on `CAPHierarchyAddress` is
pointwise trivial.  A nontrivial physical CAP hull cannot be obtained by
adding a better rerooting function to the address carrier alone: it must
retain a continuous puncture/origin coordinate, for example as a suspension
of the transversal or as the local-pattern orbit closure of an exact CAP
tiling.

`HatHull/CAPHierarchyDigits.lean` joins the two completed finite layers.
Every one of the 22 hierarchy letters is definitionally identified with one
source occurrence and carries its exact relative orientation and integral
\(\mathbb Z[\xi,\phi]\) displacement digit.  For every finite legal
coarse-to-fine address, Lean constructs the cumulative orientation and
root-to-terminal displacement and proves the exact recurrence
\[
D_{n+1}=\eta D_n+\xi^{O_n}d_n.
\]
The corresponding physical equation—inflating the old displacement and
adding the newly rotated source displacement—is proved from the source
realization theorem.  This supplies the exact finite hierarchy geometry
needed by a suspension or orbit-closure construction; it does not by itself
create the infinite physical hull.

`HatHull/CAPPointedPatchTower.lean` recursively expands the authenticated
source table into exact finite control-point patches.  Occurrences are
indexed by dependent child paths rather than by their coordinates, so
distinct tiles are retained even when their control points coincide.  Lean
proves the depth-zero and successor placement laws, terminal metatile and
orientation, finite occurrence lists and support, append/truncate refinement
in both directions, injective first-child embeddings, exact successor
decomposition, and retention of all 22 first-generation occurrences.  This
closes the finite substitution/control-point tower.  A point set alone does
not prove polygonal nonoverlap, plane coverage, border forcing, or
recognizability.

The same module cross-checks every dependent child path against the
independently defined hierarchy ledger.  Path truncation is prefix
restriction, terminal types and final letters agree, and the full pointed
state equals `compatibleHierarchyState`; its orientation and integral
control point are therefore exactly the earlier cumulative orientation and
re-rooted displacement.

`HatHull/CAPPolygonalSupportBoundary.lean` checks which geometric support
claim is actually available.  Exact shoelace arithmetic recovers all four
published polygonal CAP areas, but those areas fail the stone-inflation
identity for every parent type.  The exact mismatch is nonzero, so the
declared child polygons cannot be a pairwise interior-disjoint union of an
`η`-inflated polygonal parent.  This is not a defect in the construction:
the source explicitly says that polygonal CAP is geometric but non-stone
and that an MLD fractile realization supplies the stone inflation.  The
module still constructs the complete exact polygonal boundary of every
dependent occurrence.  The finite area equalities are isolated native
symbolic certificates; a stone proof requires the ordered fractal-edge IFS,
not just the AP incidence counts.

`HatHull/CAPInfinitePointPatch.lean` selects the source-authenticated fixed
`H⁰` occurrence (slot one, with unchanged type, orientation, and integral
control point).  The resulting finite pointed supports are literally nested,
not merely translated copies.  Their increasing union is an explicit
nonempty infinite CAP source point patch, and every point/tile record in it
has a finite dependent occurrence certificate.  Point support still does
not prove that the associated polygons form a locally finite, nonoverlapping
cover of the plane, so the module does not promote this union to the physical
tiling hull.

`HatHull/CAPInfiniteOccurrenceTower.lean` retains dependent occurrence
addresses rather than collapsing coincident control points.  Prefixing the
source-authenticated fixed `H⁰` child embeds every depth-\(n\) occurrence
layer into depth \(n+1\), while an alternative first `H⁰` child lies outside
that image.  Consequently the occurrence cardinality grows strictly at
every level, is at least \(n+1\) at depth \(n\), and has no finite uniform
bound.  This proves genuine infinitude of the substitution occurrence tower,
but still makes no claim about polygonal coverage, local finiteness, or
recognizability.

`HatHull/CAPOrientedOccurrenceSubstitution.lean` colours every dependent
occurrence by its terminal metatile and exact sixfold orientation.  It audits
the paper's target-first \(D_{\mathrm{target},\mathrm{source}}\) convention
against the repository's source-edge/target-edge convention and proves an
exact multiplicity-preserving equivalence between all source-colour child
fibres at depth \(n\) and all target-colour occurrences at depth \(n+1\).
This is the full 24-colour substitution equation at occurrence level.  It
does not identify coincident points or infer a planar tiling.

`HatHull/CAPInternalHierarchyPhase.lean` passes that exact digit system
through the published star projection.  CAP inflation becomes multiplication
by the contracting conjugate root
\(\eta_-=(3-\sqrt5)/2\), with \(0<\eta_-<1\).  The direct star image of the
finite re-rooting ledger obeys
\[
x_{n+1}=\eta_-x_n+d_n^\star.
\]
Separately, the forward contracting series
\[
\sum_{n\ge0}\eta_-^n d_n^\star
\]
is proved uniformly convergent on the whole hierarchy transversal.  Its
limit is continuous and its error after depth \(n\) is bounded explicitly
by \(B\eta_-^n/(1-\eta_-)\), where \(B\) is the exact maximum over the
finite \(6\times22\) oriented digit alphabet.  The module keeps the
newest-digit-first ledger and the convergent forward series distinct: an
arbitrary affine recurrence \(x_{n+1}=\eta_-x_n+d_n^\star\) need not itself
converge.  This phase belongs to the coarse-to-fine refinement address and
is not silently identified with a pointed tile's outward ancestry.

`HatHull/CAPInternalWindowIFS.lean` uses the same authenticated integral
digits to construct the published 24-state graph-directed internal system.
Every oriented target class has an incoming occurrence, each edge acts by
\[
y\longmapsto \eta_-y+d^\star,
\]
and the induced Hutchinson operator on families of nonempty compact subsets
is \(\eta_-\)-Lipschitz in the sup Hausdorff metric.  Banach's theorem
therefore supplies a unique nonempty compact family satisfying the exact
window set equation.  This is the compact-attractor theorem only: it does
not itself imply interior disjointness, nonempty interiors, boundary measure
zero, regularity, or equality with the physical control-point model sets.
Later modules prove interior disjointness unconditionally and prove the
interior, regularity, and deleted-cylinder boundary conclusions from one
seed interior; physical model-set equality remains separate.

`HatHull/CAPInternalWindowCoding.lean` proves that this graph direction is
exactly the direction of outward supertile ancestry.  Every legal backward
edge address has a summable star-translation code, obeys the exact affine
one-step equation, and is the limit of finite points already lying in the
appropriate compact component.  Hence every canonical outward ancestry phase
belongs to its exact component of `capInternalWindows`.  Conversely, every
point of every compact component admits a legal backward address: iterated
predecessors give a finite code plus a uniformly bounded residual, contraction
forces that residual to zero, and the infinite code reconstructs the point.
Thus each component is exactly the range of its legal symbolic codes.
Addresses need not be unique; window regularity and physical model-set
identification are not inferred.

`HatHull/CAPTotalInternalWindow.lean` packages the finite union of all
twenty-four compact components as one nonempty compact set.  It proves the
exact all-edge fixed equation, contains every component and every canonical
ancestry phase, and is closed and bounded.  This total abstract attractor is
not yet identified with the published regular hexagon.

`HatHull/CAPModelSetInclusion.lean` defines the exact total-window model set
as the physical projections of rank-four CAP coefficients whose star
projections lie in that total compact attractor.  The authenticated fixed
zero `H⁰` child supplies an explicit infinite backward address.  Prepending
the exact oriented source edge after every finite descendant step produces a
legal address with phase exactly equal to the descendant control
coefficient's star projection.  Consequently every coefficient in the
increasing fixed-`H⁰` occurrence support lies in its exact oriented window
component, and its physical Minkowski projection lies in the total-window
model set.  This is a one-way support inclusion only; reverse inclusion,
relative or natural density, coverage, recognizability, and physical-hull
identification are not inferred.

`HatHull/CAPModelSetLocalFiniteness.lean` closes local finiteness without
assuming physical-hull equality.  Physical boundedness alone is insufficient
because the coefficient projection is dense.  Compactness of the internal
window supplies a simultaneous internal bound, and the genuine rank-four
Minkowski lattice has only finitely many coefficients in that joint bounded
region.  Hence the total-window model set meets every physical closed ball
in a finite set.

`HatHull/CAPModelSetTopology.lean` derives the exact unconditional
topological consequences of that result.  Every compact physical set meets
the model set finitely; hence the model set has no accumulation point and is
both closed and discrete.  Its integer-radius closed-ball exhaustion is a
countable union of finite sets, so it is countable.  These conclusions do not
imply uniform discreteness, relative density, the Delone property, reverse
support inclusion, coverage, recognizability, or physical-hull equality.

`HatHull/CAPModelSetUnbounded.lean` proves that this locally finite discrete
model set is nevertheless unbounded.  An exact occurrence family takes the
alternative source-authenticated `H⁰` child once and appends the fixed `H⁰`
child forever after.  The zero fixed-child displacement makes its coefficient
equal to the expanding CAP inflation applied repeatedly to one explicit
nonzero digit.  Physical projection intertwines that inflation with scalar
`η₊ > 1`, so the sequence norms diverge.  Every term is independently
certified to lie in the increasing fixed-`H⁰` support and hence in the
total-window model set.  This proves spatial unboundedness without relative
density, reverse inclusion, coverage, recognizability, or hull identification.

`HatHull/CAPMinkowskiCoarseRounding.lean` proves the coarse half of the
model-set covering argument directly in the published rank-four Minkowski
lattice.  Flooring the four exact real-basis coordinates of a physical point
produces a genuine CAP coefficient.  Both its physical error and its internal
coordinate are bounded by the same source-derived fundamental-parallelepiped
radius, uniformly over the entire physical plane.

`HatHull/CAPModelSetRelativeDensity.lean` completes the second half from
exactly one geometric input: a positive-radius closed internal ball contained
in the canonical total CAP window.  Dense star
projection gives an open correction region for every CAP coefficient.
Compactness of the bounded coarse-residual ball extracts finitely many such
corrections, and the finite sum of their physical norms supplies one uniform
covering radius.  Lean then proves that every physical point is within that
radius of the total-window model set and also packages the equivalent compact
closed-ball translate covering (syndeticity).  The concrete source-triangle
certificate in
`CAPFWindowFirstPassageTriangleConcreteConsequences.lean` now supplies that
ball, so the canonical total-window model set is concretely relatively dense
and syndetic.  No reverse support inclusion, recognizability, natural-density
formula, or physical-hull equality follows from this theorem.

`HatHull/CAPModelSetUniformDiscreteness.lean` proves the complementary
separation theorem without a seed assumption.  The difference of two
window-selected coefficients has uniformly bounded star coordinate.  Among
those differences whose physical norm is at most one, joint Minkowski
discreteness leaves only finitely many possibilities; their nonzero physical
norms therefore have one positive minimum.  The total-window model set is
uniformly discrete unconditionally.  Together with the concrete
source-triangle ball certificate, this now proves the full Delone property.

`HatHull/CAPInternalWindowRotation.lean` proves that the abstract window
family inherits the exact sixfold symmetry of the authenticated occurrence
table.  Rotating every parent orientation in a legal backward address rotates
every exact star digit and hence its convergent code.  Therefore star rotation
maps each compact component exactly onto the correspondingly rotated
component.  This is an address-level covariance theorem; it does not use or
infer a physical hull, density, boundary, or model-set result.

`HatHull/CAPWindowPrimitivity.lean` proves constructively that the exact
24-colour source graph is strongly connected.  Explicit typed paths join
every ordered pair in at most twelve edges.  Each edge affine map is a
homeomorphism, so nonempty interior propagates along every path.  The concrete
filled source triangle now supplies the seed, proving nonempty interior in all
twenty-four components.

`HatHull/CAPWindowGraphPrimitive.lean` strengthens this to primitivity in
the literal common-exponent sense.  The orientation-preserving fixed
\(H(o)\to H(o)\) occurrence is authenticated from source slot one and pads
the constructive paths.  Every ordered pair of the 24 classes is therefore
joined by a typed path of exactly twelve edges.

`HatHull/CAPWindowSeedInteriorCertificate.lean` closes the logical
propagation gap without treating the published picture as data.  A Baire
argument proves that nonempty interior of the finite total window forces
interior in some component, hence—by primitivity—in every component.  It
also supplies two exact non-circular certificate interfaces: either prove
one positive-radius closed ball lies in the total window, or supply an
independent compact 24-region family satisfying the exact IFS and containing
one seed ball.  The frontier-only exact replay below now supplies the first
certificate through the source-triangle construction.

`HatHull/CAPWindowTopologicalRegularity.lean` closes the generic
topological-regularity argument conditional only on that one concrete seed.
Every finite CAP word is proved to be an open affine map.  Uniformly shrinking
prefix cylinders then carry an interior point from their terminal component
to an interior point arbitrarily close to any chosen point in their initial
component.  Graph primitivity propagates one seed interior to every
component, and Lean concludes
\[
  \overline{\operatorname{int} W_i}=W_i
\]
for all twenty-four components.  Passing through the finite component union
also gives
\[
  \overline{\operatorname{int} W_{\mathrm{total}}}
  =W_{\mathrm{total}}.
\]
The concrete source-triangle seed is now supplied, so these component and
total-window regularity conclusions are instantiated unconditionally within
the CAP source model.

`HatHull/CAPFWindowTriangleVertices.lean` now reconstructs three exact
eventually-periodic source addresses in the oriented \(F^0\) window.  Their
star coordinates are proved to be genuine window members, their exact area
determinant is
\[
\sqrt3\,(-3+9\eta_-)>0,
\]
and their affine span is the whole internal plane.  Hence their convex hull
has nonempty interior.  The later exact triangle-bad construction and the
successful frontier replay now prove the literal filled triangle inclusion
and, through first-return uniqueness, the exact equality of that triangle
with \(W_{F^0}\).

`HatHull/CAPFWindowRenewalPolynomial.lean`,
`HatHull/CAPFWindowRenewalCounts.lean`, and
`HatHull/CAPFWindowRenewalGeneratingFunction.lean` now connect the
authenticated twenty-four-state occurrence graph to the exact algebraic
endpoint of the countably infinite \(F^0\) first-return program.  The first
five positive return counts are proved to be
\[
1,\ 2,\ 14,\ 90,\ 582,
\]
and a staged eight-observation certificate proves at every subsequent depth
the order-four recurrence whose rational generating-function numerator is
\[
t-6t^2+9t^3-8t^4+t^5
\]
and denominator
\[
1-8t+11t^2-8t^3+t^4.
\]
At \(t=\eta_-^2\), the Hat identity \(t^2-7t+1=0\) makes these expressions
equal, while Lean also proves their common value is strictly positive.
The finite identity is also proved exactly:
\[
 D(t)S_{n+5}(t)=P(t)+\operatorname{Tail}_n(t).
\]
At \(t=\eta_-^2\), this becomes
\[
 S_{n+5}(\eta_-^2)-1=
 \operatorname{Tail}_n(\eta_-^2)/D(\eta_-^2).
\]
`HatHull/CAPFWindowRenewalTailDecay.lean` supplies an explicit positive
integral super-eigenvector proving
\[
 2^n v_n(s)\le 13^n w(s),
 \qquad (13/2)\eta_-^2<1.
\]
It follows that every boundary monomial and the explicit four-term tail tend
to zero.  Lean therefore proves that the renewal partial sums tend to one and
that the complete first-return area series has both `HasSum 1` and `tsum = 1`.
The infinite analytic evaluation is now unconditional.

`HatHull/CAPFWindowFirstReturnCounting.lean` closes the exact combinatorial
bridge between that recurrence and the geometric word family.  It constructs
a finite type of depth-\(n\) dependent first-passage words and proves its
cardinality is precisely the corresponding renewal-state coordinate.  For
the distinguished component, the number of actual depth-\(n\) first-return
words is therefore exactly `firstReturnCountAtDepth n`.

`HatHull/CAPFWindowRenewalMarkov.lean` independently normalizes the exact
reverse occurrence graph by the proved positive Perron weights.  Lean proves
that every backward transition row sums to one, gives an exact telescoping
formula for every typed reverse-path probability, and uses the authenticated
common exponent-twelve primitive paths to obtain one uniform positive
twelve-step route from every state into \(F^0\).  The complementary
twelve-step escape factor is proved to lie in \([0,1)\), and its powers
converge to zero.  The concrete survivor-set argument below now connects
this block contraction to the actual non-return-cylinder measure
decomposition.

`HatHull/CAPFWindowFirstReturnWindowSeparation.lean` independently lifts the
unconditional one-step PF slack-cancellation theorem through arbitrary
first-return words.  Distinct first-return cylinders made from the *actual
CAP windows* have disjoint interiors and planar-null intersections.  The
canonical \(F^0\) window is decomposed exactly into the union of these
finite-return cylinders and a non-return tail.
`HatHull/CAPFWindowNonreturnTailNull.lean` then constructs the nested
geometric survivor sets of points avoiding \(F^0\), bounds their areas by the
proved twelve-step escape contraction, and proves the exact non-return tail
has planar volume zero.  Thus genuine finite returns exhaust the actual
\(F^0\) window almost everywhere.

`HatHull/CAPFWindowReturnAttractorUniqueness.lean` strengthens this
measure statement to an exact topological one.  Lean proves that the closure
of the union of genuine finite first-return cylinders is precisely the
actual \(F^0\) window, including points whose original address never returns.
It also proves a general Hausdorff contraction theorem for the closed
Hutchinson operator and specializes it to show that \(W_{F^0}\) is the unique
nonempty compact fixed point of the genuine first-return operator.  Thus a
compact source-triangle candidate will equal the actual window as soon as it
is proved invariant under that same operator; no separate density or
uniqueness premise is needed.

`HatHull/CAPFWindowTriangleReturnCover.lean` now closes every analytic and
measure-theoretic part of that larger-carrier argument.  It proves the exact
area of each genuine first-return source-triangle cylinder, groups the
dependent word family by depth using the exact cardinality theorem, and
derives the unconditional countable identity
\[
 \sum_{w\ {\rm first\ return}}
   \operatorname{area}(T_w)=\operatorname{area}(T).
\]
If distinct genuine first-return triangle interiors are disjoint, their
union consequently has full measure and dense closure in the source
triangle.  A separate maximum-distance contraction argument then forces the
actual invariant \(F^0\) window to equal that triangle.  The exact all-depth
proposition `FirstReturnInteriorSeparation` is reduced by the triangle-bad
construction below to a finite forward audit, and that audit is now
certified.  No convergence, counting, attractor-density, uniqueness, volume,
additional seed assumption, or unbounded word-depth search remains.

`HatHull/CAPFWindowModelSetConsequences.lean` closes the downstream
dependency chain.  From the filled-triangle certificate, Lean chooses an
actual \(F^0\) interior point and open radius, halves the radius to obtain a
closed ball, and embeds that ball into the total window.  The existing
cut-and-project theorems then give relative density, syndeticity, and—using
unconditional uniform discreteness—the full Delone property.
`CAPFWindowFirstPassageTriangleConcreteConsequences.lean` now instantiates
this complete symbolic chain from the certified exact forward carrier.

`HatHull/CAPFWindowFirstReturnTopology.lean`,
`HatHull/CAPFWindowFirstReturnPacking.lean`, and
`HatHull/CAPFWindowFirstReturnPackingSharp.lean` put that last input in an
exact affine-simplex normal form.  Every return map is a homeomorphism, its
three lower barycentric coordinates sum to
\(1-\eta_-^{|w|}\), and for two return words \(u,v\) the sharp packing
condition is equivalent to
\[
 \sum_{i=0}^{2}|\ell_i(u)-\ell_i(v)|
 \ge \eta_-^{|u|}+\eta_-^{|v|}.
\]
The converse simplex calculation is now formalized as well: this inequality
holds if and only if the two open return triangles are disjoint.  Thus the
algebraic packing proposition and `FirstReturnInteriorSeparation` are
equivalent, not merely related by a one-way sufficient bound.

`HatHull/CAPFWindowFirstReturnPackingReduction.lean` then proves that any
common incoming prefix multiplies both sides of this inequality by exactly
\(\eta_-\).  Structural induction removes every shared prefix, reducing the
entire countable theorem to pairs whose first occurrence edges differ.
`HatHull/CAPFWindowSynchronousContactFinite.lean` and
`HatHull/CAPFWindowAsynchronousContactFinite.lean` resolve the accompanying
coefficient-growth issue.  Equal-depth contacts descend to a finite set of
rank-four terminal shifts.  For unequal depths, descent stops as soon as one
word is exhausted; geometric-series bounds on every residual cylinder give
the same finite-shift conclusion.  The specialization preserves the genuine
first-passage condition—its residual word still ends at \(F^0\) without an
intermediate \(F^0\) visit.

`HatHull/CAPFWindowFiniteTerminalPacking.lean` turns this reduction into an
actual finite terminal type: a finite supported rank-four shift, two active
component colours, and the exhausted side.  A strict failure of the
normalized \(L^1\) inequality now constructs an explicit common interior
point, paired descent carries that point to a terminal state, and the exact
finite terminal no-contact certificate implies the full all-depth packing
theorem.  `HatHull/CAPFWindowTerminalCertificateConsequences.lean` packages
the complete downstream implication from that one certificate through
triangle fill, volume normalization, a positive total-window ball, relative
density, syndeticity, and the Delone property.

`HatHull/CAPFWindowFirstPassageTerminalPacking.lean` sharpens this interface
after auditing the reachability label.  The earlier
`DivergentPairedReachable` relation was a safe over-approximation: once one
side had returned to \(F^0\), its inductive step still allowed both sides to
continue.  The new `FirstPassageDivergentReachable` relation permits a paired
step only while both current colours are nonterminal, so descent stops at the
first exhaustion exactly as the authenticated first-passage words do.  Lean
reproves the complete interior-contact descent on this smaller carrier and
shows that the strictly weaker exact stopped certificate still implies the
full all-depth packing theorem.
`HatHull/CAPFWindowFirstPassageCertificateConsequences.lean` then propagates
that sharper certificate through the same triangle-fill, volume,
positive-ball, relative-density, syndeticity, and Delone chain.

`HatHull/CAPFWindowFiniteTerminalSetCertificate.lean`,
`HatHull/CAPFWindowFiniteTerminalSeparatorCertificate.lean`,
`HatHull/CAPFWindowFiniteTerminalHexCertificate.lean`, and
`HatHull/CAPFWindowFiniteTerminalHexTable.lean` made the finite proof
workload explicit.  The residual first-passage language is handled by
a well-founded finite-state rank induction; the authenticated six-direction
CAP Bellman bounds close every finishing and non-finishing residual-edge
obligation uniformly.  The later triangle-bad certificate replaces the
insufficient generic six-direction table by an exact source-triangle
residual test on the legitimately reachable stopped states.  Separately,
`HatHull/CAPFWindowFirstDivergentPacking.lean` proves six of the twenty-eight
unordered \(F^0\) head pairs at every subordinate depth by exact support
separation.

`HatHull/CAPFWindowFiniteTerminalHexTableObstruction.lean` records an
important scope correction.  A table over the entire ambient terminal
subtype cannot exist: that subtype contains the zero-shift source/source
state, for which no strict support direction can separate a triangle from
itself.  This does not obstruct the packing theorem; it proves that the
finite table must be indexed by exact stopped first-passage reachability,
rather than by every finite-word-supported shift.
`HatHull/CAPFWindowFirstPassageTerminalHexTable.lean` now constructs that
exact semantic finite cover and proves the full implication from a sharp
six-direction gap table to all-depth packing.  It also proves that an
unequal one-edge return cannot create the zero-shift \(F^0/F^0\) state.
At that stage the remaining zero-state issue was precisely the longer-path
collision proposition `FirstPassageZeroCollisionFree`; local occurrence
injectivity alone does not silently discharge it.
`HatHull/CAPFWindowFirstPassageZeroCollision.lean` removes any ambiguity in
that proposition.  It constructs the two exact stopped occurrence paths,
defines their normalized rank-four CAP codes, and proves that the contact
shift is literally the right code minus the left code.  Hence
`FirstPassageZeroCollisionFree` is equivalent to the absence of a bounded
divergent first-passage pair with equal exact code.  This made the zero-state
entry an explicit coefficient singular-pair theorem, rather
than an unspecified geometric or computational search.
`HatHull/CAPFWindowFirstPassageCodeInjectivity.lean` removes the remaining
normalization layer from that statement.  It reconstructs both stopped paths
as ordinary equal-depth typed CAP words, proves that inflating each normalized
terminal code recovers its exact `windowWordCoefficient`, and concludes
\[
  \texttt{FirstPassageZeroCollisionFree}
  \quad\Longleftrightarrow\quad
  \text{finite-word CAP coefficient coding is injective on the stopped
  divergent first-passage language}.
\]
Thus the then-missing theorem was stated directly in the authenticated
integral occurrence coordinates.

`HatHull/CAPFWindowFirstPassageCodeSeparation.lean` supplies the geometric
separation mechanism behind that algebraic statement.  Distinct stopped
Hat paths have disjoint cylinder interiors at every depth; equal integral
codes induce the same affine action and hence the same cylinder.  Therefore
nonempty interior of the canonical \(F^0\) window implies finite-word code
injectivity and exact zero-collision freedom.  This implication is useful
but cannot itself finish the present route by assuming the source-triangle
fill certificate, because that fill is one of the consequences being derived
from packing.

`HatHull/CAPFWindowFirstPassageRecognizability.lean` supplies the independent
symbolic route.  It first proves why an ordinary base-\(\eta\) residue
argument cannot recognize the first digit: Hat inflation is a unit in the
exact CAP ring, so every coefficient is divisible by \(\eta\).  It then
isolates the correct desubstitution theorem: at fixed depth and typed
endpoints, the exact rank-four coefficient determines the first incoming
occurrence.  Either this proposition or a constructive decoder for it
implies stopped finite-word injectivity and zero-collision freedom at every
depth.  The current authenticated source table proves one-step occurrence
signature injectivity, but does not yet construct this whole-word decoder;
that is precisely the independent recognizability obligation.

`HatHull/CAPFWindowCollisionCarryBounds.lean`,
`HatHull/CAPFWindowJointCarryEnergyBound.lean`, and
`HatHull/CAPFWindowFirstPassageCarryTable.lean` now close the injectivity
obligation by a different, exact route.  Forward first-passage carries have
expanding-coordinate radius \(<28\), while carries that can return to zero
have conjugate-coordinate radius \(<7\).  Thus both integral Minkowski
energies are at most \(28^2+7^2=833\).  The resulting exact
12,990-state reverse carry automaton stabilizes after seven closure rounds,
contains the zero terminal state, is
closed under every admissible reverse transition in that energy carrier,
and contains no unequal first-edge state.  Lean therefore proves
`firstPassageFiniteWordCodeInjective_exactCarry` and
`firstPassageZeroCollisionFree_exactCarry` at every word depth.  This is a
finite certificate plus a symbolic all-depth invariant, not a sampled-depth
search.

`HatHull/CAPFWindowFirstPassageOffDiagonalCertificate.lean` remains a valid
composition theorem, but its proposed single-support premise is now known to
be too strong.  The exact obstruction is formalized in
`HatHull/CAPFWindowFirstPassageOffDiagonalCertificateObstruction.lean`.
The distinct one-step edges \(H^1/\mathrm{slot}\,2\) and
\(F^0/\mathrm{slot}\,1\) have the same target and the same integral CAP
digit.  They produce the genuinely reachable one-sided terminal state
\((0,H^1,F^0,\mathrm{right})\), yet none of the six individual CAP support
normals supplies the required strict gap.  Consequently neither the ambient
off-zero table nor the reachability-pruned six-direction table can exist.
This does not refute triangle packing: it proves that the terminal argument
must retain more of the residual language and use a multi-facet,
barycentric, or equivalent quantitative code separator rather than one
hexagonal support normal per shift/side key.  The exact source-triangle
construction below is the current candidate for doing precisely that.

`HatHull/CAPFWindowFirstPassageTriangleBadStateTable.lean` and
`HatHull/CAPFWindowFirstPassageTriangleSupportInverse.lean` provide the
symbolic all-depth reduction for that sharper separator.  The exact Boolean
test compares stopped residual triangles in the three native source-triangle
normals.  Failure of every exact terminal gap forces each contracting
Minkowski coordinate to have absolute value below 7.  A reverse
`TriangleBadCoreachable` induction propagates this bound through every
possible earlier prefix.  Combining it with the independently proved
forward expanding-coordinate bound below 28 confines every hypothetical
reachable bad prefix to the finite integral energy carrier

\[
  28^2+7^2=833.
\]

This reduction is symbolic and has no word-depth cutoff.  Its energy bound
does inherit the existing native certificates for the authenticated
132-edge digit facts; the separate support-inverse derivation itself is
kernel checked apart from the standard quotient/classical axioms.

`HatHull/CAPFWindowFirstPassageTriangleForwardTable.lean` preserves the finite
six-round carrier definition that was used for an earlier quantitative
cross-check.  That check reached 1,068,046 states, but its expensive
`native_decide` replay is no longer part of the active build.  The retired
certificate and consequence modules are preserved under
`archive/obsolete_million_state_frontier/` with `.lean.disabled` suffixes.

The active route is symbolic.  In particular,
`CAPFrontierProductiveBranchClosureExact.lean` proves productive branch
closure directly from the physical envelope and contraction inequalities,
without enumerating the million-state carrier.  The finite table remains
available as derivation history and as an optional independent quantitative
cross-check, not as a dependency of the EEP proof build.

Finally,
`HatHull/CAPFWindowFirstPassageTriangleBadStateIntegration.lean` proves in
the kernel that every accepted exact Boolean comparison is the corresponding
strict real triangle separation and converts terminal coverage into the
sharp normalized barycentric inequality.
The former concrete million-state consequence bundle is archived with its
certificate.  Current geometric consequences are obtained through the
symbolic CAP contact, window, and branch-closure modules imported by
`NativeEEP.lean`.

Two tempting shortcuts are now sharply separated from this surviving route.
`HatHull/CAPFWindowUpperRegionSiblingCounterexample.lean` gives two distinct
authenticated branches whose coarse three-half-space Bellman surrogate
images coincide with positive interior, proving that the old 24-state upper
regions are too coarse for sibling separation.
`HatHull/CAPFWindowVolumeRigidity.lean` and
`HatHull/CAPFWindowPackingVolumeEquivalence.lean` prove
\[
 W_{F^0}=T_{F^0}
 \quad\Longleftrightarrow\quad
 \operatorname{area}(W_{F^0})
   =\operatorname{area}(T_{F^0}),
\]
but the existing homogeneous component-volume equations do not fix this
absolute scalar.  In fact the scalar identity is equivalent to the packing
theorem in the present development, so it is not an independent shortcut.
The global stopped-code separation theorem and the geometric terminal theorem
are now both complete.  The former finite strict-gap table could not supply
the latter: Lean's reachable \(H^1/F^0\) witness proves that no single one of
the six hexagonal normals works there.  The successful replacement retains
the full stopped residual state, uses exact source-triangle comparisons, and
combines a symbolic all-depth invariant with the certified finite carrier.
The all-depth carry bound, zero-collision theorem, renewal identities, and
compactness arguments are reused rather than recomputed.

`HatHull/CAPWindowContactScaffold.lean` begins the exact boundary-contact
reduction.  A contact retains its full rank-four CAP coefficient—not merely
the dense internal projection—and genuine overlaps descend by
\[
z'=\eta^{-1}(z+d_f-d_e).
\]
Lean proves the recurrence, proves that joint physical/internal bounds cut
out only finitely many coefficient and typed-contact states using
discreteness of the full Minkowski lattice, and derives the internal bound
automatically from compactness.  For the source-triangle first-return branch,
the uniform physical bound and both synchronous and asynchronous finite-shift
reductions are now proved in the modules above.  The broader full-window
frontier analysis now has exact sibling/component classification and forward
closure for the conservative common-closed-ball support envelope.  These are
not literal polygonal or fractile contact theorems.  The strict
frontier-dimension result proceeds independently by deleted cylinders.

`HatHull/CAPRegularHexagonCandidate.lean` constructs the published outer
hexagon in exact CAP internal coordinates rather than importing it from the
figure.  Six half-planes and six algebraic vertices define a centered
flat-topped regular hexagon of edge length \(\phi\).  Lean proves
nonemptiness, compactness, convexity, a concrete open neighborhood of zero,
sixfold star-rotation invariance, and equality of its standard area
expression with the density ledger's `capTotalWindowAreaExpression`.
Equality between this exact candidate and the abstract total IFS attractor
remains explicitly isolated.

`HatHull/CAPRegularHexagonUpperBound.lean` closes the total upper-inclusion
side exactly.  A source-derived six-support Bellman table is proved for all
twenty-two reference occurrences and transported through all orientations.
Address-series telescoping then places every component window in its
certified six-half-plane polyhedron, and every such component—and therefore
`capTotalInternalWindow`—inside the exact centered edge-\(\phi\) regular
hexagon.  The same file proves an equally important obstruction: an explicit
vertex of the reference \(H^0\) Bellman polyhedron belongs to that certified
polyhedron but lies in none of its eight incoming affine images.  Thus the
componentwise Bellman polyhedra are strict upper certificates; naïve reverse
inclusion obtained by declaring them to be the exact component attractors is
formally ruled out.  This does **not** rule out total-window equality.  With
upper inclusion complete, exact equality is reduced to an independently
proved total-attractor equal-volume theorem—or, equivalently for this
purpose, a direct lower inclusion.

`HatHull/CAPWindowMeasureRigidity.lean` closes the final set-theoretic step
of the density route.  The regular hexagon is proved to be exactly the
closure of its interior, and Lean proves that any closed subset of it with
the same planar Lebesgue measure is literally the whole hexagon.  Since the
attractor upper inclusion is now proved, an independently proved equality of
the total-attractor volume with the already evaluated hexagon volume will
yield literal set equality, not merely equality modulo a null set.

`HatHull/CAPRegularHexagonArea.lean` proves that area equality for the
candidate itself using actual planar Lebesgue measure.  The exact hexagon is
decomposed into three measurable vertical regions, their pairwise overlap is
proved null, and their iterated-integral areas are evaluated symbolically.
Consequently the candidate has measure
\[
  \frac{3\sqrt 3}{2}\phi^2,
\]
exactly the source-derived `capTotalWindowAreaExpression`.  This is no longer
only a geometric formula attached to the candidate; it is a theorem about
the measure of the concrete set.  The separate abstract-attractor upper
inclusion is now complete.  Equality with the abstract IFS attractor therefore
requires only an independently proved matching total-attractor volume, or a
direct lower inclusion.

`HatHull/CAPTotalWindowHexagonReduction.lean` composes the upper inclusion,
the exact candidate-area evaluation, and closed-subset rigidity into one
sharp synthesis.  Lean proves
\[
  \operatorname{volume}(W_{\mathrm{total}})
  \leq
  \frac{3\sqrt3}{2}\phi^2
\]
in the exact `ENNReal.ofReal` form used by the development, and proves that
\[
  W_{\mathrm{total}}=H_\phi
  \quad\Longleftrightarrow\quad
  \operatorname{volume}(W_{\mathrm{total}})
    =\frac{3\sqrt3}{2}\phi^2.
\]
Thus the remaining total-window identity is exactly one scalar
total-attractor volume equality.  The reduction theorem does **not** prove
that scalar equality.

`HatHull/CAPWindowScalarConsequences.lean` records the resulting dependency
collapse.  If that same scalar volume equality is supplied, Lean derives
literal total-window/hexagon equality, uses the hexagon's proved interior
together with the seed-propagation theorem to obtain nonempty interior in all
twenty-four components, and then applies the completed shrinking-cylinder
argument to obtain topological regularity of every component.  These are
exact conditional consequences of one scalar premise; the volume equality
itself remains open.

`HatHull/CAPGeometricContactBound.lean` discharges the physical-bound side
for the conservative authenticated support envelope.  It constructs an exact finite
oriented boundary-vertex envelope from the authenticated polygonal walks,
derives a uniform radius \(R\), and proves every base-tile envelope contact
has physical shift at most \(2R\).  Combining this with genuine internal
overlap gives a finite productive-contact set by the joint Minkowski-lattice
theorem.  Because the source does not yet contain an exact filled-region
triangulation, the support envelope is deliberately a conservative
over-approximation.  The common-ball envelope relation now has exact
classification and descent closure; identifying it with literal tile or
fractile contact remains intentionally unclaimed.

`HatHull/CAPFiniteContactAutomaton.lean` packages this into a finite symbolic
automaton.  It proves the pointwise bidirectional descent identity and an
unconditional graph-directed recursion for every component-window overlap.
The productive vertex and arrow types are finite without enumerating a
contact table.  `CAPFrontierProductiveBranchClosureExact.lean` supplies
`ProductiveBranchClosure` for the conservative common-ball envelope.  This
does not authenticate literal support contact and is not needed by the
deleted-cylinder boundary theorem.

`HatHull/CAPBoundaryDimensionCertificate.lean` now proves the analytic
consequence directly, without a generic covering axiom.  For any explicit
strict finite superharmonic certificate, Lean constructs every depth-\(n\)
typed path cover, proves its radii shrink to zero, identifies its total
Hausdorff cost with the iterated finite transfer, and proves that cost tends
to zero.  Under `ProductiveBranchClosure`, each productive overlap locus and
their finite union therefore have Hausdorff dimension below two and zero
planar volume.  On this contact-graph route, a strict graph certificate and
literal-contact authentication would still be needed.  They are not current
blockers for frontier dimension or nullity: the later deleted-cylinder
theorem proves those conclusions from a seed interior without this carrier.

`HatHull/CAPBoundaryDimensionObstruction.lean` proves that the first of
those obligations cannot be met on the carrier as originally defined.  Each
window component has a zero-shift diagonal self-contact, and the same
occurrence edge on both sides gives a diagonal descent arrow.  These arrows
contain the complete CAP incidence graph.  Exact Perron--Frobenius
aggregation therefore gives transfer factor
\[
  \eta_-^s\eta_+^2>1 \qquad (s<2),
\]
contradicting every putative strict decay factor below one.  Lean concludes
`¬ Nonempty BoundaryDimensionCertificate` without assuming
`ProductiveBranchClosure`.  This is a carrier-definition obstruction, not a
failure of the boundary method: full diagonal self-overlaps are
two-dimensional window pieces and must not be treated as boundary states.

`HatHull/CAPPrunedBoundaryCarrier.lean` now performs that refactor exactly.
The new finite carrier removes precisely the zero-shift diagonal states.  A
descended branch returns to a diagonal state if and only if its two source
classes agree and its exact rank-four displacement difference cancels the
parent shift.  Lean proves that such a branch is the complete affine child
window—not a negligible boundary fragment—and proves from the exact
twenty-two-occurrence table that distinct initial sibling occurrences always
enter the pruned carrier.  The relation is not vacuous: any two occurrences
with a common source canonically generate a genuine abstract overlap whose
common-source branch descends to a diagonal state.  `NoDiagonalReentry`
therefore records the remaining physical-boundary strong-separation
statement: no nonempty reachable off-diagonal boundary branch may satisfy
that exact coincidence equation.  Together with the existing
conservative-envelope `ProductiveBranchClosure`, it yields an exact graph-directed
recursion on the pruned finite carrier.

`HatHull/CAPPrunedBoundaryDimensionCertificate.lean` defines the corrected
finite transfer and strict positive superharmonic certificate and proves
geometric decay of all transfer iterates.  The diagonal PF obstruction is
absent by construction.  A concrete weight vector is not yet asserted:
constructing it requires authenticating the actual reachable pruned graph,
including `NoDiagonalReentry` and the physical boundary classification,
rather than evaluating the current conservative support-envelope
over-approximation as if it were exact.

`HatHull/CAPFrontierBoundaryCarrier.lean` replaces syntactic off-diagonality
with the stable geometric predicate actually needed by the boundary proof:
the complete overlap locus lies on the frontier of its left CAP component.
Lean proves this label is preserved by every symbolic descent.  Once one
component has nonempty interior, source-graph primitivity propagates that
fact to all 24 components and rules out every exact whole-window coincidence
branch on the frontier carrier.  Thus `NoDiagonalReentry` is no longer an
independent premise there.  For initial contacts, pairwise disjoint sibling
interiors plus the same seed interior and the proved regular-closed property
imply that every distinct sibling intersection lies on both sibling
frontiers.  Together with the separately visible conservative common-ball
support-envelope classification, each nonempty distinct sibling overlap
enters the finite frontier carrier.  This auxiliary statement does not
identify literal polygonal or fractile contact.

`HatHull/CAPFrontierBoundaryDimensionCertificate.lean` defines the exact
finite transfer and strict superharmonic certificate on this stable carrier
and proves geometric decay of all transfer iterates.

`HatHull/CAPWindowInteriorDisjointness.lean` removes the sibling-interior
premise altogether.  The set-theoretic window recursion first gives 24
unconditional real-volume subeigenvector inequalities.  Pairing them with the
source-derived strictly positive dual Perron--Frobenius weights and using
\(\eta_-^2\eta_+^2=1\) proves that the total nonnegative slack is zero.
Lean then proves equality in every oriented component, the corresponding
exact `ENNReal` window equations, planar-null intersection of every pair of
distinct siblings, and pairwise-disjoint sibling interiors.  With one seed
interior, the exact sibling-frontier classification is therefore automatic.
No numerical graph or weight vector is inferred from the conservative
support envelope.

`HatHull/CAPSiblingGeometricContactClassification.lean`,
`CAPFrontierProductiveBranchClosureExact.lean`, and
`CAPComponentGeometricContactClassification.lean` classify and propagate
the conservative support-envelope relation.  Here “geometric contact” means
intersection of two common authenticated closed-ball envelopes; it is not a
claim that the literal polygonal or fractile tile supports meet.  The
zero-shift component statement is symbolic.  The sibling and productive
descent statements transitively inherit the older native certificates for
the 132 exact edge-digit facts.  They are independent of the separately
completed million-state source-triangle audit.

`HatHull/CAPWindowInteriorCylinder.lean`,
`CAPWindowBoundaryStrictDimension.lean`, and
`CAPWindowBoundaryHausdorff.lean` close the strict boundary-dimension branch
without a contact-graph certificate.  If one component has nonempty
interior, primitivity transports a common depth-12 interior cylinder to all
24 components.  Every frontier address must avoid that cylinder.  Its
positive Markov mass gives a strict transfer loss at exponent \(2\);
continuity supplies an exponent \(0<s<2\); and exact shrinking path covers
have \(s\)-cost tending to zero.  Lean therefore proves every component
frontier and the total-window frontier have Hausdorff dimension strictly
below \(2\) and zero planar measure.  This generic implication uses only
standard Lean/Mathlib axioms; the completed source-triangle audit now
instantiates its visible seed-interior premise.

`HatHull/CAPFWindowPostTriangleBoundaryConsequences.lean` packages that
instantiation generically: any exact source-triangle-fill certificate yields
one common strict-dimension certificate, all 24 component conclusions, and
the total-window conclusion.  It remains a native-free generic theorem.

`HatHull/CAPFWindowFirstPassageTriangleStreamingConsequences.lean` composes
the terminal, post-triangle geometric, and deleted-cylinder boundary packages
behind the single explicit premise
`exactForwardStreamingAudit = true`.  The resulting
`StreamingAuditConsequences` bundle contains source-triangle/model-set
consequences, all-component interior and topological regularity, and the
component and total-window strict-dimension/nullity conclusions.  This module
is entirely symbolic: it consumes the Boolean equality but does not evaluate
it.  Concrete promotion now uses the separate frontier-native certificate and
`CAPFWindowFirstPassageTriangleConcreteConsequences.lean`.

`HatHull/CAPWindowVolumeEquations.lean` connects that conditional
boundary-null theorem to planar area.  It proves an exact identity between
the intersection of two incoming sibling images and the corresponding
zero-shift contact branch, isolates the weakest extra classification needed
only for nonempty distinct sibling intersections, and—under that
classification, `ProductiveBranchClosure`, and an explicit
`BoundaryDimensionCertificate`—proves the full twenty-four-state equations
\[
  \operatorname{vol}(W_j)
    = \eta_-^2
      \sum_{e:\,t(e)=j}\operatorname{vol}(W_{s(e)}).
\]
Summing over orientations gives the authenticated four-state transpose
incidence eigen-equation.  The actual window-area vector and the published
frequency vector are both proved to have eigenvalue \(\eta_+^2\); no
normalization is inferred merely from that homogeneous system.  An explicit
four-state eigenspace calculation now proves that every real eigenvector at
that eigenvalue is a scalar multiple of the published frequency vector.
The later `CAPWindowInteriorDisjointness.lean` argument strengthens the
component equations themselves to unconditional theorems.  The older
contact-certificate route is retained as an audited auxiliary route, but
frontier Hausdorff dimension and nullity are now supplied independently by
the deleted-cylinder theorem.
Thus the overlap branch fixes the relative kind areas uniquely while leaving
one global scalar.  Under the separate minimal cross-component
classification, Lean derives
\(\operatorname{vol}(\bigcup_j W_j)=\sum_j\operatorname{vol}(W_j)\).
That classification is an explicit premise, not a proved consequence of the
conservative envelope relation.  Even with it, the relative/component
measure branch does not fix the global area scale.  Independently, the file
isolates the remaining
normalization bridge as the standard
model-set density identity
\[
  \rho_{\rm source}
   = \operatorname{dens}(\mathcal L)\,
      \operatorname{vol}(W_{\rm total}).
\]
If that geometric realization is proved, the already authenticated PF
frequency, polygon-area, and lattice-determinant ledgers force the exact
source area and, together with the proved upper inclusion, literal equality
with the regular hexagon.  The file does not assume the target area,
certificate existence, branch closure, or either contact classification.
Because the unpruned contact-certificate type is proved uninhabited, that
historical conditional route is not instantiable on its original carrier.
This no longer blocks component equations, sibling nullity, frontier
dimension, or frontier planar nullity: those conclusions have independent
exact proofs.  For the *set-theoretic union* of the twenty-four colored
components, one genuinely separate topological premise remains:
`DistinctComponentFrontierClassification` (equivalently,
`DistinctComponentInteriorSeparation`).  The conservative envelope
classification is already proved, but is strictly weaker than this
topological separation statement.

`HatHull/CAPWindowFiniteCoding.lean` supplies the finite-cylinder form of
the same coding.  Typed finite words carry exact composed affine maps and
prefix/tail decompositions.  Their compact nonempty cylinder images stay in
the correct component and satisfy the uniform bound
\[
\operatorname{diam}(C_w)\leq \eta_-^{|w|}B,
\]
so the diameters along every infinite address tend to zero.

`HatHull/CAPWindowCodeSpace.lean` topologizes the result.  Backward legality
and each initial-target fibre are closed conditions in the finite-edge
product, hence the legal code spaces are compact Hausdorff spaces.  The
infinite address-series map is continuous and is proved surjective onto each
compact component; the finite 24-component total bundle likewise has a
continuous surjective coding map.  No uniqueness of coding is asserted.

`HatHull/CAPAncestryTransversal.lean` formalizes that missing direction
explicitly.  A pointed tile inside successively larger supertiles satisfies
\[
\operatorname{current.parent}=\operatorname{next.child},
\]
the reverse of the coarse-to-fine relation.  The outward ancestry space is
proved nonempty and compact, with clopen finite cylinders and projectively
compatible observations.  `HatHull/CAPAncestryInternalPhase.lean` then
transports absolute parent orientations by exact subtraction in the
sixfold group and constructs the finite ancestry difference
\[
\sum_{j<n}\eta^jR_{\theta_{j+1}}d_j.
\]
Its star image converges uniformly to
\[
\sum_{j\ge0}\eta_-^j
  (R_{\theta_{j+1}}d_j)^\star.
\]
The limit is continuous and has the same explicit uniform geometric tail
bound.  This is the canonical candidate internal coordinate for a pointed
CAP ancestry.  It still does not manufacture the physical hull, chart-seam
identifications, a model-set window, or a translation re-rooting action.

`HatHull/CAPAncestryPhaseCocycle.lean` proves the exact transition under
dropping the first outward occurrence.  The star action of `ξ` is the
clockwise sixfold rotation `ξ ↦ ξ⁵`, and the infinite phase obeys
\[
\Phi(a)=d_0(a)+\eta_-R_\star(\theta_1)\Phi(Sa).
\]
This authenticates the one-step scale-chart law; it does not claim that
scale shifts generate every physical translation/re-rooting seam.

`HatHull/CAPDensityAlgebra.lean` packages the algebraic part of the published
density comparison.  From the exact PF frequencies, polygon areas,
covolume \(15/4\), normalization factor \(6(2+3\phi)\), and regular-hexagon
area expression, Lean reduces both sides to
\[
\frac25\sqrt3\,\phi^2.
\]
The frequency and area terms are evaluations of the authenticated source
objects, the lattice term is the reciprocal of the proved Minkowski
determinant, and the normalization factor is independently proved equal to
the squared norm of the published physical return generator \(t_0\).  This
closes the cross-authenticated symbolic equality of the density formulas.
The abstract total attractor is now proved to lie inside the regular hexagon.
Existence of the natural point-set densities and the independent
equal-volume/lower-inclusion theorem needed to upgrade that containment to
equality remain analytic/geometric obligations.

`HatHull/CAPFixedHSourcePhase.lean` verifies that the same source-fixed
`H⁰` occurrence used by the nested infinite point patch defines a constant
legal outward ancestry with exactly zero internal phase.

`HatHull/CAPPhysicalHullScaffold.lean` now retains exactly the continuous
coordinate ruled necessary by `CAPTransversalNoGo`: an outward ancestry is
paired with an explicit physical origin.  Translation on this carrier is a
genuine jointly continuous \(\mathbb R^2\)-action.  Combining the literal
origin with the ancestry star coordinate gives a continuous, exactly
equivariant Minkowski-torus phase whose range is dense.  The same module
constructs the compact closure of one orbit in any compact metric
local-pattern action and packages its genuine dense translation orbit.

For the concrete CAP hull, the remaining descent is expressed without a
hidden assumption.  `CAPQuotientOriginChart` is the chart quotient identifying
overlapping ancestry-origin coordinates, and `PhaseConstantOnFibres` says
that two coordinates representing the same tiling have the same torus
phase.  From precisely those two geometric facts, Lean proves continuity
and equivariance of the descended factor automatically.  Constructing the
actual chart and proving its seam compatibility remain the visible
plane-coverage/recognizability obligations.

`HatHull/CAPGeneratedSeamDescent.lean` turns that final compatibility issue
into a generator theorem.  For any proposed elementary re-rooting seam
relation, phase preservation and common-translation stability propagate
through its full reflexive-symmetric-transitive closure.  The resulting
formal seam quotient carries a continuous, exactly equivariant descended
torus phase.  For an independently constructed physical chart, the single
named CAP obligation `SeamGeneratorsExhaustChartFibres` says that every
chart-fibre equality is generated by those elementary seams.  No concrete
seam family is declared exhaustive in this module.

`HatHull/CAPDenseOrbitTorusFactor.lean` reduces even that remaining map to
one local geometric statement.  Given a compact metric CAP orbit closure,
it assigns the canonical torus phase on the dense orbit of one base tiling.
If this orbit phase is uniformly continuous in the local-patch metric,
completion extends it uniquely to the whole hull.  Lean then proves the
extension continuous, equivariant, and—using the dense physical flow
above—surjective, installs the exact normalized dual realization, and
derives continuous-spectrum inclusion for the native Hat-frequency family.
Thus the only remaining factor-side theorem is uniform continuity of the
canonical phase under local CAP convergence.

The staged physical-window and model-set work is tracked in
`CAP_WINDOW_MODEL_SET_ROADMAP.md`, including the nonsingular-versus-boundary
fibre distinction required by the published CAP theorem.

`HatHull/CAPTopologicalSpectrum.lean` proves the reusable topological
argument after those concrete data exist.  A continuous surjective
equivariant map from a compact hull to a compact additive factor pulls each
continuous factor character back to a continuous dynamical
eigencharacter.  An explicit `NormalizedCAPDualRealization` parameter
records the missing model-set character calculation, including its module
law and the Fourier phase convention.  Under that visible parameter, the
entire formalized native `frequencyToCAP` family lies in the continuous CAP
dynamical spectrum.  This is a conditional interface, not a construction of
the parameter or the later CAP-to-Hat reprojection.

The shortest concrete completion path is therefore:

1. iterate the now-exact \(D_{ij}\) placement system to construct finite
   pointed CAP patches and one compatible infinite source tiling;
2. form its local-pattern orbit closure—or an equivalent suspension that
   retains the continuous origin—and install the genuine
   \(\mathbb R^2\)-translation action there;
3. prove that the exact hierarchy digits define a canonical Minkowski phase
   which is uniformly continuous for local-pattern convergence; and
4. invoke the already-proved dense-orbit extension, dual-character, and
   pullback theorems to obtain the torus factor and continuous-spectrum
   inclusion automatically.

Only spectrum inclusion is needed for the present frequency bridge; a
formal proof of the full pure-point spectrum or maximality of the factor
would be strictly stronger.

`NativeHatThetaWeightedOrbitTower.lean` removes the permanent neutral mode
from every channel and proves that the geometrically damped detail tower is
summable for every \(0<q<1\).  Its first clock-weighted moment is also
summable under the sufficient envelope condition \(q\eta_+^2<1\); the
convenient choice \(q=(2\eta_+^2)^{-1}\) makes the expanding ratio exactly
\(1/2\).
Frequency inflation plus one factor of \(q\) advances the tower exactly.
This supplies a convergent scalar tower and finite clock-weighted mass, not yet the
fixed coisometric Hilbert aggregation or arithmetic Xi selector.

`NativeHatThetaChannelHilbert.lean` supplies the fixed functional-analytic
carrier independently of any selection premise.  The one-sided channel space
is \(\ell^2(\mathbb N,\mathbb R)\).  Zero-prepending inflation is a linear
isometry, successor-tail deflation is a surjective contraction and
coisometry, and the two satisfy the exact adjoint identity.  Every state has
the proved ledger
\[
\|x\|^2=|x_0|^2+\|Lx\|^2.
\]
This closes the abstract carrier, shift, and reservoir accounting.  It does
not yet prove that the concrete arithmetic theta/Mellin state embeds into
this carrier with the required native Hat routing, nor that Xi-zero modes
satisfy its contractive channel selection.

`NativeHatThetaChannelState.lean` closes the first half of that remaining
sentence for the theta orbit itself.  The damped, neutral-subtracted channel
sequence is proved square-summable and is packaged as a concrete vector in
the fixed \(\ell^2\) carrier.  Its base/tail Pythagorean ledger and
deflation-after-inflation identity follow exactly.  What is still absent is
the arithmetic intertwiner from the already-constructed Xi/Mellin state to
this theta-channel vector, together with a proof that native zeros obey the
selected contraction.

`NativeHatThetaMarkedHalfspace.lean` now realizes that entire one-sided
carrier isometrically inside the genuine two-sided legal marked-Hat hierarchy
orbit.  The image is a closed nonnegative-scale half-space.  One bilateral
Hat direction restricts exactly to unilateral theta inflation.  The opposite
direction has the exact boundary ledger
\[
U(E x)=\operatorname{single}_{-1}(x_0)+E(Lx),
\]
and the escaped scale-\(-1\) channel is orthogonal to the remaining
half-space.  Thus the abstract shift bookkeeping is now an actual legal
Hat-hierarchy construction, not merely an index analogy.  This does not yet
identify the PF frequency lines with the collared hull's dynamical spectrum
or supply the arithmetic Xi selector.

`NativeHatThetaMarkedCompression.lean` constructs the reverse map as the
Hilbert adjoint \(C=E^\ast\).  It is a norm-one surjective coisometry with
\(CE=I\), recovers every nonnegative marked singleton, annihilates the
escaped scale-\(-1\) channel, and makes \(EC\) the orthogonal projection onto
the legal marked half-space.  Both compressed scale laws are exact:
bilateral unshift becomes unilateral inflation, while bilateral shift becomes
unilateral deflation after the orthogonal boundary channel is removed.

`NativeSpectralHatMarkedCompression.lean` lifts this construction to the
paired real/phase carrier.  Its two-channel embedding is isometric, its
compression is contractive and surjective, and the reverse-oriented routing
law holds globally rather than only on embedded states.  For embedded states
the forward Hat shift splits into an orthogonal scale-\(-1\) boundary plus
the deflated state, with an exact Pythagorean energy identity.  Thus the
paired carrier, normalization, compression, and boundary accounting are now
assumption-free.  What they do not choose is which arithmetic Euler/Xi state
must occupy those channels.

`NativeXiMellinMarkedMode.lean` closes the carrier mismatch for the
already-constructed Mellin coefficient.  It proves that the old
`stationaryH`-supported test mode is orthogonal to—and therefore compresses
to zero on—the marked orbit.  Replacing only that test vector with the
depth-zero marked Hat delta gives an exact paired Mellin mode inside the
legal marked carrier.  Native phase multiplication preserves that carrier,
compression recovers the one-sided representative exactly, and the marked
mode is nonzero at every native Xi zero without additional assumptions.
This establishes carrier membership and faithfulness, not the still-missing
arithmetic scale-admission law.

`NativeXiMellinMarkedBoundaryLedger.lean` and
`NativeXiMellinMarkedSelectionBoundary.lean` audit that last step exactly.
The chosen faithful marked test mode is entirely at depth zero, so one
forward scale shift expels all of it into the orthogonal scale-\(-1\)
boundary.  Compression is therefore identically zero at every parameter:
compressed “passivity” is formally equivalent to `True` and carries no
arithmetic information.  The escaped boundary retains the full incoming
norm.  Charging that boundary restores precisely the original condition
\(\sigma\leq\tfrac12\), while the reflected direction supplies
\(\tfrac12\leq\sigma\).  This proves both conservation and the failure of
boundary deletion to create a critical-line theorem.

`NativeHatThetaChannelStateStrict.lean` strengthens the concrete damped
Hat-PF theta state used below.  For \(0<q<1\) and positive heat time, every
channel coefficient is strictly positive.  In particular, the base channel
and the first deflated-tail channel are nonzero.  The exact channel ledger
then proves that deflation retains positive norm but strictly less than the
full input norm; its compression ratio lies strictly between \(0\) and
\(1\).  These are intrinsic properties of the constructed theta state, not
an arithmetic Xi-selection theorem.

`NativeXiMellinMultiscaleMarkedMode.lean` replaces the depth-zero Mellin
probe by that genuine multiscale theta state, placed in the real spectral
channel and embedded in the legal marked Hat half-space.  The paired Mellin
transfer preserves this carrier, compression recovers its exact one-sided
representative, and the representation is faithful to the paired Mellin
coefficient.  Both the seed and its deflated tail are nonzero, and at every
native Xi zero the resulting marked multiscale Mellin mode is nonzero
without an added assumption.

`NativeXiMellinMultiscaleBoundaryLedger.lean` follows this nontrivial mode
through one forward Hat scale step.  The output splits exactly into an
escaped scale-\(-1\) boundary and an embedded retained tail; the two pieces
are orthogonal and obey a Pythagorean norm-square ledger.  Compression
retains exactly the tail.  At a native Xi zero both pieces are nonzero, so
the retained norm is strictly smaller than the complete mode norm.  The
resulting uninflated compressed test therefore has genuine slack: its
allowable hierarchy multiplier is the input-to-tail ratio, which is
strictly larger than \(1\).  It is nonvacuous, unlike the depth-zero test,
but still weaker than the boundary-inclusive half-plane condition.

`NativeXiMellinInflatedMultiscaleSelectionBoundary.lean` removes that
one-step boundary slack on the carrier side by inflating the multiscale
theta mode once before embedding it.  Deflation after inflation is exactly
the identity, so forward shift followed by compression recovers the full
original representative with the same norm.  For a fixed native Xi zero,
compressed forward passivity is then exactly
\(\sigma\leq\tfrac12\); the reflected test is exactly
\(\tfrac12\leq\sigma\), and the bidirectional test is exactly
\(\sigma=\tfrac12\).  This makes the carrier test sharp.  Crucially, the
proposition asserting that **all** native Xi zeros pass this sharp test is
not proved: the file proves that proposition equivalent to the native
critical-line zero law.  Supplying it remains the arithmetic,
RH-strength selection theorem rather than a consequence of Hat compression,
inflation, or Hilbert-space passivity alone.

`NativeHatThetaIntertwiningBoundary.lean` proves why the remaining arithmetic
bridge cannot be the most direct one.  If \(U\) is any surjective evolution
and \(S\) is unilateral right shift, every function satisfying
\(F(Ux)=S(Fx)\) is identically zero; no linearity or continuity is needed.
Consequently, the invertible two-sided Xi/Hat scale action has no nonzero
exact forward semiconjugacy into unilateral theta inflation, and in
particular no injective such bridge can carry the independently nonzero
paired Mellin mode at a native Xi zero.  A viable construction must retain
the bilateral reservoir, use the coisometric/reversed orientation, or expose
the explicit orthogonal boundary channel.  The former vague “find an
intertwiner” obligation is therefore replaced by this narrower
boundary-coupled arithmetic-routing problem.

`EEPRH/AnalyticEEP/NativeSpectralThetaMellinBridge.lean` now supplies the
phase-aware outer Mellin construction itself.  For \(\sigma>1\), it proves
inside the native two-channel carrier that the Bochner theta integral equals
\(2\Gamma_{\mathrm{EEP}}(s/2)\operatorname{Euler}_{\mathrm{EEP}}(s)\),
with the mode estimates and sum/integral interchange checked explicitly.

`EEPRH/AnalyticEEP/NativePhaseRationalReservoir.lean` equips the native
two-coordinate phase algebra with its explicit field inverse and proves the
exact \(1/[s(s-1)]\) neutral reservoir, reflection, cancellation, conjugation,
and EEP Fold laws.  The existing complete \(\ell^1\) norm is retained for
convergence estimates and is explicitly proved not to be multiplicative.
`EEPRH/AnalyticEEP/NativePhaseHolomorphy.lean` therefore constructs the same
native algebra with its Euclidean norm, proves it is a complete normed field,
and proves that its intrinsic exponential and inverse-power kernels are
holomorphic.  An internal power-series calculation identifies those kernels
exactly with the existing native trigonometric spectral terms.
`EEPRH/AnalyticEEP/NativePhaseRCLike.lean` completes the scalar-calculus
interface directly on that carrier: conjugation, real and imaginary
projections, the imaginary unit, norm, order, and `RCLike` laws are all
coordinate-defined over the EEP phase field, without defining its values
through `ℂ`.

`EEPRH/AnalyticEEP/NativeSplitMellinContinuation.lean` proves the exact
pointwise reciprocal split and unconditional integrability of the paired
large-time density for every real \((\sigma,\tau)\).
`EEPRH/AnalyticEEP/NativeCompletedXiEEP.lean` consequently defines the
everywhere-convergent, correctly normalized pole-free expression
\[
\Xi_{\mathrm{EEP}}(s)
=\frac12+\frac14s(s-1)J(s),
\]
and proves its exact \(s\mapsto1-s\) reflection at the native phase, EEP-cell,
finite legal-Hat, and completed-hierarchy levels.  The \(a\mapsto a^{-1}\)
transport is exact, and
`EEPRH/AnalyticEEP/NativeNeutralReservoirIntegral.lean` now evaluates the
neutral contribution as
\(2/(s-1)-2/s=2/[s(s-1)]\), proves the integrated small-time identity, and
derives unconditional equality of the outer and reflected split Mellin
expressions on \(\operatorname{Re}s>1\).
`NativeNormalizedOuterMellinAgreement.lean` separately proves the
\(t=\pi a\) normalization and the outer-half-plane identity
\[
\int_0^\infty\widehat\Theta(\pi a)a^{s/2-1}\,da
=2\pi^{-s/2}_{\mathrm{EEP}}
  \Gamma_{\mathrm{EEP}}(s/2)\operatorname{Euler}_{\mathrm{EEP}}(s)
\qquad(\operatorname{Re}s>1).
\]
`EEPRH/AnalyticEEP/NativeXiHolomorphy.lean` proves the remaining intrinsic
parameter dependence: the paired density has an exact native derivative,
the derivative is locally dominated by an explicit integrable majorant, and
differentiation under the EEP-valued integral proves that both \(J\) and
\(\Xi_{\mathrm{EEP}}\) are differentiable everywhere over the native phase
field.  Exact transport recovers the pre-existing two-coordinate
`nativeXiEEP`.  `NativeXiOuterAgreement.lean` composes the proved
integrability, neutral identity, and \(t=\pi a\) normalization to remove the
earlier hypothesis bundle: on \(\operatorname{Re}s>1\), the global native
function now equals both its normalized outer Mellin presentation and the
native Gamma--Euler factorization unconditionally.
`NativeXiHatOperator.lean` then realizes this everywhere-defined intrinsic
function as a bounded operator on the infinite two-channel Hat scale
carrier.  The operator obeys exact critical reflection and commutes with Hat
scale; it is bijective exactly off the native Xi zero set, and it has a
nonzero kernel vector exactly on that zero set.  This is an exact global
operator realization, not a critical-line theorem: its coefficient is
constant across scale, so a separate passivity mechanism would still be
needed to locate its zero modes.
`NativeXiScaleCyclicSector.lean` removes the earlier arbitrary-seed caveat at
the global Xi level.  The Xi operator applied to a fixed legal Hat test state
generates a fixed explicit closed integral scale orbit.  That sector is invariant
under inflation and deflation, reflects exactly, and collapses to the zero
sector exactly at a native Xi zero.  Every integral orbit translate is now
proved to have exactly the seed norm for every parameter.  Because the orbit
transport is unitary,
this is a distinguished spectral sector and zero dictionary—not the missing
contractive passivity theorem.

`NativeParameterizedHierarchyTransfer.lean` now realizes the centered Hat
multiplier as an actual bounded transfer
\(T_{\sigma,\tau}=\eta_+^{\sigma-1/2}U\).  Its norm and quadratic-energy laws
are exact.  Forward contractivity on a nonzero hierarchy state is equivalent
to \(\sigma\le1/2\), reflected reverse contractivity to
\(\sigma\ge1/2\), and simultaneous contractivity in both legal hierarchy
directions to \(\sigma=1/2\).  The two transfers are exact inverses and their
norm/energy ledgers are reciprocal.  This is an unconditional
parameter-sensitive Hat operator theorem; it does not prove that Xi zero
modes are selected into its contractive directions.

`NativeXiScaleEnergyBoundary.lean` tests the direct energy obtained by
combining the global Xi operator with the unitary Hat scale flow.  The energy
is nonnegative and faithfully detects native Xi zeros on the fixed legal test
state, but it is exactly invariant under both inflation and deflation for
every parameter.  It is therefore never strictly dissipative on all nonzero
states, and at a Xi zero it collapses to zero on every state.  The remaining
RH-strength construction is consequently an arithmetic
selection/intertwining theorem, arising from theta reciprocity and an actual
orthogonal reservoir decomposition—not further reuse of the commuting
Xi-multiplication operator.

`NativeXiMellinEnergy.lean` adds a distinct theta–Mellin small-gain result.
The integral of the paired large-time density norm defines a finite,
nonnegative, critically reflective reservoir energy \(E(\sigma,\tau)\).  It
bounds the paired Mellin integral and its commuting Hat transfer.  The native
Xi identity then proves that every Xi zero must satisfy
\[
2\le \|s(s-1)\|E(\sigma,\tau).
\]
Hence a strict budget below \(2\) is an unconditional nonvanishing
certificate.  The development does not assume or prove that this budget is
sub-threshold across the critical strip, so it is not presented as a
zero-location theorem.  The same module proves more structurally that the
paired Mellin coefficient cannot vanish at a native Xi zero and that its
action on the fixed legal Hat test state gives a concrete nonzero
Hilbert-valued mode.  The remaining construction is therefore the
orthogonal reservoir/intertwining law selecting this existing mode into the
parameterized contractive hierarchy transfer—not the existence of a
zero-mode representative.

`NativeXiMellinL2Reservoir.lean` upgrades the reservoir carrier itself from
the earlier \(L^1\) budget to a genuine Hilbert state.  Native theta
monotonicity and doubled-exponent domination prove that the Euclidean paired
Mellin density is square-integrable on the large-time ray for every native
spectral parameter.  Its canonical \(L^2\) representative has squared norm
exactly equal to the new reservoir energy, and both the state and energy are
fixed by critical reflection.

`NativeXiMellinWeightedReadout.lean` removes the next analytic obstruction.
It replaces Lebesgue measure on the scale ray by the finite measure
\(a^{-2}\,da\), encodes the paired density with the cancelling \(a^2\)
weight, and proves that the encoded density is still square-integrable.
Pairing with the constant-one state is then an actual bounded continuous
linear map.  The weights cancel exactly under this readout, recovering the
original paired Mellin integral—and hence its native phase value—without an
unbounded integration functional.

`NativeXiMellinBoundedSynthesis.lean` then joins that coefficient to the
actual Hat carrier.  Native phase multiplication on the fixed legal Hat test
state is packaged as a bounded real-linear map and composed with the weighted
readout.  On every distinguished weighted Mellin state the composite is
exactly `pairedMellinHatMode`; reflection and nonvanishing are preserved.
Thus no carrier, integration, or bounded-reconstruction gap remains between
the \(L^2\) arithmetic state and the concrete Hat mode.

`NativeXiMellinScaleCollar.lean` supplies an independent one-inflation
Hilbert ledger.  For every legal scale \(\eta>1\), the paired Mellin state
splits exactly into its collar \((1,\eta]\) and tail \((\eta,\infty)\).
The two channels reconstruct the state, are orthogonal, satisfy Pythagoras,
and tail projection is contractive.  Weighting the tail by the native
parameter-sensitive hierarchy multiplier gives an exact norm and energy
criterion.  This proves the required reservoir geometry at one scale, but
does not assert that arithmetic Xi-zero modes satisfy the weighted
contractivity inequality.

`NativeXiMellinThinCollarLimit.lean` removes the finite-collar slack from
the analytic side.  The explicit thresholds
\(\eta_n=1+1/(n+1)\) decrease to \(1\), and the corresponding weighted
tails converge in the genuine \(L^2\) norm to the complete Mellin state.
Consequently, if one fixed positive hierarchy multiplier contracts every
thin tail against a nonzero full state, it must be at most one.  This limit
mechanism is unconditional.  What remains unproved is the arithmetic
admission statement asserting those contraction inequalities at native
Xi zeros; that premise has exactly the selection strength isolated below.

`NativeXiMellinThinTailSelectionBoundary.lean` makes that last sentence a
theorem rather than a warning.  It defines all-thin-tail admission at native
Xi zeros, proves that the full weighted state is nonzero there, and uses the
thin-tail limit plus exact reflection to show
\[
\text{thin-tail admission}
\iff \text{Mellin-mode selection}
\iff \text{native critical-line law}.
\]
Thus the limit argument is complete, but admission cannot be treated as a
weaker lemma: proving it is precisely the outstanding zero-selection step.

`NativeMellinOrthogonalReservoirBoundary.lean` distinguishes two notions
that had previously been easy to conflate.  The real and phase coordinates
of the paired Mellin Hat mode are genuinely orthogonal and obey an exact
Pythagorean norm identity.  The direct and critically reflected arithmetic
Mellin summands are not: at the centered real parameter they coincide and
are nonzero at every positive scale.  The desired colligation must therefore
arise from a different theta/detail decomposition.

`NativeXiMellinSelectionBoundary.lean` now closes the remaining carrier
type gap.  It lifts the parameter-weighted hierarchy transfer to the same
two-channel Hat Hilbert carrier as the explicit paired Mellin mode and proves
its exact norm law there.  Forward contractivity of a nonzero state is
equivalent to \(\sigma\le1/2\), reflected-reverse contractivity to
\(\sigma\ge1/2\), and simultaneous contractivity to \(\sigma=1/2\).
At every native Xi zero the paired Mellin mode is already proved nonzero, so
the remaining assertion is now the concrete proposition
`NativeXiMellinModeSelection`: those modes enter the forward-contractive
direction.  Exact Xi reflection proves that this selection proposition is
equivalent to the native critical-line law, and
`NativeRiemannReduction.lean` proves it is also equivalent to the earlier
zero-mode passivity predicate and conditionally implies Mathlib's
`RiemannHypothesis`.  No proof of the selection proposition is supplied.
The unresolved step is an independent \(L^2\) reservoir/intertwining theorem
from theta reciprocity and Hat scale—not another representation of the zero
mode.

`NativeXiMellinReservoirBoundary.lean` also formalizes why an abstract
"missing-energy reservoir" alone does not close that step.  A nonnegative
scalar reservoir satisfying
\[
\|T_p\psi_p\|^2+r_p^2=\|\psi_p\|^2
\]
at every native Xi zero exists if and only if
`NativeXiMellinModeSelection` holds.  Constructing \(r_p\) from the norm
deficit merely restates the required inequality.  The missing theorem must
therefore derive a specific reservoir state and reconstruction law from the
native arithmetic before invoking this energy identity.

`NativeClassicalXiAgreement.lean` closes the conservative value comparison
on the common Euler half-plane: direct kernel integration identifies native
spectral Gamma with inserted classical Gamma, the \(\pi^{-s/2}\) factor is
matched exactly, and
\[
\Xi_{\mathrm{EEP}}(\sigma,\tau)
=\operatorname{insert}\!\left(\Xi_{\mathrm{classical}}
  (\sigma+i\tau)\right)
\qquad(\sigma>1).
\]
`NativeClassicalXiGlobalAgreement.lean` supplies the remaining comparison
bridge.  It builds the canonical isometric ring equivalence between the
native Euclidean phase field and built-in `ℂ`, transports differentiability,
and applies analytic uniqueness to prove the equality globally.  The theorem
is also carried to the native phase carrier, four-coordinate EEP cell, and
completed legal hierarchy.

`NativeRiemannReduction.lean` then states the exact remaining RH-strength
obligation without hiding it inside the comparison: native zero-mode
passivity is equivalent to the native critical-line law, which transfers
through the global comparison and implies Mathlib's `RiemannHypothesis`.
The reduction is machine-checked; the passivity/critical-line proposition is
not proved or assumed as an axiom.  Consequently neither the global
comparison nor this closed reduction is presented as an RH proof.

`NativeEulerDeterminantXiBoundary.lean` closes a separate false route.  The
already-constructed marked-scale Euler determinant is at least \(1\)
everywhere, while the faithful native Xi norm is exactly \(1/2\) at the
removed pole \(s=0\).  Therefore that strictly positive determinant profile
cannot be the completed Xi profile.  Any determinant realization of native
Xi must use a different normalized operator family rather than continuing
the current local-factor product by notation.

## Concrete EEP arithmetic now machine-checked

The following part of the earlier EEP construction is no longer represented
only by abstract interfaces.

`EEPRH/HatQuadratic.lean` defines

```text
O_H(R) = R[η] / (η² - 3η + 1)
```

as an executable two-coordinate quadratic algebra.  Lean proves its
multiplication, conjugation, norm, exact inflation/deflation units, the
physical cross-unit norm `N(δ) = -20`, and—using quadratic reciprocity—that
the Hat polynomial has no root over every odd prime in the inert congruence
classes `p ≡ 2,3 (mod 5)`.  The `p=3` specialization is the concrete
nine-element Hat field.

`EEPRH/HatCohomology.lean` defines the rank-four Hat carrier, the published
substitution matrix, the two integral cup forms, the physical position and
divided-return classes, and the `O_H`-valued Hat pairing.  Lean proves:

```text
S² - 3S + I = 0
β(Sx,y) = η β(x,y)
β(x,Sy) = η β(x,y)
β(a·v,b·d) = abδ
δ⁻¹ β(a·v,b·d) = ab.
```

Consequently the normalized cup/Fold operation returns multiplication to the
same physical carrier.  Inflation and deflation are inverse operations on
that carrier.

`EEPRH/HatHeisenberg.lean` proves the coupled central-extension group law,
associativity, inverses, the exact commutator formula, physical
`K/J` multiplication, noncommutativity, and inflation covariance.

`EEPRH/HatFixedCarrierFold.lean` separately verifies the explicit `3 × 3`
fixed-carrier identity.  Public adapters send the common `K(x)` carrier to
the two typed unipotent ports, their commutator returns `K(xy)`, and scale
conjugation gives the exact phase law

```text
(r,s,t,a,b) ↦ K(η^(r+s+t) ab)
```

without increasing matrix width.

`EEPRH/HatRoute.lean` proves the clear secret-route quotient.  The selected
route is a surjective ring homomorphism, its hidden-zero fibre is a kernel
ideal, translation is a bijection from that kernel onto every semantic
fibre, and arbitrary arithmetic-circuit evaluation commutes exactly with the
route.

`EEPRH/HatFunctionalRealization.lean` packages these laws into one fixed
ciphertext type and proves arbitrary arithmetic-circuit correctness by
structural induction.  It includes both:

* the transparent physical Hat cup/Fold realization; and
* the transparent clear-route realization.

These theorems establish exact algebra, same-carrier closure, clear fibre
freshness, and depth-unbounded *algebraic correctness*.  They do not prove
that a compact public serialization of the representatives hides its chart
against quantum adversaries.  That computational statement remains the
separate `Q-HCFI±` cryptanalysis target.

## Standalone EEP mathematics completion

The arithmetic package is now developed independently of the RH and
cryptographic research branches.

`EEPRH/HatDivision.lean` proves the exact inverse formula

```text
(a + bη)⁻¹ =
  ((a + 3b) - bη) / (a² + 3ab + b²)
```

over every inert Hat field. It proves nonzero/norm equivalence,
multiplication and division cancellation, conjugation and norm of inverses,
fixed-carrier division, and correctness for arbitrary rational expressions
containing addition, multiplication, negation, and inversion. Division is
not incorrectly imposed on the integral coefficient ring: the field
hypothesis is explicit.

`EEPRH/HatPadic.lean` defines the full modular refinement tower

```text
O_H / p^(n+1) O_H
```

as an executable two-coordinate ring at every precision. Lean proves that
reduction maps are surjective ring homomorphisms, compose exactly, and
preserve conjugation, Fold, inflation, and deflation. A `PadicState` is the
compatible inverse limit of these finite values. Pointwise addition,
multiplication, negation, conjugation, inflation, and deflation are
constructed, and inflation/deflation are proved inverse at every precision.

`EEPRH/HatChirality.lean` adds the two Hat handedness sectors as a
superselection type, rather than as an erasable scalar label. Same-sector
Fold is defined and exact. Reflection flips the robust classical sector,
conjugates the arithmetic coordinate, preserves Fold, and exchanges
inflation with deflation. The dependent hybrid carrier proves that left and
right sectors are disjoint. The same structure is lifted to coherent
p-adic states.

`EEPRH/HatCompletion.lean` identifies three equivalent views of completion:

1. a compatible `PadicState`;
2. a branch of the concrete modular patch tower; and
3. the generic scale-indexed EEP semantic state.

It proves that equality at one outer precision determines every inner
observation, equality at all finite precisions determines the global state,
and finite observational agreement is preserved by addition, Fold,
conjugation, inflation, and deflation.

### Number-system capability table

| Capability | Machine-checked status |
|---|---|
| signed addition and subtraction | complete |
| Hat multiplication and same-carrier Fold | complete |
| field inversion and division | complete on inert-field specializations |
| conjugation and quadratic norm | complete |
| modular-prime specialization | complete |
| compatible `p^n` modular refinements | complete |
| p-adic inverse-limit state | complete |
| inflation/deflation and their inverse laws | complete |
| fixed-carrier polynomial evaluation | complete |
| fixed-carrier rational-expression evaluation | complete |
| two chirality sectors | complete as a typed superselection layer |
| reflection/Fold/scale interaction | complete |
| local finite observations versus global inverse-limit equality | complete |

The table concerns the EEP number system itself. It does not claim
post-quantum opacity, an RH realization, or a geometry-specific efficiency
advantage.

## Source-to-Fold Hat reconstruction

The `EEPRH/HatHull` modules now construct an assumption-free source core
rather than beginning with an abstract `CompleteEEP`.

The checked chain is:

```text
official 13-vertex Hat boundary
→ exact physical embedding in Q(√3)
→ exact initial Hat-leaf placements and determinant chirality
→ official 29-step H/T/P/F edge-gluing recipe
→ successful execution as 29 exact affine placements
→ recursive dynamic `constructMetatiles` interpreter over Q(√3)
→ exact success certificates through the first two recursive levels
→ exact H/T/P/F substitution inventories
→ finite legal hierarchy-prefix tower
→ explicit completed inverse-limit hierarchy branch
→ legal one-step inflation with exact restriction
→ exact Anderson–Putnam chain identities and cocycles
→ invertible AP-to-EEP cohomology basis change
→ fixed-carrier F₂[[t]] hierarchy Fold
→ native-carrier theorem
→ persistent chirality imbalance and two sectors
→ injective cofinal hierarchy-tail recovery.
```

The native-carrier theorem is substantive: at depth one, the two semantic
fibres have exact cardinalities `12` and `10`. A decomposition as
`semantic arithmetic × independent visible auxiliary tower` would make both
fibres copies of the same auxiliary type, which is impossible.

`EEPRH.HatHull.hatVerifiedEEPSourceCore` packages this entire chain as one
zero-argument proof object. The central finite calculations use kernel
reduction (`decide`), not `native_decide`; the axiom audit therefore reports
only Lean/Mathlib's standard logical axioms.

`EEPRH.HatHull.RecursiveAffineTower` is a separate exact metric executable.
It accepts the four outlines at one level, runs the official 29-placement
recipe, reconstructs the next H/T/P/F outlines by exact line intersection and
recentring, and recurses. Its first two success certificates are proved by
kernel-checked exact normalization over `Q(√3)`, not floating-point sampling
or `native_decide`. The large expanded certificates live in
`EEPRH/Tests/RecursiveAffineTowerCertificate.lean` so the ordinary library
does not serialize those proof terms; the file is checked directly with
`lake env lean`.

`EEPRH.HatHull.SpatialRecovery` now machine-checks the recovery boundary
itself:

```text
full spatial-complement recovery
↔ no pair of distinct complete tilings differs only in a bounded region.
```

It also proves the nonsingular theorem in its exact general form: bounded
agreement fixes the global factor coordinate, and a singleton factor fibre
then fixes the complete tiling. Thus the restriction to nonsingular Hat
tilings is no longer an informal caveat.

`EEPRH.HatHull.DefectAutomaton` reduces the final singular case to a finite
certificate. A bounded singular pair would remain nonempty under every
deflation. Any persistent orbit in a finite deterministic collared-defect
automaton eventually enters a nonempty cycle. Lean therefore proves:

```text
complete singular-pair encoding
+ no nonempty cycle in the finite defect automaton
→ full spatial-complement recovery.
```

This explains exactly what a conclusive finite campaign must certify. Merely
checking all retilings inside one large patch does not establish that its
state catalogue is complete and therefore cannot replace the encoding
premise.

This source core is intentionally not mislabeled as the full planar
`TilingExtensionPlane.CompleteEEP`. The remaining foundational layer is:

1. an all-level proof that the recursive exact affine interpreter never
   fails, plus interior-disjointness and boundary-coincidence proofs;
2. the collared two-dimensional patch inverse system;
3. border forcing/recognizability linking that system to the Hat hull;
4. translation aperiodicity of every completed planar branch;
5. spatial-complement recovery for the nonsingular hull; and
6. either a proof excluding bounded singular retiling pairs or a theorem
   explicitly restricted to nonsingular branches.

The last item is a genuine published boundary: current Hat-code recovery
theorems are stated for nonsingular tilings, while bounded singular-pair
exclusion is explicitly open. The Lean equivalence theorem shows that
declaring unconditional full-hull complement recovery would settle that open
problem verbatim. The project therefore does not manufacture it from the
ancestry tower.

## Current machine-checked result

`EEPRH.riemannHypothesis_of_eep` proves mathlib's exact
`RiemannHypothesis` proposition from:

1. a `GlobalEEPSystem` whose full-state complement view is injective;
2. a concrete `EulerEEPRealization` of every nontrivial zeta zero; and
3. critical reflection of the nontrivial-zero predicate.

Inside this implication, strong recovery is not assumed separately. The
recovery operation is constructed from complement injectivity, and
`GlobalEEPSystem.stronglyRecovered` proves that every global state recovers
exactly at every hierarchy depth.

The Hat hierarchy factor is fixed concretely as

```text
η ^ (Re ρ - 1/2 - ω)
```

and Lean proves that it is greater than one for an off-critical zero on the
right whenever `η > 1`.

## Not yet machine-checked

The concrete arithmetic above does **not yet** construct the fields of
`HatEulerEEPData` from a fully formalized Euler-to-Hat analytic realization.
In particular, the following remain theorem parameters:

- injectivity of the concrete unified Hat/EEP complement view;
- construction of the global Euler–EEP state for each nontrivial zero;
- the concrete recovered-amplitude evolution identity.

Reflection closure for mathlib's exact nontrivial-zero predicate is now
proved from the completed zeta functional equation and complex conjugation;
it is no longer a project premise.

Consequently, the current artifact contains a concrete checked EEP arithmetic
construction and a checked implication to RH, not an unconditional Lean proof
of RH.

## Build

Run:

```sh
lake build
```

The retired million-state certificate is intentionally excluded from Lake's
source tree.  See `archive/obsolete_million_state_frontier/README.md` if an
independent quantitative replay is ever needed.

The final audit must contain no `sorry`, `admit`, or undeclared custom
axioms before any unconditional claim is made.

The present source contains none of those placeholders. To print the axiom
audit:

```sh
lake env lean EEPRH/AxiomAudit.lean
```

## Joint finite-patch route

`EEPRH/JointTower.lean` records the stronger intended interpretation of EEP:
arithmetic is part of the finite legal patch, rather than an arbitrary
register attached to an admitted Hat state.  It defines:

- a `JointPatchTower`;
- projectively compatible `JointEulerRealization`s;
- a zeta-independent `ExpandingModeDetector`; and
- the `EulerModeBridge` identifying an arithmetic exponent with a finite
  expanding-mode patch.

Lean proves that a concrete realization, detector, and bridge imply the
critical-line hypothesis.  The concrete EEP construction of those terms
remains open and is not hidden by the interface.

`EEPRH/PenroseObstruction.lean` proves the abstract access-structure no-go
used by the frozen Penrose HSS carrier: a secret-independent authorized view
cannot be locally postprocessed into shares that correctly reconstruct two
different secrets.  It does not claim that every possible Penrose extension
is Euler-incompatible.

`EEPRH/JointRiemann.lean` connects the finite-patch route directly to
mathlib's `RiemannHypothesis`.  Its theorem still takes the concrete legal
Euler tower, finite detector, and arithmetic bridge as arguments.

`EEPRH/Universality.lean` records the categorical uniqueness consequence:
once Euler-compatible tiling extensions and their structure-preserving maps
are defined as a category, two universal factors are isomorphic.  It does not
assert that the concrete EEP has yet been proved universal.

`EEPRH/DetectorBoundary.lean` proves that scale compatibility and universal
finite legality alone do not create an expanding-mode detector.  The concrete
EEP must derive that detector from additional normalized arithmetic
matching/passivity rules.

## Euler-completion classification package

The July 28 classification modules separate finite validity, infinite
completion, and Einstein normal form.

`EEPRH/EulerCompletion.lean` defines finite legal Euler patches and coherent
global branches.  Using Mathlib's Kőnig infinity lemma, it proves:

- legal finite patches at every depth in a finite system give one coherent
  infinite branch;
- absence of an infinite branch therefore has a finite obstruction; and
- a system can preserve all base rules through any fixed depth while failing
  immediately beyond that depth.

`EEPRH/EinsteinNormalForm.lean` defines projective local equivalence and an
abstract Einstein carrier.  It proves that local equivalence preserves global
completion and proves the classification dichotomy once the explicit
geometry-specific carrier-extraction theorem is supplied.

`EEPRH/EulerCombinations.lean` proves that a direct product is globally
complete exactly when both factors are.  An incomplete component cannot be
repaired by merely adjoining an independent component.

`EEPRH/EulerCaseStudies.lean` provides:

- a fully proved finite obstruction for the frozen Penrose terminal-converter
  carrier;
- a generic finite-depth EEP impostor;
- the exact `PenroseRigidityCertificate` needed for the stronger
  all-presentations Penrose theorem; and
- the positive self-normal-form witness for a supplied Einstein carrier.

The unconditional universal theorem is not yet complete.  Two
geometry-specific constructions remain visible in the signatures:

1. an Einstein carrier-extraction theorem for every complete intrinsic EEP;
2. a presentation-invariant Penrose rigidity certificate (or a more general
   non-Einstein rigidity theorem).

No `sorry`, `admit`, or custom `axiom` is used to fill either gap.

## TEP versus EEP classification layer

`EEPRH/TilingExtensionPlane.lean` corrects the direction of the earlier
classification interface.

* `TilingExtensionPlane` can be formed for an arbitrary projective tiling
  system.  It does not assume one prototile, aperiodicity, EEP arithmetic, or
  an Einstein normal form.
* `TilingExtensionPlane.CompleteEEP` states the intrinsic EEP property
  profile: scale-indexed fixed-carrier Fold, compatible scale lifting,
  complement recovery, irreducibility, sector coverage, one native
  prototile, global completion, and forced nonperiodicity.
* `CompleteEEP.toEinsteinCarrier` and
  `CompleteEEP.einsteinExtractable` construct the Einstein carrier and prove
  extractability.  `EinsteinExtractable` is not a field of `CompleteEEP`.
* `geometricFailure_of_noEinsteinNormalForm` proves that a native TEP with no
  Einstein normal form must fail the one-generator, global-completion, or
  forced-nonperiodicity test.

`EEPRH/TEPExamples.lean` supplies three executable controls.  A periodic
one-generator TEP, a complete two-generator TEP, and an arbitrarily deep
finite TEP all construct successfully, but each has a different machine-
checked EEP failure certificate.

This layer establishes the property-based TEP/EEP distinction without
assuming an Einstein extraction map.  The one-prototile and
forced-aperiodicity fields are intentionally supplied by the independently
proved geometry of the selected tiling system; they are not meant to be
derived from arithmetic alone.  The remaining implementation task is to
instantiate the complete profile from the published Hat substitution,
matching, recognizability, and aperiodicity results, together with the EEP
arithmetic and recovery constructions.

## Intrinsic Euler completion and finite spectral route

The analytic branch now proceeds directly from the checked EEP arithmetic.

`EEPRH/EEPPrimeProduct.lean` constructs every finite prime Euler product by
native `KCarrier.fold` and proves convergence to `riemannZeta` on
`1 < re s`.

`EEPRH/EEPXiCompletion.lean` constructs the unique entire analytic completion
`eepXi`, proves its functional equation and equality with the classical
completed Riemann function, and bridges its zero-location statement to
mathlib's exact `RiemannHypothesis`.

`EEPRH/EEPPrimeOperator.lean` realizes the finite prime Fold as an inverse
dynamical determinant of the Hermitian prime-log Hamiltonian.

`EEPRH/EEPHatScaleOperator.lean` gives an explicit unimodular change of basis
conjugating the published rank-four Hat substitution to a Hermitian matrix.
It also proves that the resulting canonical phase flow `exp (-i t H)` is
unitary for every real `t`.

`EEPRH/EEPHatEulerOperator.lean` constructs the explicit growing finite
Kronecker sum of the native Hat scale Hamiltonian and the finite prime-log
Hamiltonian. The operator is machine-checked Hermitian at every cutoff, so
all zeros of each centered finite determinant lie on the critical line.

`EEPRH/Analytic/HatEulerSpectralCandidate.lean` packages these matrices as a
concrete `FiniteHermitianSpectralFamily`; the finite-family interface is
therefore inhabited without assuming RH. Only the canonical completed
normalization/determinant convergence field remains.

The same module constructs a preferred chirality-completed family: the two
native Hat sectors carry opposite spectral polarizations, so reflection
supplies the finite spectral sign symmetry geometrically. Its Hermiticity and
finite critical-line zero theorem are also machine-checked.

`EEPRH/Analytic/Hurwitz.lean` and
`EEPRH/Analytic/SpectralLimit.lean` prove the exact limiting theorem:
a locally uniform limit of normalized centered determinants of finite
Hermitian matrices has all zeros on the critical line. Therefore

```text
EEPSpectralApproximation → RiemannHypothesis.
```

No inhabitant of `EEPSpectralApproximation` is defined. The growing
source-derived Hat–Euler Hermitian family is now explicit; proving its exact
completed determinant identity and locally uniform convergence to `eepXi`
(or deriving the necessary refined coupling) remains the one analytic
theorem needed by this route.

Two no-go modules prevent this obligation from being hidden:

* `EEPRH/Analytic/RawFoldBoundary.lean` proves that no ordinary
  cutoff-dependent multiplicative normalization of the existing raw Euler
  Fold can converge globally to `eepXi`, because every finite raw Fold
  vanishes at `0` while `eepXi 0 = 1/2`.
* `EEPRH/Analytic/CarrierFreedom.lean` proves that transparent carrier
  arithmetic can lift every entire function, including one with an
  off-critical zero. Thus carrier closure alone cannot locate the zeros of
  the distinguished Euler element.

The detailed theorem ledger is recorded in
`../../reports/eep_rh_formalization_status_2026-07-29.md`.

## Tile-first Euler/CAP analytic carrier

The latest analytic refactor reverses the earlier scalar-first dependency.
`EEPRH/AnalyticEEP/NativeEulerCAPTileFirst.lean` defines five kinds of Euler
cells—prime, Archimedean, pole, collar, and boundary—as closed CAP face
currents.  CAP substitution acts directly on those cells, and
`CompletedClosedEulerCAPCurrent` is a coherent inverse-limit family of the
resulting finite patches.

`EEPRH/AnalyticEEP/NativeIntrinsicEulerCAPCurrent.lean` constructs the
intrinsic Euler current in that carrier before reading any scalar boundary.
It proves the commuting chart between reciprocal Hat scale coordinates,
integral companion coordinates, and concrete closed CAP cycles.  The
completed Xi boundary and noncollapsed Mellin mode are then projections of
that single current rather than independent data supplied to a serializer.

`EEPRH/AnalyticEEP/NativeEulerCAPTileFirstLedger.lean` derives the exact raw
CAP scale and positive aggregate-energy laws.  At an intrinsic Xi zero, CAP
closure annihilates the expanding reciprocal CAP channel while the
contracting channel remains nonzero and contracts by the fixed conjugate Hat
scale.

The structural dependency inversion is complete, but it also isolates a
remaining operator distinction.  More precisely, the construction order is now
tile-first for the distinguished Euler current, but the carrier is not yet an
arithmetic-restrictive subtype.  `NativeEulerCAPTileFirstFreedom.lean` proves
that every arbitrary reciprocal phase-amplitude pair can still be realized by
a closed, substitution-coherent completed CAP current.  The occurrence and
cellular-boundary rules therefore do not yet make arithmetic and geometry
inseparable.

The RH-facing Mellin transfer multiplies the same mode
by the parameter-dependent factor
`etaReal ^ (sigma - 1 / 2)`, whereas raw CAP substitution uses the fixed Hat
scale eigenvalues.  `weightedMellin_ne_rawCAP_at_right_zero` proves that these
operators cannot be identified at a hypothetical zero with `sigma > 1/2`,
and `tileFirst_forwardAdmission_iff_criticalLine` proves that universal
parameter-weighted passivity of the tile-derived zero modes is equivalent to
the native critical-line law.  Consequently the tile-first carrier and its
raw conservation law are machine-checked, while a parameter-free proof of RH
still requires an independent arithmetic theorem connecting native
prime/Archimedean/pole routing to that parameter-weighted passivity law.

`EEPRH/AnalyticEEP/NativeEulerCAPAdmissible.lean` now implements the stricter
generated-carrier interface.  Its expression language contains only native
Hat/EEP atoms together with addition, negation, Fold, chirality, inflation,
and deflation; it has no constructor accepting an arbitrary phase value or
completed CAP current.  The canonical Euler program is proved to evaluate to
the tile-first Euler seed and hence to the same occurrence-refined current at
every depth.

This closes the interface-level scalar injection hole, but it also makes the
remaining theorem exact.  Structural generation reduces the analytic question
to the native theta--Mellin atom: universal forward completion of the generated
Euler program is proved equivalent to the native critical-line law.  The
project therefore does not declare weighted completion as part of legality;
doing so would place the desired zero-location theorem in the definition.

`EEPRH/AnalyticEEP/NativeGeneratedCompleteEEP.lean` implements the complete
three-layer interface.  Raw occurrence-refined CAP currents remain available
for geometry; admissible currents must be produced by the native expression
language; and `CompleteEEPAnalyticState` additionally requires the entire
parameter-weighted scale orbit to remain within its root norm.  Thus weighted
completion is now part of the intended EEP state definition rather than an
external predicate on an arbitrary serialized scalar.

The complete type is constructively inhabited by its native zero state.  Its
distinguished Euler program has a complete inhabitant on the forward centered
half-plane.  At a completed-Xi zero, Lean proves the exact converse:
`Nonempty (IntrinsicEulerCompleteEEPState sigma tau)` is equivalent to
`sigma <= 1/2`.  Universal membership of all closed Euler currents is therefore
equivalent to the native critical-line law and implies Mathlib's RH statement.
This packages the intended geometry/arithmetic inseparability correctly while
leaving universal Euler membership as an explicit theorem rather than hiding
it in a serializer.

`EEPRH/AnalyticEEP/NativeThetaMellinCAPCertificate.lean` carries the next
step through to an exact positive-energy boundary.  A
`ThetaMellinCAPCertificate` assigns nonnegative residual energies to the five
native Euler/CAP cell kinds and requires their sum, together with the visible
parameter-weighted Mellin energy, to equal the root energy.  Lean proves that
such a certificate implies forward admission and constructs the corresponding
complete-EEP state.

The same module also classifies the certificate completely at closed Euler
zeros: existence is equivalent to `sigma <= 1/2`, no certificate can exist at
a hypothetical strict-right-half zero, and universal certificate existence is
equivalent to `NativeXiCriticalLineLaw`.  A diagnostic constructor records the
scalar energy deficit once the forward inequality is supplied, but is marked
non-geometric because it does not derive the residual channels from CAP local
rules.  Thus the remaining mathematical target is a primitive local
theta--Mellin/CAP routing theorem producing those nonnegative cell energies
without assuming forward admission or any equivalent zero-location law.  The
present PF/CAP carrier cannot obtain it merely by appending a nonnegative
detail channel when the visible multiplier is greater than one.

`EEPRH/AnalyticEEP/NativePrimitiveThetaMellinCAPNoGo.lean` tests the direct
primitive realization rather than leaving that possibility informal.  One
occurrence-derived CAP substitution contracts the surviving channel by
`etaConjReal`; dividing out that fixed factor returns the source channel
exactly.  Applying the theta--Mellin weight to this normalized channel is
therefore definitionally the existing parameter-weighted visible transfer.
At a completed-Xi zero it is contractive exactly for `sigma <= 1/2`, and on a
hypothetical strict-right-half zero its energy already exceeds the root
energy.  Lean then proves that no nonnegative assignment to the five residual
CAP cell kinds can close a positive lossless ledger there.  This rules out
normalization, coordinate reinterpretation, or an appended positive detail
channel as the missing primitive identity.

`EEPRH/AnalyticEEP/NativeEulerCAPSourceCouplingAudit.lean` then checks whether
the current intrinsic five-cell program already implements the stronger
source-coupled operator.  It does not: the program contains no `.prime` or
`.primePower` atom in any cell.  The cell named `primeCell` contains the
already-completed monolithic `thetaMellin` atom, the pole cell folds the same
atom with the parameter polynomial, and the collar and boundary cells are
zero.  The code therefore places analytically prepared amplitudes into CAP
cycles; it does not yet derive the theta--Mellin continuation from interacting
local prime, Archimedean, pole, collar, and boundary routes.

A genuine replacement operator must put prime powers in its periodic-orbit or
trace data, not simply in its self-adjoint eigenvalue list, couple the
Archimedean and pole channels before completion, and prove that its completed
determinant/readout is native Xi.  The finite prime transfer determinant and
finite Hermitian Hat--prime family currently formalize those two sides
separately; no theorem identifies their completed limit.

`EEPRH/AnalyticEEP/NativePrimeOrbitTransfer.lean` now completes the first
part of that replacement exactly.  At every finite cutoff the `k`-fold trace
of the prime transfer is proved to be the sum of the prime-power return
weights `exp (-k*s*log p)`.  Prime powers therefore arise from repeated
returns of primitive prime channels rather than being placed in an eigenvalue
list.  The determinant of those primitive channels is proved to be the finite
Euler denominator.

`EEPRH/AnalyticEEP/NativeSourceCoupledEulerTransfer.lean` packages the prime
transfer, the Archimedean Gamma factor, and the two pole reservoirs into one
finite completed transfer system.  Its determinant response is exactly the
decoded finite Hat Euler Fold and converges to `eepXi` on `re s > 1`.
Uniqueness of analytic continuation proves that any entire completion of
these exact responses is `eepXi`.  The raw finite responses nevertheless
vanish at `s = 0`, while `eepXi 0 = 1/2`; hence the global completion cannot be
the unrenormalized pointwise determinant limit.

`EEPRH/AnalyticEEP/NativePrimeHatClockObstruction.lean` proves the carrier
consequence: `log 2` and `log 3` are not positive integral multiples of one
common time step, by unique factorization.  Therefore one rank-one Hat
inflation clock cannot generate the prime orbit spectrum.  Any genuine
completed operator must use an infinite prime-indexed family of Hat/CAP
channels, or an equivalent infinite-rank arithmetic source.  What remains is
not finite source coupling; it is the construction of a renormalized
self-adjoint/graded infinite operator whose determinant is this unique
completion while retaining the Hat recovery and scale laws.

`EEPRH/AnalyticEEP/NativeInfinitePrimeHatTransfer.lean` now constructs the
forced infinite carrier rather than merely naming it.  Its Hilbert space is
`l² (PrimeIndex × TwoSidedHierarchy, C)`: every primitive prime has its own
arithmetic orbit channel, and every channel is fibred over the authenticated
two-sided Hat inflation hierarchy.  On `0 ≤ re s`, the diagonal transfer
multiplies the `p`-channel by `p^(-s)`.  Lean proves that this is a bounded
operator of norm at most one, gives its exact coordinate action, and proves
that it preserves a one-channel state while producing the expected repeated
prime-return weights.  The action is constant along the Hat-scale fibre, so
the arithmetic source and legal hierarchy now coexist in one genuine
infinite operator carrier.

This closes the carrier-rank gap but not the completed determinant theorem.
The diagonal operator itself is not trace class, and the raw Euler
determinants require Archimedean/pole renormalization.  A completed
Fredholm/zeta-regularized determinant and a self-adjoint generator whose
critical-line law is derived from the CAP dynamics remain unconstructed.
Those are analytic operator theorems, not missing finite routing data or a
missing Hilbert carrier.

`EEPRH/AnalyticEEP/NativeSummablePrimeHatTransfer.lean` removes the infinite
scale multiplicity from the determinant line without discarding the ambient
Hat carrier.  It selects the canonical central marked Hat hierarchy in each
prime fibre, acts there by `p^(-s)`, and annihilates the remaining coordinate
fibres.  The operator is bounded on `0 ≤ re s`; on `1 < re s`, Lean proves
that the norms of all nonzero diagonal eigenvalues are summable.  Thus the
Euler half-plane now has the exact diagonal nuclearity data for one
determinant contribution per primitive prime.  The existing finite
determinant theorem supplies its cutoff determinants and the finite completed
responses converge to native `eepXi` on that half-plane.

What this still does not provide is a self-adjoint Hilbert--Pólya operator
whose centered spectral determinant is that analytic continuation.  The
prime-log Hamiltonian generates the Euler transfer, while the separately
constructed finite Hermitian centered determinants have critical-line zeros;
proving that a completed infinite Hermitian determinant equals `eepXi` would
be the RH-strength bridge itself.  It has not been inserted as a definition
or assumption.

`EEPRH/AnalyticEEP/NativeHatArithmeticHeatTrace.lean` constructs the global
multiplicative arithmetic Hamiltonian rather than stopping with primitive
prime fibres.  State `n + 1` has energy `log (n + 1)`; every finite
Hamiltonian truncation is Hermitian, and its complex-time heat flow has
weight `(n + 1)^(-s)`.  On `re s > 1`, the infinite heat eigenvalues are
absolutely summable and their trace is exactly `riemannZeta s`.  Coupling the
same trace to the native Gamma/pole line produces exactly `eepXi s`.  Hence
the full Euler half-plane now has a source-derived Hat heat-trace realization
and a unique entire scalar completion.

`EEPRH/AnalyticEEP/NativeHatXiSelfAdjointCompletion.lean` formalizes the
remaining distinction.  `EntireHatHeatCompletion` is unconditionally
inhabited and uniquely equals `eepXi`.  By contrast,
`ChiralHatXiSelfAdjointCompletion` requires zero-free entire normalizers for
the explicit chiral Hat--Euler Hermitian matrices and locally uniform
convergence of their centered determinants to `eepXi`.  Lean proves that an
inhabitant gives Mathlib's exact `RiemannHypothesis`, and that under `not RH`
the type is empty.  No inhabitant is declared.  This prevents the heat-trace
identity from being silently substituted for the Hilbert--Pólya determinant
identity.

The same module now proves the first exact audit theorem for that diagnostic
interface.  If a centered zero of the explicit chiral finite family persists
through all sufficiently large cutoffs, every admissible zero-free
normalization leaves it fixed, and locally uniform convergence forces that
point to be an actual zero of `eepXi`.  Consequently, a nested direct sum of
independent prime blocks cannot be promoted merely by choosing a clever
scalar normalizer.

`EEPRH/AnalyticEEP/NativeExistingEulerCouplingCrosswalk.lean` records the
important correction: global prime coupling was already constructed in the
native all-prime Cauchy/Fold completion, identified with the finite
source-coupled Euler transfer response, and projected through the common CAP
boundary/Mellin current.  The later Hermitian candidate simply did not use
it.  Lean now proves both halves in one place: the source coupling exists,
while the Hermitian Kronecker-sum control has zero entries between distinct
prime blocks.  This identifies the correct integration theorem as a
Hermitian/Fredholm realization of the existing Fold/CAP coupling, rather than
the invention of another cross-prime algebra.

`EEPRH/AnalyticEEP/NativeFoldCAPHermitianFredholmRealization.lean` now proves
that integration theorem.  At every finite cutoff, the native prime Fold is
the inverse dynamical determinant of the scale flow generated by the
Hermitian prime-log Hamiltonian; adjoining the Gamma/pole line recovers the
finite source-coupled CAP response exactly.  At infinite cutoff, Lean proves
absolute summability of the nonzero diagonal prime eigenvalues on `re s > 1`.
The multiplicative arithmetic Hamiltonian is Hermitian at every finite
cutoff, its infinite heat trace is zeta, and its completed response is
`eepXi`.  This supplies the source-coupled Hermitian/dynamical-Fredholm and
heat-trace realization without using the prime-separable Kronecker-sum
control.  It does not identify a centered self-adjoint determinant with Xi's
zeros; that Hilbert--Polya statement remains distinct from the realized
Euler determinant and heat trace.

`EEPRH/AnalyticEEP/NativeFoldCAPCenteredDeterminantBoundary.lean` closes the
first direct centered-determinant attempt.  Every realized finite Fold/CAP
response is zero at `s = 0`, while `eepXi 0 = 1/2`.  Lean therefore proves
that no multiplicative normalization whatsoever can make these responses
converge pointwise on the whole plane, and hence none can converge locally
uniformly as a centered Xi spectral family.  It also proves that the type of
centered spectral approximations which identify their finite approximants
with normalized raw Fold responses is empty.  Consequently the remaining
Hilbert--Polya route must construct a genuinely renormalized CAP operator;
it cannot reuse the Euler-half-plane determinant with a scalar wrapper.

`EEPRH/AnalyticEEP/NativeHedenmalmThetaGaugeCandidate.lean` supplies the
correct non-scalar centered replacement candidate.  It defines the
differentiated Jacobi-theta kernel, its bilateral logarithmic Mellin
transform, logarithmic momentum, theta gauge, canonical lower-boundary mode,
and operator-pencil residual.  The centered parameter is
`alpha = tau + I * (1/2 - sigma)`, and Lean proves that uncentering it recovers
the existing `eepXi (sigma + I*tau)` coordinate exactly.  The formulas are
derived from Hedenmalm's 2026 theta-gauge boundary-value construction rather
than from a list of Xi zeros.

`EEPRH/AnalyticEEP/NativeCenteredThetaGaugePencil.lean` packages the exact
positive realization criterion on a separate operator domain, so the scale
generator may be genuinely unbounded.  Lean proves algebraically that a
nonzero mode in a symmetric positive pencil has real `alpha`; a completed
centered theta/CAP pencil therefore implies the native critical-line law and
Mathlib's exact `RiemannHypothesis`.  It also proves the gauge-quotient
descent criterion: a visible operator satisfying `A (L u) = L (D u)` can
exist only if `D` preserves `ker L`.  This makes the required role of CAP
recovery precise; quotienting by the theta gauge kernel does not by itself
define the centered operator.

`EEPRH/AnalyticEEP/NativeCenteredThetaCAPMetricBoundary.lean` tests the
authenticated CAP conservation form against that positive criterion.  The
form is exactly Lorentzian: the native directions `(1,1)` and `(1,-1)` have
energies `10` and `-2`.  Lean proves that it is not positive semidefinite and
cannot be the square of a Hilbert norm.  Thus CAP already supplies a
lossless Krein/symplectic ledger, while the still-open construction is a
positive, information-preserving recovery metric that symmetrizes the
concrete theta-gauge pencil.  The corresponding axiom audit is
`EEPRH/Tests/NativeCenteredThetaGaugePencilAudit.lean`.

`EEPRH/AnalyticEEP/NativeChiralCAPPositiveMetric.lean` then repairs that
*local* signature obstruction using Hat chirality itself.  If
`G = [[2,3],[3,2]]` is the CAP Lorentz form and
`J = [[0,1],[1,0]]` exchanges the two chiral companion channels, then
`P = JG = [[3,2],[2,3]]`.  Lean proves

`x^T P x = (5 (x₀+x₁)^2 + (x₀-x₁)^2) / 2 > 0`

for every nonzero CAP vector and proves `S^T P = P S` for the authenticated
companion substitution `S`.  It also constructs the integral rank-four
embedding `(x,y) |-> (x+y,x+y,x,y)`, proves that its ordinary Euclidean norm
is exactly the `P`-energy, proves injectivity, and complexifies the construction
to a genuine positive Hilbert carrier.  The resulting generalized CAP pair is
machine-checked symmetric.  What remains is to lift this local chiral metric
through the full differentiated-theta gauge domain and prove that its
canonical boundary modes are preserved; no longer is the missing object an
unspecified positive CAP form.

`EEPRH/AnalyticEEP/NativeChiralCAPFiberHilbertLift.lean` proves that this
repair survives analytic completion.  For an arbitrary complex Hilbert
coefficient space `H`, it constructs the two-channel companion domain, the
four-channel positive carrier, and the fibrewise maps

`(x,y) |-> (x+y,x+y,x,y)` and `(x,y) |-> (-y,x+3y)`.

Lean proves the positive embedding injective and the generalized CAP pair
symmetric for every such `H`.  Thus the positive structure is available over
an eventual scale-function or `L²` carrier and is not merely a scalar matrix
identity.

`EEPRH/AnalyticEEP/NativeBilateralThetaCAPSeam.lean` constructs the two
boundary completions that the theta gauge itself demands.  The lower channel
integrates from `-∞` to the scale cut and the upper channel integrates from
the cut to `+∞`.  Lean proves, under ordinary integrability, that their
difference is

`exp (-I*alpha*x) * centeredThetaMellinTransform alpha`.

Hence the two channels glue at one cut if and only if their global Mellin
seam vanishes, and gluing at one cut implies gluing at every cut.  Under the
explicit theta--Xi Mellin identity this is exactly the centered Xi zero
condition.  The closed seam lies on the chiral diagonal and embeds as the
positive four-channel state `(2u,2u,u,u)`.

These modules leave one precise Hilbert--Pólya theorem rather than an
unspecified carrier: prove that the differentiated theta evolution on the
bilateral seam is symmetric after the fibrewise positive CAP lift.  That
global differential-domain identity would inhabit `CenteredThetaCAPPencil`
and the existing theorem would then yield Mathlib's `RiemannHypothesis`.
No such inhabitant is declared by the current source.

The bilateral seam module also proves an exact boundary on the completed
construction: a nonzero closed seam `(u,u)` cannot satisfy the centered
eigenmode equation using the fixed local companion matrix alone.  Its two
coordinates would force the incompatible equations `alpha = 1` and
`5u = 0`.  Therefore the last generator must combine CAP routing with the
logarithmic differential scale evolution; replacing that global evolution by
one finite substitution matrix would be mathematically incorrect.
