# Phase 5 — analytic and operator review

## 1. Scope, controls, and phase verdict

This is the phase-5 work product required by
`docs/EEP_RH_EXHAUSTIVE_AUDIT_PROTOCOL.md`. The protocol and
`docs/EEP_RH_PRIOR_ROUTE_CROSSWALK.md` were read before the source audit.
The controlling assignment is every row of `audit/MASTER_FILE_LEDGER.tsv`
whose reviewer contains `analytic`:

| assigned artifact | count |
|---|---:|
| production modules in `EEPRH/AnalyticEEP` | 365 |
| test/audit modules | 143 |
| assigned source total | **508** |
| master-assigned infrastructure audit document | 1 |
| total master rows assigned to analytic review | **509** |
| additional operator/analytic documents independently cross-checked | 71 |

Every assigned source is recorded in `audit/ANALYTIC_FILE_LEDGER.tsv`.
Every phase-facing document, including the newly assigned absolute audit
path `audits/ANALYTIC_INFRASTRUCTURE_AUDIT.md`, is recorded in
`audit/ANALYTIC_DOC_LEDGER.tsv`. Documents are secondary evidence; plans
and execution narratives were checked against Lean declarations rather than
used as substitutes for them.

No source was changed. Only the three phase-5 audit artifacts were written.
No million-state computation or numerical frontier search was run.

### Verdict

The repository contains substantial unconditional analytic and operator
mathematics:

1. the native Euler, theta, Gamma, pole-removal, Mellin-splitting,
   holomorphy, reflection, and global classical-Xi comparison are proved on
   their stated domains;
2. the continuous logarithmic-scale theta/CAP operator has a genuine dense
   Schwartz domain, closed graph realization, explicit Fourier resolvents,
   and an unconditionally self-adjoint minimal closure with a unitary
   full-carrier Cayley transform;
3. a centered Xi zero produces a concrete nonzero ordinary \(L^2\) theta
   state and a closed source seam;
4. the missing load-bearing theorem is that this particular state is an
   eigenedge of a fixed parameter-independent positive self-adjoint graph,
   or of a newly constructed source-aware self-adjoint relation;
5. an independent self-adjoint prime-log/fixed-source colligation and Weyl
   response exist, but no theorem identifies that response with the
   theta/Xi counterterm;
6. independent determinant functions exist, but none is proved to be a
   centered Xi determinant. The relative response proved equal to Xi
   contains the already authenticated theta/Xi readout in its definition.

Accordingly, phase 5 validates the analytic continuation and the principal
self-adjoint constructions but supports only a **conditional reduction**, not
an unconditional theorem of Mathlib's `RiemannHypothesis`.

## 2. Executive claim matrix

| claim | status | controlling result | exact boundary |
|---|---|---|---|
| positive-real restricted Euler product | proved | `NativeAnalyticEulerEEP` | integral exponent \(k\ge2\) |
| native complex Euler series/product | proved | `NativeSpectralEulerHalfPlane` | \(\Re s>1\) |
| native Euler nonvanishing | proved | `NativeSpectralEulerNonvanishing.spectralAllNaturalValue_ne_zero` | \(\Re s>1\) |
| native/classical Euler agreement | proved | `NativeClassicalEulerAgreement` | \(\Re s>1\) |
| theta reciprocity with neutral mode | proved | `NativeArithmeticThetaReciprocity` | exact Poisson identity |
| theta–Gamma–Euler Mellin bridge | proved | `NativeRenormalizedEulerThetaBridge`, `NativeSpectralThetaMellinBridge` | interchanges justified by summability/integrability |
| split Mellin continuation/reflection | proved | `NativeSplitMellinContinuation`, `NativeCompletedXiEEP` | everywhere-defined paired large-time expression |
| native Xi entire | proved | `NativeXiHolomorphy` | dominated differentiation under the integral |
| global native Xi = project `eepXi` | proved | `NativeClassicalXiGlobalAgreement.transportedNativeXi_eq_eepXi` | analytic uniqueness from \(\Re s>1\) |
| centered theta transform = centered Xi | proved | `NativeCenteredThetaXiNormalization.normalizedCenteredThetaMellinTransform_eq_centeredXiEEP` | global scalar identity |
| continuous CAP closure self-adjoint | proved | `continuousThetaCAPMinimalClosedOperator_isSelfAdjoint_unconditional` | no Xi/reality premise |
| maximal adjoint and Schwartz graph core | proved | `NativeContinuousThetaCAPEssentialSelfAdjoint` | no Xi/reality premise |
| full-carrier Cayley unitary/equivalence | proved | `NativeContinuousThetaCAPCayleyBridge` | packages the same graph |
| Xi-zero theta state nonzero and \(L^2\) | proved | `NativeContinuousThetaXiZeroL2Mode`, `NativeContinuousThetaXiZeroCanonicalCarrier` | assumes the scalar zero only |
| Xi-zero state belongs to fixed CAP graph | **not constructed** | `CanonicalClosedThetaGraphAdmission` | missing eigenedge |
| core graph approximation | **not constructed** | `CanonicalThetaCoreGraphApproximation` | existence is equivalent to graph admission |
| fixed-source colligation self-adjoint | proved | `NativeEulerAPFixedSourceSelfAdjointColligation` | fixed source/real anchor |
| infinite fixed-source Weyl/Herglotz law | proved | `NativeEulerAPInfiniteFixedSourceWeylResponse` | off the real axis |
| fixed-source Weyl = theta/Xi counterterm | **not constructed** | `FixedSourceThetaCountertermRealization` | one source/anchor must work for all parameters |
| independent centered self-adjoint determinant = Xi | **not constructed** | determinant boundary modules and `ChiralHatXiSelfAdjointCompletion` | no completion inhabitant constructed |
| native critical-line law implies Mathlib RH | proved conditionally | `NativeRiemannReduction.riemannHypothesis_of_nativeXiCriticalLine` | critical-line law unproved |

## 3. Native Euler analysis

`NativeAnalyticEulerEEP` begins with an honest restricted ray. For an
integral inverse-power homomorphism with exponent \(k\ge2\), it proves
`inversePowerHom_summable`, invokes Mathlib's Euler-product theorem, proves
finite-prime convergence to the Dirichlet sum, and establishes positivity and
nonvanishing. It does not claim complex continuation.

`NativeSpectralEulerHalfPlane` moves to the two-real-coordinate
`PhaseScalar`, a faithful native copy of the complex field. On
\(\sigma>1\), it proves absolute summability of the natural-number family,
the infinite prime Euler-product identity, convergence of finite prime
cutoffs, and transport into the native EEP carrier.

`NativeSpectralEulerNonvanishing` constructs the native Möbius Dirichlet
inverse. The convolution and fibre rearrangement are justified on the same
absolute-convergence half-plane and give

\[
  \operatorname{Euler}(s)\operatorname{Mobius}(s)=1.
\]

Thus nonvanishing is proved on \(\Re s>1\), not in the critical strip.
`NativeClassicalEulerAgreement` maps the classical zeta Dirichlet series
through a continuous injective native scalar map and compares exact
`HasSum` statements. It obtains equality and compatible finite-prime
convergence on \(\Re s>1\); it does not use the product as analytic
continuation.

## 4. Theta, Gamma, pole removal, and Mellin continuation

The real and spectral Gamma modules define the relevant improper integrals,
prove integrability on their stated half-planes, establish recurrence and
transport formulas, and prove the holomorphy needed downstream. The
Archimedean and pole modules retain the \(s(s-1)\), Gamma,
power-of-\(\pi\), and neutral-reservoir factors explicitly.

`NativeArithmeticThetaReciprocity` applies Mathlib's Gaussian Poisson
summation and restores the omitted constant mode. Its reciprocal-scale law is
an exact identity. The downstream renormalized theta is
\(2\sum_{n\ge1}e^{-tn^2}\), with the constant reservoir carried separately.

`NativeRenormalizedEulerThetaBridge` proves theta convergence and tail
bounds, integrability of each Mellin-weighted heat mode, summability of the
integrals of the norms, the finite identity before passage to the limit, and
the infinite integral/sum interchange. The result is the Gamma-times-Euler
formula.

`NativeSpectralThetaMellinBridge` repeats this in the full native phase
carrier. The theorem
`integral_renormalizedSpectralThetaMellin_eq_nativeGammaEuler` is supported
by explicit norm majorants and an \(L^1\)-summable family; it is not a formal
unjustified Fubini step.

`NativeSplitMellinContinuation` performs the exact inverse-scale
substitution on the small-time integral, applies theta reciprocity, and keeps
the neutral reservoir terms. Large-time integrability is proved for every
parameter. Some earlier theorems in `NativeCompletedXiEEP` expose
small-time identity/integrability as premises; later modules, especially
`NativeNormalizedOuterMellinAgreement`, discharge them. They are not
premises of the final global comparison.

`NativeCompletedXiEEP` defines

\[
 \operatorname{nativeXiEEP}(s)
 =\frac12+\frac14s(s-1)
   \bigl(\text{paired large-time Mellin integral}\bigr)
\]

and proves its reflection law.

`NativeXiHolomorphy` constructs a Euclidean native field model,
differentiates the Mellin density, proves locally uniform integrable bounds
for both density and derivative, and applies
`hasDerivAt_integral_of_dominated_loc_of_deriv_le`. It proves the paired
integral and native Xi holomorphic/entire. The named Cauchy-analyticity
interface near the end is also inhabited.

## 5. Global agreement with classical Xi

The comparison is unconditional and proceeds in three auditable stages.

1. `NativeClassicalXiAgreement` proves on \(\Re s>1\) that the native
   completion maps to `EEPRH.Hat.eepXi\), commuting the faithful map through
   the Gamma integral and using the Euler-series agreement.
2. `NativeClassicalXiGlobalAgreement` constructs a complex-linear
   isometric field equivalence, transports differentiability, and defines
   `transportedNativeXi`.
3. `transportedNativeXi_eq_eepXi` applies analytic uniqueness on connected
   \(\mathbb C\), using equality on the nonempty open Euler half-plane.

The global native-carrier form,
`nativeXiEEP_eq_complexToNativePhase_eepXi`, holds for every real coordinate
pair. It has no zero-location, RH, admission, passivity, or spectral premise.

`NativeCenteredThetaXiNormalization` gives a second global scalar
representation. It proves positive- and negative-logarithmic-tail
integrability, integrability of the full bilateral density for every complex
parameter, an explicit derivative majorant, differentiability under the
integral, entire normalization, half-plane agreement, and finally
`normalizedCenteredThetaMellinTransform_eq_centeredXiEEP` by analytic
uniqueness. This is an unconditional theta representation of the scalar
function, not a fixed-source Weyl function or self-adjoint determinant.

## 6. Exact zero formulation and Mathlib RH

Mathlib's `RiemannHypothesis` says that every zero of `riemannZeta` which
is not a negative even trivial zero and is not \(1\) has real part \(1/2\).

The project defines

\[
 \operatorname{eepXi}(s)
 =\frac{s(s-1)\operatorname{completedRiemannZeta}_0(s)+1}{2},
\]

proves it entire and reflection invariant, and proves
`eepXi_eq_zero_of_nontrivial_riemannZeta_zero`. Consequently
`riemannHypothesis_of_eepXi_critical` is an exact sufficient reduction to
Mathlib's proposition.

The faithful phase embedding plus global comparison yields, pointwise,

\[
 \operatorname{nativeXiEEP}(\sigma,\tau)=0
 \quad\Longleftrightarrow\quad
 \operatorname{eepXi}(\sigma+i\tau)=0.
\]

Both directions follow from equality and injectivity, although the repository
does not package this as one named `iff`. Separately, it packages only the
direction needed from every Mathlib nontrivial zeta zero to an `eepXi`
zero; there is no named two-way equivalence with a nontrivial-zero subtype.

`NativeRiemannReduction` defines
`NativeXiCriticalLineLaw := ∀ σ τ, nativeXiEEP σ τ = 0 → σ = 1/2` and
proves `riemannHypothesis_of_nativeXiCriticalLine`. It also proves
equivalences/reductions involving zero-mode passivity, Mellin selection, and
reservoir witnesses. None of those RH-strength laws is constructed by the
unconditional analytic chain.

## 7. Convergence and interchange audit

| operation | proved justification | domain | not proved |
|---|---|---|---|
| Dirichlet `tsum` and Euler product | absolute summability plus Mathlib Euler-product theorem | \(\Re s>1\) | no product continuation into the strip |
| finite prime product to Euler value | canonical finite-set/filter convergence | \(\Re s>1\) | no centered Xi determinant limit |
| Möbius convolution/double sum | absolute summability and fibre rearrangement | \(\Re s>1\) | no claim at \(\Re s\le1\) |
| theta `tsum` through Mellin integral | summability of integrals of norms; finite identity first | stated Mellin half-plane | no interchange outside the proved majorant |
| small-time to large-time integral | exact change of variables and theta reciprocity | later-discharged integrability hypotheses | not a heuristic modular substitution |
| derivative through Xi integral | local integrable derivative majorant | every center point | no derivative of a formal product |
| bilateral centered-theta transform | separate positive/negative tail estimates | every complex parameter | no spectral measure inferred |
| finite determinant products | exact block determinant formulas | finite cutoffs | not automatically a Fredholm determinant of the limit |
| finite-rank to compact transfer | operator-norm convergence | determinant-bridge domain | no library trace-class determinant of the limit |
| prime \(\det_2\) cutoffs | summable local deviations and nonzero product | \(\Re s>1/2\) | divergent raw trace is not suppressed |
| finite Weyl packets to infinite response | absolute scalar series and Finset-filter convergence | \(\Im z\ne0\) | no operator-norm resolvent/determinant convergence to Xi |
| theta cutoffs in \(L^2\) | tail estimates and norm convergence | canonical theta profile | no residual convergence for the existing CAP graph |
| Schwartz core norm approximation | core density | Hilbert norm | graph-norm residual is precisely the missing admission |

No unjustified limit/product/determinant exchange was found in the
unconditional scalar analytic chain. Determinant modules generally stop at a
product or compact-operator limit when the library lacks the required
infinite Fredholm-determinant API.

## 8. Nonvanishing

The following are genuinely proved on their stated domains:

- native Euler/Dirichlet value on \(\Re s>1\), by the Möbius inverse;
- the relevant Gamma factors where used;
- regularized prime local factors and `nativePrimeDet₂` on
  \(\Re s>1/2\);
- the independent fixed-source Weyl denominator off the real axis, by the
  Herglotz imaginary-part identity;
- positive determinant profiles formed from finite block products;
- the concrete canonical Xi-zero theta state/gauge, after assuming the
  scalar Xi zero.

These do not compose to unconditional Xi zero-freeness:

- `nativePrimeDet₂` is nonzero and therefore cannot carry Xi zeros;
- the fixed-source Weyl denominator is nonzero off the real axis, but is not
  proved equal to the theta/Xi counterterm;
- the theta counterterm satisfies
  \(C_\theta(s)=\operatorname{eepXi}(s)\operatorname{nativePrimeDet}_2(s)\),
  but this formula uses the already proved theta-Xi scalar identity.

## 9. Hilbert carriers and completions

`PFMeasure`, `StationaryMeasure`, `PFCylinderAdjunction`,
`CylinderHilbert`, and `CylinderTower` construct positive finite cylinder
measures and Hilbert energies. Normalized refinement is an isometry with the
expected adjunction.

`AnalyticDirectLimit` constructs the metric inductive limit and completion
with isometric dense finite-cylinder images.
`AnalyticHilbertDirectLimit` separately constructs the algebraic
inner-product direct system and Hilbert completion, then identifies it
isometrically and surjectively with the metric completion. This is a genuine
Hilbert direct-limit construction.

`NativeMultiplicativeCylinderCarrier` preserves multiplicative refinement
but explicitly lacks the \(L^2\)-isometry needed for that Hilbert completion.
`NativeMultiplicativeUniformCompletion` instead produces a complete normed
commutative real algebra with dense finite images. It is Banach-algebraic,
not Hilbert spectral.

`TwoSidedScaleFlow` constructs counting-\(\ell^2\) over two-sided legal
states and a unitary reindexing action. `NativeScaleOperator` is a bounded
self-adjoint contraction formed from normalized shift and reverse shift. It
is not the unbounded logarithmic generator and is not proved to have Xi zeros
as spectrum.

The 2026-07-29 `audits/ANALYTIC_INFRASTRUCTURE_AUDIT.md` correctly warned
that the original abstract realization interface was RH-equivalent and
recommended independently building the carrier, operator, determinants, and
classical comparison. Later modules do cumulatively discharge much of that
baseline: they construct cylinder measures/direct limits, the native entire
Xi and global classical comparison, finite Hermitian/determinant models, and
an explicit continuous self-adjoint CAP operator without needing a formal
Stone theorem. They do **not** complete the originally proposed independent
locally-uniform Hermitian determinant convergence/Hurwitz route to Xi.

## 10. Continuous theta/CAP self-adjoint operator

### 10.1 Carrier and domain

`NativeContinuousThetaCAPHilbertCarrier` builds a finite three-role,
two-channel coefficient fibre; a faithful chiral four-channel positive
embedding; a completed \(L^2(\mathbb R)\) carrier; and a continuous left
inverse proving injectivity and closed range. The Schwartz-to-\(L^2\)
inclusion is injective and dense. The operator core is the actual image of
coefficient-valued Schwartz functions, not all of \(L^2\).

### 10.2 Core, closure, and self-adjointness

`NativeContinuousThetaCAPUnboundedPencil` defines

\[
 A_0=-i\,\frac{d}{dt}+S_{\mathrm{CAP}}
\]

on the dense Schwartz image. Integration by parts proves momentum symmetry;
finite-fibre positive-metric symmetry handles the companion. The
`LinearPMap` is closable, and
`continuousThetaCAPMinimalClosedOperator` is its closed graph closure.

`NativeContinuousThetaCAPFourierCore` gives a vector-valued Plancherel
unitary, sends momentum to multiplication by \(2\pi\xi\), and proves the CAP
companion commutes with Fourier transform.

`NativeContinuousThetaCAPResolventCore` constructs explicit inverses for
both imaginary shifts of the two-by-two symbol. The denominator is proved
nonzero for real \(\xi\), the inverse preserves smooth compact support, and
the shifted core ranges contain a dense family.

`NativeContinuousThetaCAPEssentialSelfAdjoint` applies the von Neumann
imaginary-range criterion and proves unconditionally:

- `continuousThetaCAPMinimalClosedOperator_isSelfAdjoint_unconditional`;
- `continuousThetaCAPMinimalClosedOperator_eq_maximal_unconditional`;
- maximal-domain equality;
- `continuousThetaCAPSchwartzIsMaximalCore_unconditional`.

No Xi zero, critical-line law, graph admission, or real-parameter premise
occurs in these theorems.

### 10.3 Cayley transform and positive relation

`NativeContinuousThetaCAPCayleyBridge` proves the \(G-i\) and \(G+i\)
graph ports have the needed bijectivity, constructs a unitary full-carrier
Cayley transform, and proves exact equivalence between the unbounded graph
equation and the bounded Cayley phase equation.

`NativeContinuousThetaPositiveSpectralRelation` packages the graph of the
fixed operator as a parameter-independent positive self-adjoint relation.
Every nonzero admitted edge \((x,-\alpha x)\) has
\(\operatorname{Im}\alpha=0\).

Cayley packaging does not prove the canonical theta state is in the graph; it
proves Cayley admission and graph admission are the same missing fact.

## 11. Ordinary \(L^2\) modes versus generalized modes

`NativeContinuousThetaGeneralizedSpectralMode` defines
`IsGeneralizedDivisionFreeThetaMode` by a pointwise division-free equation
and a nonzero gauge. Both lower and upper theta completions satisfy it for
**every** complex \(\alpha\). At a centered Xi zero their bilateral seam
also closes.

`not_every_generalizedDivisionFreeThetaMode_has_real_parameter` uses the
explicit parameter \(\alpha=i\). Thus a visible generalized solution is not
evidence of self-adjoint \(L^2\) spectrum.

`NativeContinuousThetaXiZeroL2Mode` proves that a centered Xi zero glues the
tails into a genuine \(L^2\) profile and proves
`centeredThetaModeLp_ne_zero`.
`NativeContinuousThetaXiZeroCanonicalCarrier` embeds it faithfully into
the positive CAP Hilbert carrier and proves
`canonicalClosedThetaPositiveState_ne_zero`.
`NativeContinuousThetaXiZeroSourceCarrier` constructs a source-retaining
profile, proves exact source erasure to the energy state, and proves its seam
closes at a centered Xi zero.

What is not proved is

\[
  (\Psi_\alpha,-\alpha\Psi_\alpha)
  \in \operatorname{graph}(G_{\mathrm{CAP}}).
\]

`CanonicalClosedThetaGraphAdmission` names exactly this proposition.
`NativeContinuousThetaXiZeroPositiveLift` packages the same needed edge as
`PositiveThetaSpectralLift`; universal lifts are a premise in its RH
theorem, not a constructed family. Ordinary \(L^2\) membership is proved.
Membership in the unbounded operator domain and the eigen-equation are not.

## 12. Profile-faithful completion and graph boundary

The profile-faithful modules repair an earlier scalar-readout loss. They
construct finite Hat states retaining complete profiles, positive chiral
channels, source/detail memory, and two-sided scale address. They prove
coherence, norm and cutoff convergence, and exact source-aware unitary
identities.

They do not close the operator edge:

- `NativeProfileFaithfulHatThetaCoreApproximation` gives unconditional
  Schwartz-core **norm** approximants;
- `CanonicalThetaCoreGraphApproximation` adds convergence of the actual
  CAP pencil residual;
- `nonempty_coreGraphApproximation_iff_graphAdmission` proves its existence
  equivalent to canonical graph admission;
- `NativeFaithfulHatThetaCompletedGraphLimit` correctly derives graph
  membership from state-plus-residual convergence, but
  `HasCanonicalEulerCompletedApproximations` is not constructed;
- `NativeProfileFaithfulHatThetaGraphBoundary` proves pure Hat-depth
  refinement leaves the continuous residual constant, so convergence to zero
  is equivalent to the desired graph equation;
- `NativeProfileFaithfulHatThetaCayleyGraphBoundary` proves Cayley admission
  equivalent to graph admission and proves
  `sourceSeparatedGenerator_ne_existingCAPGenerator_at_zero`.

The last theorem is decisive: the finite source-aware generator obeys an
exact source-separated theta equation, but the existing self-adjoint CAP
generator retains a nonzero central source witness. The finite identity
cannot be relabelled as a graph approximation for that operator.

Source-aware scale-memory/system-node modules do construct fixed lossless
unitaries and exact internal seam cancellation. Their endpoint audit leaves
two external collars explicit. Universal endpoint admission is proved
equivalent to the critical-line law, not derived.

## 13. Prime-log and fixed-source Weyl construction

`NativeEulerAPInfinitePrimeLogOperator` defines an unbounded diagonal
operator with eigenvalues \(\log p\) on its natural weighted
\(\ell^2\)-domain. The domain is dense; the operator is symmetric and
closable; imaginary shifts have explicit inverses/dense ranges; and its
closure is self-adjoint. This is an independent parameter-free operator,
whose diagonal spectrum is log-prime arithmetic rather than Xi zeros.

`NativeEulerAPFixedSourceSelfAdjointColligation` adds a real scalar anchor
and fixed \(\ell^2\) source through bounded rank-one off-diagonal maps. It
computes the direct-sum adjoint domain and uses bounded self-adjoint
perturbation to prove the full colligation self-adjoint.

`NativeEulerAPFixedSourceWeylResponse` computes finite Schur elimination.
The denominator is

\[
 a-z-\sum_p\frac{|g_p|^2}{\log p-z}.
\]

`NativeEulerAPInfiniteFixedSourceWeylResponse` proves absolute convergence
for \(\Im z\ne0\), the Herglotz imaginary identity, nonvanishing off the real
axis, and convergence of arbitrary finite prime packets to the infinite
scalar response.

`FixedSourceThetaCountertermRealization` requires one fixed source and
anchor whose response equals the theta counterterm for every parameter on
\(\Re s>1/2\). No inhabitant is constructed.
`riemannHypothesis_of_fixedSourceThetaCountertermRealization` is a valid
conditional theorem: Herglotz nonvanishing would exclude strict-right Xi
zeros, and reflection would finish the reduction. The realization equality
is the missing arithmetic theorem.

## 14. Determinants and finite-to-infinite limits

`NativeFredholmDeterminantBridge` defines exact finite block matrices,
proves their determinants equal local products, and proves the associated
finite-rank operators converge in operator norm to a compact transfer.
Finite determinants converge to the product. The development does not call
that product a Mathlib Fredholm determinant of the limiting operator because
the required trace-class determinant API is absent.

`NativeParameterizedDeterminantFamily` and
`NativeParameterizedScaleOperator` give local-uniform product convergence,
positivity, compact operators, exact inverses, and finite-block determinant
matches. `NativeEulerDeterminantProfile` inserts Euler amplitudes into
positive local factors and obtains a strictly positive locally uniform
product on compact subsets of \(\Re s>1\).
`NativeEulerDeterminantXiBoundary` formally separates it from the centered
Xi normalization.

`NativeEulerAPRelativeDeterminantSourceBlock` proves exact finite Schur and
determinant identities, summability and nonvanishing of regularized local
factors, existence/nonvanishing of `nativePrimeDet₂` on \(\Re s>1/2\), and
finite natural/prime cutoff convergence. It retains the raw linear-trace
summability boundary and proves normalization obstructions to raw finite
responses converging to centered Xi.

`NativeFoldCAPHermitianFredholmRealization` has an unconditional inhabitant
packaging finite Hermitian log-prime generators, an inverse dynamical
determinant equal to Fold, heat trace equal to zeta, and completed response
equal to Xi on the Euler half-plane. This is a valid Euler/dynamical
realization, not a centered self-adjoint spectral determinant whose zeros are
eigenvalues.

`NativeFoldCAPCenteredDeterminantBoundary` proves multiplicatively
normalized raw finite Fold responses vanish at \(s=0\), while
\(\operatorname{eepXi}(0)=1/2\). Therefore they cannot converge pointwise
there or locally uniformly to global Xi.

`ChiralHatXiSelfAdjointCompletion` specifies zero-free entire normalizers
and locally uniform convergence to Xi. No inhabitant is constructed.
Conditional theorems show it would imply RH, and persistent wrong finite
zeros or a failure of RH would rule it out; these are not a construction.
`NativeSpectralDeterminantBoundary` separately proves the natural constant
two-channel residual noncompact on the infinite carrier.

`NativeXiHatOperator` is scalar multiplication by `nativeXiEEP`. Its
kernel/noninvertibility equivalence is correct, but the operator depends
directly on Xi and is constant across scale. It restates the zero set rather
than realizing it independently.

## 15. Direct answer: are any determinant/Weyl functions independent of Xi?

**Yes: several determinant and Weyl functions are defined independently of
Xi. No such independent function is proved equal to Xi or proved to have
Xi's nontrivial zeros.**

| object | independent of Xi? | proved relation to Xi | classification |
|---|---|---|---|
| generic finite block determinant products | yes | none; positive/nonzero | independent diagnostic |
| Euler determinant profile | yes | formally separated from centered Xi | independent obstruction |
| `nativePrimeDet₂` | yes | nonzero factor multiplying theta/Xi | independent regularizer; cannot encode zeros |
| finite/infinite fixed-source Weyl denominator | yes | theta-counterterm equality is uninhabited | genuine independent Weyl candidate |
| finite Hermitian Fold dynamical determinant | yes | Fold/zeta on Euler half-plane | not a centered spectral determinant |
| `nativeThetaCAPRelativeResponse` | **no, not in the required sense** | equals Xi on \(\Re s>1/2\) | numerator uses theta readout already proved equal to Xi |
| `nativeXiHatOperator` | no | tautological Xi kernel | direct Xi encoding |
| `ChiralHatXiSelfAdjointCompletion` | intended to be independent | Xi convergence is a structure field | uninhabited specification |

There is therefore no independent determinant/Weyl proof of Xi zero
location in the audited tree.

## 16. Cumulative cross-run composition audit

The repository was audited cumulatively, not as a set of isolated historical
routes. For each earlier missing gate, all later references and possible
constructors were searched across `EEPRH/AnalyticEEP` and the assigned
tests. The question was whether later modules actually produce the old
premise from weaker facts.

| earlier missing gate | later modules searched/tested | strongest later result found | cumulative outcome |
|---|---|---|---|
| `CanonicalClosedThetaGraphAdmission` | Xi-zero L2/canonical/source carriers; positive lift; completed graph limit; core graph approximation; graph boundary; Cayley boundary; source-aware system node/endpoint modules | L2 state and nonzero are constructed; completed approximation implies admission; core graph approximation is equivalent to admission; Cayley admission is equivalent to admission | **no constructor** of graph admission |
| residual convergence for the canonical state | cutoff completion; core norm approximation; completed graph limit; profile-faithful graph boundary | norm/generator cutoff limits exist, but pure Hat-depth residual is constant; the required residual field remains a premise | **not discharged** |
| equality of source-separated and existing CAP generator | finite intertwining; cutoff completion; Cayley graph boundary | `sourceSeparatedGenerator_ne_existingCAPGenerator_at_zero` proves inequality | **formally refuted for the existing operator** |
| a new fixed source-aware self-adjoint generator realizing the finite equation | source-memory Hilbert, source system node, marked Cayley packets, endpoint energy/admission | fixed unitary routing and finite source equations exist; `SOURCE_AWARE_SELF_ADJOINT_OPERATOR_PLAN.md` still proposes the new differential operator | **not constructed** |
| `FixedSourceThetaCountertermRealization` | infinite prime-log operator, fixed-source colligation, finite/infinite Weyl response, theta counterterm, realization boundary | operator and Herglotz response exist; only implications from the realization predicate are proved | **no fixed source/anchor found** |
| independent determinant/Xi agreement | Fredholm bridge; parameterized determinant; Euler determinant; relative det2; Fold Hermitian/dynamical realization; centered boundary; Hat Xi completion | independent products converge but are nonzero/normalization-incompatible; Xi-equal relative response inserts theta/Xi; chiral completion remains a specification | **no independent centered determinant agreement** |
| `NativeXiZeroModePassivity` / `NativeXiMellinModeSelection` | selection/reservoir/collar/scattering/positive-factorization/same-current Green modules | later propositions are proved equivalent to critical-line selection or imply it; reverse constructions sometimes use a manufactured square root of the desired defect | **no independent passivity proof** |
| completed same-current positive Green identity | authenticated router, theta tails, intrinsic outer boundary, same-current Green module | finite ledger and scalar boundary are proved; universal completed identity is equivalent to Mellin selection | **not discharged** |
| endpoint disappearance in source-aware marked Cayley packets | source-aware scale unitary, marked synthesis, canonical transfer, endpoint energy/admission | internal collars cancel exactly; two external collars remain; universal admission is equivalent to the critical-line law | **not discharged** |
| positive cross-role/common Krein closure | arithmetic-scale incidence, positive tensor, oriented degree pair, common-colligation execution | signed Krein flux is realized, but existing common closure either fails or is equivalent to centeredness | **not discharged** |
| independent locally-uniform Hermitian determinant convergence/Hurwitz plan from the 2026-07-29 infrastructure audit | all determinant families, centered boundary, Hat self-adjoint completion | local-uniform generic products exist; raw centered family has a proved normalization obstruction; no independent Xi convergence inhabitant | **not completed** |

The global reference search found no theorem with an unconditional conclusion
of `CanonicalClosedThetaGraphAdmission`,
`HasCanonicalPositiveAdmissionsForAllNativeXiZeros`,
`FixedSourceThetaCountertermRealization`,
`HasCanonicalEulerCompletedApproximations`,
`HasCanonicalThetaCoreGraphApproximations`, universal same-current Green
admission, or `NativeXiMellinModeSelection`. Every occurrence is a
definition, a theorem taking the proposition as an argument, a conversion
from another equally uninhabited premise, an equivalence, or a diagnostic
negative result.

This cumulative check also records genuine later progress rather than
freezing the status at an early plan: global theta-Xi agreement and
continuous CAP self-adjointness **were** eventually constructed and are
classified as unconditional. The unresolved gates above survive after that
later progress.

## 17. Positive Hilbert, Krein, Green, and boundary constructions

`NativeCenteredThetaCAPMetricBoundary` proves the authenticated CAP form
with matrix
\(\begin{pmatrix}2&3\\3&2\end{pmatrix}\) is indefinite by exhibiting both
signs. It cannot be a Hilbert norm.

`NativeChiralCAPPositiveMetric` introduces the chirality fundamental
symmetry and obtains the positive matrix
\(\begin{pmatrix}3&2\\2&3\end{pmatrix}\). The companion is symmetric for
this pairing and the four-channel lift has genuine positive energy.
`NativeChiralCAPFiberHilbertLift` extends it over arbitrary Hilbert
coefficient fibres.

`NativeEulerCAPOrientedDegreePair` constructs an indefinite \(J\)-pairing
whose value is exactly the signed Green flux, including its negative
strict-right sign. This succeeds where a positive square cannot.
`NativeEulerCAPOrientedCommonColligationExecution` then proves that closure
of the currently authenticated common colligation at a nonzero closed state
is equivalent to centeredness. It does not derive closure.

The many Euler-CAP, conditional-Fold, source-addressed, role-labelled, graded,
and profile-faithful modules contain substantial exact finite results:

- boundary and relative Green identities;
- incidence complexes and \(\partial^2=0\);
- Fold tangents and refinement-commuting squares;
- finite telescoping and collar decompositions;
- positive occurrence Hilbert energies;
- signed oriented fluxes;
- source/detail lossless colligations;
- finite Schur complements;
- explicit counterexamples when a proposed port erases a source or hidden
  channel.

Their common remaining analytic boundary is consistent: one must identify
the **same** canonical arithmetic/theta current with both the finite
positive/signed Green ledger and the completed Euler/Xi exterior, or place
its completion in a fixed closed graph. Predicates naming that comparison
are not constructed.

Important exact no-go results include:

- a closed source port does not imply the bare companion-mode equation;
- homogeneous visible transport does not force the source companion;
- the duplicated unit-source state is not closed by the primitive chiral
  swap;
- an oriented source quotient can cancel even at nonreal parameters and is
  not a spectral selector;
- a canonical theta trace fails the proposed cross-role swap domain;
- positive event energy cannot equal a negative strict-right signed flux;
- pure Hat-depth refinement cannot improve the continuous graph residual;
- the source-separated finite generator is not the existing CAP generator.

These are symbolic theorems, not numerical observations.

## 18. Symplectic, finite Weil, Fourier, and metaplectic boundary

`NativeEulerAPCotangentSymplecticLift` constructs the cotangent lift of the
reversible full role-scale transfer and proves preservation of the canonical
alternating form.

`NativeEulerAPFiniteCotangentWeilRealization` constructs a finite
permutation/Koopman wave operator and proves preservation of counting inner
product and energy. `NativeEulerAPFiniteTwistedScaleSuspension` constructs
the finite mapping-torus bijection and unitary action.
`NativeEulerAPInflationHolonomyExecution` computes exact finite AP
holonomy.

These are valid finite symplectic and finite “Weil” constructions. There is
no constructed infinite analytic metaplectic representation, trace-class
metaplectic determinant, or identification of such a determinant with Xi.

`NativeFiniteFourierScaleKernel` proves finite cyclic Fourier/Poisson
identities. `NativeSelfDualThetaKernel` constructs an \(\ell^2\)
marked-orbit self-dual kernel, but the final `NativePoissonBridge` interface
is not inhabited. `NativePoissonThetaBridge` proves an exact obstruction to
identifying finite cyclic wrap with the unquotiented infinite orbit.

## 19. Proved realizations versus uninhabited endpoints

### 19.1 Proved parameter-independent operators

- continuous theta/CAP self-adjoint closure and Cayley unitary;
- infinite diagonal prime-log self-adjoint closure;
- fixed-source prime-log rank-one self-adjoint colligation;
- finite Hermitian log-prime generators and dynamical determinants;
- bounded self-adjoint scale contractions;
- profile-faithful/source-memory unitary Hat transports;
- finite cotangent symplectic and Koopman/Weil operators;
- compact parameterized scale operators and finite-rank limits.

None is proved to have the nontrivial Xi zeros as ordinary eigenvalues.

### 19.2 Proved scalar/state realizations

- global native Xi equals project `eepXi`;
- normalized centered-theta Mellin transform equals centered Xi;
- Xi zeros yield concrete nonzero ordinary \(L^2\) theta states;
- source-retaining representatives close their bilateral seam at Xi zeros;
- prime \(\det_2\), Euler determinant profiles, and fixed-source Weyl
  responses have the stated convergence/nonvanishing properties.

These do not identify a fixed self-adjoint spectrum.

### 19.3 Unconstructed load-bearing endpoints

| endpoint | meaning |
|---|---|
| `NativeXiCriticalLineLaw` | every native Xi zero is centered |
| zero-mode passivity/Mellin-selection/reservoir laws | equivalent or sufficient formulations of critical-line selection |
| `CanonicalClosedThetaGraphAdmission` | concrete zero-state is an edge of the fixed CAP graph |
| universal canonical positive admissions | graph admission for every native Xi zero |
| `PositiveThetaSpectralLift` for every zero | a nonzero positive graph edge |
| `HasCanonicalThetaCoreGraphApproximations` | Schwartz residuals tend to zero |
| `HasCanonicalEulerCompletedApproximations` | completed state/residual convergence |
| faithful Hat canonical Euler graph admission | coherent finite current reaches fixed graph |
| universal source-aware marked endpoint admission | external collars satisfy endpoint law |
| `FixedSourceThetaCountertermRealization` | one fixed Weyl response equals theta counterterm |
| `ChiralHatXiSelfAdjointCompletion` | centered self-adjoint determinant completion converges to Xi |
| completed same-current positive Green identity | one current realizes positive and Xi boundary readouts |
| finite conditional-Green/Euler–Mellin identification | common-source residual identifies the two carriers |

`Classical.choice` appears downstream only after a `Nonempty` premise is
provided. It does not establish any missing nonemptiness.

## 20. Shortest verified RH paths

### 20.1 Abstract analytic reduction

\[
\text{`NativeXiCriticalLineLaw`}
\Longrightarrow
\text{all project `eepXi` zeros centered}
\Longrightarrow
\text{all Mathlib nontrivial zeta zeros centered}
\Longrightarrow
\text{`RiemannHypothesis`}.
\]

This is formally valid; its first proposition is unproved.

### 20.2 Concrete continuous-operator route

\[
\begin{aligned}
&\operatorname{nativeXiEEP}(\sigma,\tau)=0\\
&\Longrightarrow \text{nonzero canonical \(L^2\) theta/CAP state}\\
&\xRightarrow{\ \textbf{missing graph admission}\ }
  (\Psi,-\alpha\Psi)\in\operatorname{graph}(G_{\mathrm{CAP}})\\
&\Longrightarrow \operatorname{Im}\alpha=0
\Longrightarrow \sigma=1/2
\Longrightarrow \text{`RiemannHypothesis`}.
\end{aligned}
\]

The operator, domain, closure, self-adjointness, \(L^2\) membership, and
nonvanishing are proved. The bold arrow is not.

### 20.3 Fixed-source Weyl route

\[
\textbf{fixed-source theta realization}
\Longrightarrow
\text{Herglotz strict-right zero-freeness}
\Longrightarrow
\text{reflection/critical line}
\Longrightarrow
\text{`RiemannHypothesis`}.
\]

The fixed self-adjoint colligation and Herglotz theorem are proved. The bold
realization equality is not.

## 21. Trust and verification notes

- No syntactic project-local `axiom`, `opaque`, `sorry`, or `admit`
  declaration was found in the assigned analytic production/test sources.
  The two raw search hits were prose comments using the word “axiom”.
- Audit test files are regression/dependency surfaces. A compiling
  `#print axioms` wrapper does not add a theorem or inhabit an existential
  endpoint; the file ledger marks them accordingly.
- A focused compile of
  `NativeContinuousThetaCAPEssentialSelfAdjoint.lean` passed in this phase.
- A focused compile of
  `NativeClassicalXiGlobalAgreement.lean` passed in this phase.
- The environment warned that the checked-out Mathlib package has local
  changes. This phase did not modify or audit that external dependency diff;
  the formal-dependency phase should retain this repository-state caveat.
- No million-state or other numerical frontier run was invoked.

## 22. Final phase-5 conclusion

The strongest unconditional analytic result is the global identity between
the entire native Xi and the project's classical entire `eepXi`, together
with the global normalized centered-theta Mellin representation.

The strongest unconditional operator result is self-adjointness and maximal
domain identification of the closed continuous theta/CAP operator. The
infinite prime-log/fixed-source branch is a second genuine self-adjoint
construction with a valid Weyl/Herglotz calculus.

The strongest conditional results reduce critical-line, graph-admission,
completed-Green, endpoint-admission, or fixed-source-realization premises to
Mathlib's `RiemannHypothesis`.

No later audited module cumulatively constructs the decisive premise. In
particular:

- the canonical Xi-zero theta state is not proved an eigenedge of the
  existing self-adjoint CAP operator;
- the finite source-separated generator is proved not to be that operator;
- no new source-aware self-adjoint operator realizing that generator has
  been completed;
- no fixed-source Weyl function is proved equal to the theta/Xi response;
- no Xi-independent centered self-adjoint determinant is constructed;
- later Green/passivity/endpoint propositions remain equivalent to or
  conditional on the native critical-line law.

Phase 5 therefore supports the repository-wide classification
**conditional reduction**, while validating the native analytic continuation
and the principal self-adjoint operator constructions as genuine
unconditional mathematics.
