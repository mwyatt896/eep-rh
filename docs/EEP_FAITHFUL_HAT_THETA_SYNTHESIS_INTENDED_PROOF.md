# The faithful Hat-to-theta synthesis

## Exact proof plan and present verification boundary

![The faithful Hat-to-theta synthesis](assets/eep-faithful-hat-theta-synthesis-proof-plan-v1.png)

![Physical intuition: preserve the whole flow](assets/eep-faithful-hat-theta-synthesis-physical-intuition-v1.png)

## 1. Why this sounded as if it had already been proved

Three related maps already exist, but they do different jobs:

1. `mellinCAPJ` and `mellinCAPPureRefineIsometry` embed a Hat mode
   isometrically into every finite legal occurrence tower.
2. `continuousThetaCAPPositiveEmbedding` embeds two continuous CAP channels
   faithfully into the four-channel positive chiral carrier.
3. `weightedMellinHatSynthesis` reads one Euclidean-phase coefficient from a
   weighted Mellin current and lets that coefficient act on one fixed Hat
   test state.

The first two maps are faithful on their own domains.  The third is not.  It
factors through the two-real-coordinate readout

\[
L^2(\text{scale};\mathbb R^2)
  \longrightarrow \mathbb R^2
  \longrightarrow \mathcal H_{\rm Hat}.
\]

The proved mean-residual identity is

\[
\mathsf{weightedMellinHatSynthesis}
\bigl(\psi-\operatorname{const}(\operatorname{read}\psi)\bigr)=0.
\]

Thus it remembers the visible Mellin average but discards the orthogonal
scale-detail current.  The desired theorem must preserve both.

There is a second, subtler distinction.  The existing Hat direct limit
identifies a finite state with every PF refinement.  Consequently the
refinement operator becomes the identity on that limit.  This is correct for
a space of scale-independent equivalence classes, but it cannot by itself
intertwine a nontrivial continuous logarithmic-scale generator.  The scale
coordinate must be retained by a suspension or mapping telescope.

## 2. The exact carrier to construct

Let \(X_{\rm Hat}\) be the inverse-limit space of legal rooted Hat hierarchy
addresses and let \(\mu_{\rm PF}\) be its cylinder measure induced by the
already authenticated slot probabilities.  Put

\[
\ell=\log \eta,
\]

where \(\eta\) is the legal Hat inflation factor.  The scale-retaining Hat
suspension is

\[
Y_{\rm Hat}
=
\bigl(X_{\rm Hat}\times[0,\ell]\bigr)
\big/
\bigl((x,\ell)\sim(\sigma x,0)\bigr),
\]

with \(\sigma\) the hierarchy shift.  The faithful positive carrier is

\[
\mathcal H_{\rm faithful}
=
L^2\!\left(
Y_{\rm Hat};
\mathcal F_{\rm role}\oplus\mathcal F_{\rm memory}
\right),
\]

followed pointwise by the already proved positive chiral CAP embedding.  The
present continuous theta carrier appears as the constant-hull sector.  The
orthogonal hull sectors retain the local occurrence information that the
old scalar readout erased.

The suspension is essential: the inverse limit remembers *where* a current
sits in the Hat hierarchy, while the suspension remembers *motion through*
successive inflation scales.

## 3. Finite cylinder synthesis

For a legal depth-\(n\) patch \(p\), let \([p]\subset X_{\rm Hat}\) be its
cylinder and let \(\mu_p=\mu_{\rm PF}([p])\).  Define

\[
(\mathcal C_n x)(\xi)
=
\frac{x_p}{\sqrt{\mu_p}}
\qquad(\xi\in[p]).
\]

Because the cylinders partition the hull,

\[
\|\mathcal C_nx\|^2
=
\sum_p
\int_{[p]}
\frac{\|x_p\|^2}{\mu_p}\,d\mu_{\rm PF}
=
\sum_p\|x_p\|^2
=
\|x\|^2.
\tag{3.1}
\]

Hence \(\mathcal C_n\) is an isometry.  If a child slot has conditional
probability \(q_{p,j}\), then the already defined PF refinement has

\[
(W_nx)_{p,j}=\sqrt{q_{p,j}}\,x_p,
\qquad
\mu_{p,j}=q_{p,j}\mu_p.
\]

Therefore

\[
\frac{(W_nx)_{p,j}}{\sqrt{\mu_{p,j}}}
=
\frac{x_p}{\sqrt{\mu_p}},
\]

and consequently

\[
\boxed{\mathcal C_{n+1}W_n=\mathcal C_n.}
\tag{3.2}
\]

This is the first finite identity to formalize.  It is a direct expansion of
the authenticated slot probabilities and contains no spectral parameter,
Xi value, zero predicate or desired norm defect.

## 4. Why the detail is now retained

Let

\[
Q_n=W_nW_n^*,
\qquad
D_n=I-Q_n.
\]

Under \(\mathcal C_{n+1}\), \(Q_n\) becomes conditional expectation onto
depth-\(n\) cylinders and \(D_n\) becomes the orthogonal, mean-zero
martingale-detail channel:

\[
\mathcal C_{n+1}Q_n
=E_n\mathcal C_{n+1},
\qquad
\mathcal C_{n+1}D_n
=(I-E_n)\mathcal C_{n+1}.
\tag{4.1}
\]

Unlike the old scalar synthesis, \(I-E_n\) is not sent to zero.  Its energy
is retained as a genuine orthogonal Hat wavelet channel.  Equation (4.1) is
the exact theorem that repairs the formally proved mean-residual collapse.

For the already constructed colligation

\[
U_n(x,y)
=
(Q_nx+D_ny,\;D_nx-Q_ny),
\]

define the pointwise suspension colligation \(\widehat U\) by replacing
\(Q_n,D_n\) with \(E_n,I-E_n\).  Then (4.1) gives

\[
(\mathcal C_{n+1}\oplus\mathcal C_{n+1})U_n
=
\widehat U
(\mathcal C_{n+1}\oplus\mathcal C_{n+1}).
\tag{4.2}
\]

The positive energy identity for \(\widehat U\) is inherited from the
already proved finite identity, first on cylinder functions and then by
density on the completed carrier.

## 5. Retaining logarithmic scale

Let \(V_a\) be translation by \(a\) along the suspension coordinate.  The
PF cylinder identity describes a change of finite representation; the
suspension identity describes actual scale motion:

\[
\boxed{
V_\ell\,\mathcal S_n
=
\mathcal S_{n+1}W_n.
}
\tag{5.1}
\]

Here \(\mathcal S_n\) is \(\mathcal C_n\) placed in the corresponding
fundamental scale collar.  Because the suspension measure is invariant,
\(V_a\) is a strongly continuous unitary group.  Its Stone generator is the
closed logarithmic-scale momentum.  Adding the already authenticated
bounded CAP companion connection gives the parameter-independent operator

\[
G_+
=
-i\frac{d}{dt}+S_{\rm CAP}
\]

on the positive chiral carrier.  The previously proved integration-by-parts
and CAP symmetry theorems supply symmetry; the suspension boundary law
supplies the correct closed domain.

This is not the old PF direct-limit operator.  The latter is correctly the
identity because it forgets scale time.  The suspension generator is
nontrivial because it retains scale time.

## 6. The generator intertwining theorem

Define a finite-core CAP generator \(A_{\rm CAP}\) from the same local
incidence and collar transport used to construct \(U_n\).  The required
finite statement is

\[
\boxed{
G_+\mathcal S_n\phi
=
\mathcal S_nA_{{\rm CAP},n}\phi
+B_n\phi,
}
\tag{6.1}
\]

where \(B_n\phi\) is the explicit exterior collar trace.  Every interior
edge occurs twice with opposite orientation, so the proof of (6.1) is a
finite Green summation over authenticated CAP incidences.  It must be proved
for an arbitrary finite current \(\phi\), before specializing to an Euler
current.

Refinement compatibility and finite telescoping then give a densely defined
map \(\mathcal S_\infty\) satisfying

\[
G_+\mathcal S_\infty
=
\mathcal S_\infty A_{\rm CAP}
\tag{6.2}
\]

whenever the completed exterior trace vanishes.  Isometry makes
\(\mathcal S_\infty\) injective and preserves nonzero states.

## 7. Specialization to the Euler--theta current

Apply (6.1) to the already constructed finite canonical Euler occurrence
current \(c_{s,n}\).  The target identity is

\[
(G_++\alpha(s))\mathcal S_n c_{s,n}
=
\mathcal B_n(s),
\tag{7.1}
\]

with

\[
\mathcal B_n(s)
=
\operatorname{Embed}
\bigl(
\Xi_{{\rm visible},n}(s)
+\Xi_{{\rm boundary},n}(s)
\bigr)
+\mathcal T_n(s).
\tag{7.2}
\]

The finite Xi factorization already proves that the scalar in parentheses is
exactly \(\Xi_{\rm EEP}(s)\); analytic completion already proves
\(\mathcal T_n(s)\to0\).  Thus, if \(\Xi_{\rm EEP}(s)=0\),

\[
\mathcal B_n(s)\longrightarrow0.
\]

The isometric cylinder synthesis and existing theta estimates make
\(\mathcal S_nc_{s,n}\) converge to a nonzero state \(\Psi_s\).  Closedness
of \(G_+\) then gives

\[
\Psi_s\in\operatorname{Dom}(G_+),
\qquad
G_+\Psi_s=-\alpha(s)\Psi_s.
\tag{7.3}
\]

Equation (7.3) is exactly the currently unproved canonical graph-admission
statement.  Once derived, self-adjointness gives \(\alpha(s)\in\mathbb R\),
which is the centered critical-line conclusion.  The already formalized
reflection and classical-identification layer then yields RH.

## 8. Lean construction order

The implementation should proceed in this order:

1. `NativeHatCylinderMeasure.lean`
   - cylinder measures from authenticated PF slot probabilities;
   - parent/child measure identity.
2. `NativeHatOccurrenceCylinderSynthesis.lean`
   - \(\mathcal C_n\), its isometry, (3.2), and (4.1).
3. `NativeHatScaleSuspension.lean`
   - mapping telescope, invariant measure, unitary scale translations.
4. `NativeFaithfulContinuousThetaCAPCarrier.lean`
   - occurrence/memory-valued positive chiral completion;
   - old continuous theta carrier as the constant-hull sector.
5. `NativeFaithfulScaleMemoryIntertwiner.lean`
   - (4.2), (5.1), density and completed isometry.
6. `NativeFaithfulCAPGeneratorIntertwining.lean`
   - finite Green identity (6.1), telescoping, closed extension (6.2).
7. `NativeFaithfulEulerThetaAdmission.lean`
   - equations (7.1)--(7.3) for the canonical current.
8. `NativeFaithfulEulerThetaAdmissionAudit.lean`
   - axiom audit and a nonreal control demonstrating that an arbitrary
     generalized mode is not admitted.

## 9. Non-circular acceptance conditions

The result counts as the missing proof only if:

1. the cylinder synthesis and suspension are defined before any spectral
   parameter or Xi zero;
2. all finite occurrence detail survives the synthesis;
3. (6.1) is proved for arbitrary finite source data from primitive incidence;
4. the Euler/Xi zero is used only to close the already computed exterior
   trace;
5. nonzeroness follows from isometry, not from an admission premise;
6. the completed graph edge follows from closedness of the independently
   constructed generator;
7. no hypothesis equivalent to `CanonicalClosedThetaGraphAdmission`,
   universal weighted completion, critical-line selection or RH appears in
   the final theorem.

## 10. Execution status (6 August 2026)

The implementation has now completed the finite and coherent Hat-cylinder
portion of the plan:

| Component | Result |
|---|---|
| Authenticated PF cylinder mass | Proved |
| Faithful cylinder analysis/synthesis | Proved bijective and isometric |
| Refinement compatibility | Proved exactly |
| Visible/detail decomposition | Proved; the detail channel is retained |
| Lossless two-port scale memory | Proved involutive and energy preserving |
| Bilateral Hat inflation/deflation in every coefficient | Proved invertible and isometric |
| Positive four-channel chiral CAP lift | Proved faithful and nondegenerate |
| Parameter-independent finite CAP generator | Constructed and proved symmetric |
| Generator/refinement commutation | Proved exactly |
| Coherent completed cylinder tower | Constructed from every finite seed |
| Native quarter-turn spectral reality | Proved for every nonzero admitted mode |
| Canonical finite Euler current in the tower | Constructed and proved coherent |
| Admission propagation through refinement | Proved |
| Canonical Euler graph admission at every Xi zero | **Not derived** |

The implementation therefore repairs the old mean-residual collapse and
proves that finite-scale compatibility is not the blocker.  The exact
remaining theorem is Equation (7.3): the independently constructed canonical
Euler current must be shown to be a nonzero graph edge of the positive
parameter-independent scale generator at every Xi zero.

Lean now names that statement
`EveryNativeXiZeroHasCanonicalEulerFaithfulAdmission` and proves, without
adding it as an axiom, that it implies the native critical-line law and
Mathlib's `RiemannHypothesis`.  It does not construct an inhabitant of that
predicate.  Hence the completed implementation is a faithful carrier and an
exact RH reduction, not an unconditional proof of RH.

The executable result and theorem ledger are recorded in
`EEP_FAITHFUL_HAT_THETA_SYNTHESIS_EXECUTION_REPORT.md`.
