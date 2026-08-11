# Uniform Full-Vector Hat/CAP Defect Decay

## What is already proved, and what is not

The remaining statement is not the scalar outer-tail estimate by itself.  The
already-defined compatibility defect is

\[
E_{J,L}(z)
=
\Phi_-^{(J,L)}(z)
-Q_{J,L}^{\mathrm{cand}}\Phi_+^{(J,L)}(z),
\]

where \(Q_{J,L}^{\mathrm{cand}}\) is a compression of an independently
constructed unitary Hat/CAP route and hence is contractive.  The defect lives
in the complete negative feature space, not in one scalar output coordinate.

The present development already contains:

| Component | Status |
|---|---|
| Exact finite parent/shell Pick-numerator identity | proved |
| Complete candidate Hat/CAP routing and contractivity | constructed/proved |
| Exact compatibility-defect definition | constructed |
| Finite lower bound in terms of the defect norm | proved in Lean |
| Vanishing-defect promotion to nonnegative limiting energy | proved in Lean |
| Exact scalar compensated Chebyshev-tail identity | proved in the convergent half-plane |
| Internal finite seam cancellation/telescoping | proved for the constructed routes |
| Uniform decay of the complete vector defect on compact disk sets as \(\varepsilon_L\downarrow0\) | **not proved** |

Thus the familiar statements establish the machinery on both sides of the
last arrow:

\[
\text{finite lossless routing}
\;\longrightarrow\;
\boxed{\text{full vector defect tends to zero}}
\;\longrightarrow\;
\text{positive limiting Pick kernel}.
\]

They do not yet establish the boxed middle statement.

## Why scalar decay is insufficient

Let the complete feature target be organized as an orthogonal port sum

\[
\mathcal F_-
=
\mathcal F_{\mathrm{parent}}
\oplus\mathcal F_{\Gamma}
\oplus\mathcal F_{\mathrm{coarse}}
\oplus\mathcal F_{\mathrm{detail}}
\oplus\mathcal F_{\mathrm{order}}
\oplus\mathcal F_{\mathrm{boundary}}.
\]

Writing \(\pi_\rho\) for the corresponding port projections gives

\[
\|E_{J,L}(z)\|^2
=
\sum_\rho\|\pi_\rho E_{J,L}(z)\|^2.
\]

The scalar Chebyshev tail controls one boundary/coarse readout.  It does not,
by itself, control orthogonal parent, gamma, detail, port-ordering, or hidden
boundary-memory components.  A scalar gauge can settle while a circulation or
eddy remains in an orthogonal channel.

## Exact theorem to prove

The useful two-parameter statement is a diagonal, locally uniform limit.  For
every compact \(K\Subset\mathbb D\), construct a cofinal cutoff schedule
\(J_K(L)\to\infty\) such that

\[
\boxed{
\sup_{z\in K}
\|E_{J_K(L),L}(z)\|
\longrightarrow0
\qquad(L\to\infty),
}
\]

while

\[
\sup_L\sup_{z\in K}
\|\Phi_+^{(J_K(L),L)}(z)\|<\infty.
\]

Equivalently, the limit can be phrased as a two-parameter net subject to

\[
(\varepsilon_L+\delta_K)R_{J}
-2\log(1+R_J)\longrightarrow+\infty,
\qquad
\delta_K:=\inf_{z\in K}\operatorname{Re}\chi(z)>0.
\]

This formulation keeps the cutoff growth and regulator removal synchronized.

## Intended non-circular proof

### Lemma 1 — Authenticate the full port decomposition

Define the positive and negative feature rows directly as sums of the already
constructed primitive channels:

- Hat parent and recovered complement;
- prime-power delay rows;
- Archimedean/gamma bank;
- compensated pole row;
- coarse/detail occurrence rows;
- chiral and port-ordering rows; and
- the exposed outer-boundary collar.

Prove that the feature norm is the positive direct-sum norm of these ports.
No scalar quotient is taken here.

### Lemma 2 — Prove one finite defect-localization identity

Derive, component by component from the primitive incidence and routing laws,

\[
\boxed{
E_{J,L}(z)
=
\mathcal S_{J,L}(z)
\bigl(\tau_{R_J}\Delta_{\mathrm{raw}}\bigr)
+B_{J,L}(z).
}
\]

Here:

- \(\Delta_{\mathrm{raw}}=d\psi(e^t)-e^t\,dt\) is the compensated arithmetic
  source;
- \(\tau_{R_J}\) retains only source mass beyond the outer collar;
- \(\mathcal S_{J,L}\) is the complete multichannel Hat/CAP synthesis; and
- \(B_{J,L}\) is the explicit exposed collar term.

The proof must show that every internal Hat seam cancels and that no unmatched
term is hidden in a scalar readout.  This is the vector strengthening of the
existing scalar Chebyshev-tail formula.

### Lemma 3 — Establish a uniform multichannel synthesis bound

For each compact \(K\Subset\mathbb D\), prove

\[
\sup_{L,J}\sup_{z\in K}
\|\mathcal S_{J,L}(z)\mu\|
\le C_K\|\mu\|_{\mathcal X_K}.
\]

The constant must be independent of the cutoff and of
\(\varepsilon_L\downarrow0\).  The proof uses only:

- unitary/coisometric bounds of the primitive Hat/CAP blocks;
- the positive chiral metric already constructed;
- uniform Hardy-delay estimates on \(K\);
- exponential decay of the gamma features; and
- division-free projective identities, avoiding possible Cayley denominators.

This lemma proves that routing cannot amplify a genuinely small outer tail.

### Lemma 4 — Separate the unconditional tails from the RH-strength tail

Prove directly that the following pieces vanish uniformly on \(K\):

\[
E^{\Gamma}_{J,L},\quad
E^{\mathrm{pole}}_{J,L},\quad
E^{\mathrm{order}}_{J,L},\quad
B_{J,L}.
\]

Their decay follows from the explicit gamma/pole kernels, finite port
permutations, and collar telescoping.  This removes them from the
load-bearing arithmetic question.

### Lemma 5 — Prove the Hat cancellation theorem for the prime remainder

The remaining term is the routed prime-error source.  The required new
geometry-specific theorem is not a generic contraction statement.  It must
prove, from the authenticated arithmetic/CAP source relation, that the source
has no persistent component in an expanding hierarchy channel.

One exact form is a stable/neutral decomposition

\[
\mathcal F_-
=\mathcal F_{\mathrm{neutral}}
\oplus\mathcal F_{\mathrm{stable}}
\oplus\mathcal F_{\mathrm{bad}},
\]

with

\[
\Pi_{\mathrm{bad}}\mathcal S_{J,L}
\bigl(\tau_{R_J}\Delta_{\mathrm{raw}}\bigr)=0,
\]

\[
\|A_{L}|_{\mathcal F_{\mathrm{stable}}}\|\le q_K<1,
\]

and the neutral component equal to the completed Euler boundary already
removed by compensation.  The first identity must be obtained from the exact
prime/gamma/pole/collar incidence coefficients and chirality, not from a zero
location or a desired positivity statement.

Equivalently, one may prove the direct square-summable estimate

\[
\sum_{j\ge J}
\|\mathcal D_{j,L}\Delta_{\mathrm{raw}}\|^2
\longrightarrow0
\]

for the authenticated Hat detail operators \(\mathcal D_{j,L}\).  Either
version supplies the same missing cancellation.

This is the decisive gate.  If it cannot be derived, an explicit nonzero
projection onto \(\mathcal F_{\mathrm{bad}}\) is the corresponding obstruction.

### Lemma 6 — Combine the estimates and choose the diagonal cutoff

After Lemmas 2–5, obtain a bound of the form

\[
\sup_{z\in K}\|E_{J,L}(z)\|
\le
C_K\Bigl(
q_K^J
+(1+R_J)^d e^{-(\varepsilon_L+\delta_K)R_J}
+\operatorname{Tail}^{\Gamma}_{J,L}
\Bigr).
\]

Choose \(J=J_K(L)\) so all three terms tend to zero.  This gives the boxed
uniform full-vector limit and the required uniform bound on the positive
feature state.

### Lemma 7 — Promote the limit and finish the conditional analytic chain

Apply the already formalized vanishing-defect estimate

\[
\|x\|^2-\|Qx+e\|^2
\ge-2\|x\|\|e\|-\|e\|^2
\]

to finite linear combinations of disk points.  The limiting Pick kernel is
then nonnegative.  The previously established Schur/zero-exclusion and
reflection implications supply the critical-line conclusion.

## Acceptance tests

The proof is acceptable only if:

1. the feature space retains every arithmetic role, Hat occurrence, hierarchy
   detail, and chirality channel;
2. no scalar readout is substituted for the full vector norm;
3. no positivity, zero location, RH statement, or vanishing defect is placed
   in a definition;
4. the source-to-channel cancellation in Lemma 5 is derived from authenticated
   incidence coefficients;
5. all constants are uniform on compact disk sets and remain controlled as
   \(\varepsilon_L\downarrow0\); and
6. failure produces an explicit persistent defect channel rather than another
   renamed assumption.

## Physical interpretation

The finite Hat/CAP construction is a lossless multichannel plumbing network.
Prior work proves that all internal joints fit and that one downstream gauge
settles in the classically convergent region.  The remaining theorem says that,
as the network is enlarged and the regulator is removed, **every** colored
current—main flow, gamma reservoir, collar memory, hierarchy eddies, and
port-ordering channel—matches at the exposed collar.  A settled gauge does not
exclude a hidden circulation.  Lemma 5 is the claim that the primitive
arithmetic/tiling junction has no channel in which such a circulation can
persist or amplify.

That is why the theorem is both geometrically natural and RH-strength.

## Execution result

The plan has now been carried through to its decisive geometry-specific gate.
The result is a formal obstruction to the proposed automatic cancellation,
not the claimed full-vector decay theorem.

| Intended component | Executed result |
|---|---|
| Complete port separation | Formalized as a six-port positive `PiLp` carrier |
| Scalar versus vector audit | A unit detail state has zero scalar boundary readout but nonzero full norm |
| Authenticated chiral occurrence test | The arithmetic router is exactly occurrence-independent, so its two-sheet lift is chiral-even |
| Odd-channel cancellation | The antisymmetric occurrence component is identically zero; it cancels the source rather than a selective bad remainder |
| Stable-channel contraction | The complete source-aware hierarchy transport is unitary and cannot strictly contract any nonzero state |
| Diagonal completion | Proved for cutoff-dependent contractive routings, conditional only on full-vector defect convergence |
| Full-vector defect convergence | Not derived |

The two relevant exact formulas are

\[
R_{J,L,\rho,o_1}(z)=R_{J,L,\rho,o_2}(z),
\]

for every authenticated occurrence pair of a fixed arithmetic role, and

\[
\|U_{\mathrm{CAP}}x\|=\|x\|.
\]

Consequently, the proposed proof of Lemma 5 cannot come from occurrence
antisymmetry plus lossless scale transport alone.  Occurrence antisymmetry
has no arithmetic source component to act on, while the remaining even
component is preserved by the unitary hierarchy transport.  This agrees with
the earlier Dirichlet-coefficient audit: introducing a nontrivial sign on
prime powers would alter the Euler source rather than reveal a hidden parity
already present in it.

This result does **not** rule out every possible arithmetic Hat/CAP
connection.  It rules out the specific shortcut tested here.  A surviving
proof must construct an additional arithmetic-dependent positive connection
whose action is neither the scalar boundary quotient, the occurrence swap,
nor the existing lossless hierarchy unitary, and must prove that its complete
compatibility defect decays.  That is still the RH-strength statement.

Formal source and audit:

- `EEPRH/AnalyticEEP/NativeHatCAPFullVectorDefectDecayBoundary.lean`
- `EEPRH/Tests/NativeHatCAPFullVectorDefectDecayBoundaryAudit.lean`
