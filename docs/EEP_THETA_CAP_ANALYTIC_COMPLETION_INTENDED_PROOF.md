# From the finite CAP router to analytic completion

## Intended proof, physical picture, and Lean acceptance criteria

> **Superseding completion update.** The analytic task described below has
> now been completed.  The source theta clock, reciprocal symmetry,
> differentiated centered kernel, genuine two-tail convergence, entire
> parameter dependence, exact Gamma normalization, and global analytic
> continuation have been proved in
> `NativeCenteredThetaXiNormalization.lean`.  The downstream CAP seam is
> identified unconditionally with the intrinsic Euler/Xi boundary in
> `NativeEulerCAPAnalyticCompletion.lean`.  The future-tense discussion below
> is retained as the construction history; it is no longer an open-work
> ledger.  The completed proof report is
> `EEP_CENTERED_THETA_XI_IDENTITY_INTENDED_PROOF.md`.

## Execution result (Wave 45)

The unconditional two-chart analytic layer has now been implemented in
`EEPRH/AnalyticEEP/NativeEulerCAPAnalyticCompletion.lean` and checked by
`EEPRH/Tests/NativeEulerCAPAnalyticCompletionAudit.lean`.

Lean now proves:

- the exact Hat log clock
  \(x_n=\log\pi+2n\log\eta\);
- exhaustion of both logarithmic tails;
- equality of the lower and upper finite cell increments;
- faithful transport of both primitives into the native CAP phase carrier;
- vanishing of the lower chart at \(-\infty\) and the upper chart at
  \(+\infty\);
- cut independence of the exterior mismatch;
- equality of that mismatch with the full centered-theta Mellin transform;
- equality of centered classical \(\Xi\) with the independently constructed
  intrinsic CAP outer boundary; and
- unconditional weighted \(L^2\) Hat-collar convergence to native \(\Xi\).

The audit also found that one bridge used by the proposed final comparison
was not already a theorem.  It was a field of the uninstantiated structure
`CenteredThetaGaugeAnalyticLaws`:

\[
\boxed{
\mathsf{centeredThetaMellinTransform}(\alpha)
=\mathsf{centeredXiEEP}(\alpha).}
\]

This is now named `CenteredThetaXiCAPComparison`.  Under that comparison,
Lean proves that the cut-independent analytic mismatch equals the intrinsic
Euler/Xi CAP boundary at every hierarchy level.  Without it, the project has
two independently completed analytic constructions but no theorem that they
are the same construction.  Consequently Sections 3, 6, and 7 below remain
the intended continuation; the tail and completion steps themselves are no
longer open.

The authenticated theta-to-CAP router is now a finite, compiled construction.
At each hierarchy level it supplies:

- three authenticated theta source channels;
- a legal Fold current on all twenty-two CAP occurrences;
- an internal collar trace;
- an explicit exterior Euler seam;
- exact finite collar telescoping; and
- the degree-two and degree-three Green factors.

The remaining theorem is not another finite-incidence problem. It is the
analytic completion theorem connecting the router's levelwise collar current
to the already constructed centered-theta Mellin primitives and connecting
the unmatched global seam to the completed Euler/Xi boundary.

![Analytic completion roadmap](figures/theta_cap_analytic_completion_roadmap.png)

## 1. Where the finite construction ends

Write

\[
x_n=\log\pi+2n\log\eta
\]

for the logarithmic coordinate of hierarchy level \(n\), with the exact
normalization fixed by the existing theta hierarchy clock. Let

\[
r_{s,n}
=\operatorname{collar}\bigl(\partial Q_{s,n}\bigr)
\]

be the proved collar trace of the finite authenticated router.

The present elementary potential is

\[
\Phi^{\mathrm{raw}}_{s,n}=w_s(n)c_s,
\]

and Lean proves

\[
r_{s,n}
=\Phi^{\mathrm{raw}}_{s,n}
-\Phi^{\mathrm{raw}}_{s,n+1}.
\]

This is the correct finite difference, but it is not a bilateral analytic
completion. A pure exponential cannot generally vanish as
\(n\to-\infty\) and \(n\to+\infty\) simultaneously.

The physical meaning is simple. A local pressure difference correctly
describes flow between two adjacent chambers, but extending the same
exponential pressure profile forever in both directions does not produce a
finite closed river. The true global potential must include the
theta/Archimedean decay already present in the arithmetic flow.

## 2. The correct analytic object: two primitive charts

Let

\[
f_s(x)
=\mathsf{centeredThetaMellinIntegrand}(s,x)
\]

be the already constructed centered-theta Mellin density. Define the lower
and upper primitives

\[
L_s(x)=\int_{-\infty}^{x} f_s(y)\,dy,
\qquad
U_s(x)=\int_x^{+\infty} f_s(y)\,dy.
\]

The existing analytic modules already prove

\[
L_s(x)\longrightarrow0
\quad(x\to-\infty),
\qquad
U_s(x)\longrightarrow0
\quad(x\to+\infty).
\]

They also satisfy the same cell-increment identity:

\[
L_s(x_{n+1})-L_s(x_n)
=\int_{x_n}^{x_{n+1}}f_s(y)\,dy,
\]

and

\[
U_s(x_n)-U_s(x_{n+1})
=\int_{x_n}^{x_{n+1}}f_s(y)\,dy.
\]

Thus the correct completed collar is not one globally chosen exponential
chart. It is a compatible lower/upper pair whose overlap mismatch is retained
as an exterior boundary.

## 3. Construct the analytic cell current from primitive data

For every hierarchy cell

\[
I_n=[x_n,x_{n+1}],
\]

define three source coefficients by integrating the primitive arithmetic
channels over that cell:

\[
P_{s,n}=\int_{I_n}f^{\mathrm{prime}}_s,
\qquad
A_{s,n}=\int_{I_n}f^{\mathrm{Arch}}_s,
\qquad
O_{s,n}=\int_{I_n}f^{\mathrm{pole}}_s.
\]

These terms must be the source, Archimedean, and pole components already
present in the intrinsic Euler/theta construction. They may not be defined
from a desired norm deficit.

Poisson reciprocity and the existing gamma/pole decomposition must prove the
cellwise source law

\[
P_{s,n}-A_{s,n}-O_{s,n}
=\int_{I_n}f_s(y)\,dy.
\]

Route these coefficients through the already proved sixty-six authenticated
seams. This gives an analytic finite router

\[
Q^{\mathrm{an}}_{s,n}
=M_{\theta\to\mathrm{CAP}}
  (P_{s,n},-A_{s,n},-O_{s,n}).
\]

The first new finite theorem is

\[
\boxed{
\operatorname{collar}
  \bigl(\partial Q^{\mathrm{an}}_{s,n}\bigr)
=\iota_C\!\left(
  \int_{I_n}f_s(y)\,dy\right).}
\]

This is the exact commuting bridge between the arithmetic integral cell and
the geometric CAP collar cell.

## 4. Prove equality with the two analytic primitives

Embed the analytic primitives into the authenticated collar carrier:

\[
\Phi^-_{s,n}=\iota_C\bigl(L_s(x_n)\bigr),
\qquad
\Phi^+_{s,n}=\iota_C\bigl(U_s(x_n)\bigr).
\]

With the orientations fixed consistently, prove

\[
\boxed{
r^{\mathrm{an}}_{s,n}
=\Phi^-_{s,n+1}-\Phi^-_{s,n}
=\Phi^+_{s,n}-\Phi^+_{s,n+1}.}
\]

This theorem must be obtained by:

1. unfolding the cell integral;
2. applying interval additivity of the centered-theta integral;
3. using the proved source decomposition;
4. applying the authenticated router coefficient theorem; and
5. using injectivity of the collar embedding.

No zero of Xi and no passivity statement occurs in this proof.

## 5. The global mismatch is the exterior Euler/Xi seam

At every cut \(x_n\),

\[
L_s(x_n)+U_s(x_n)
=\int_{-\infty}^{+\infty}f_s(y)\,dy.
\]

The right side is independent of \(n\). Consequently the mismatch between
the lower and upper collar charts is a single global boundary class:

\[
\mathcal B_s
=\iota_B\bigl(L_s(x_n)+U_s(x_n)\bigr).
\]

The second load-bearing theorem is the representation identity

\[
\boxed{
\mathcal B_s
=\mathcal B^{\Xi}_s,}
\]

where \(\mathcal B^{\Xi}_s\) is the exterior Euler/Xi boundary already
constructed in the intrinsic Mellin representation.

The proof must proceed in the EEP-to-classical direction:

1. derive the bilateral integral from the two native EEP primitives;
2. split it into prime, Archimedean, and pole contributions;
3. use the intrinsic theta/gamma/pole identities;
4. identify the resulting EEP boundary coordinate with completed Xi; and
5. transport the equality back into the CAP boundary carrier.

This identity must hold for every admissible parameter, not merely at zeros.

## 6. Finite Green law and bilateral completion

For a finite interval \([-N,N]\), prove the routed-current Green identity

\[
\begin{aligned}
\sum_{n=-N}^{N}
\left(
\|\psi_{s,n}\|^2
-\|T_s\psi_{s,n}\|^2
\right)
&=
\sum_{n=-N}^{N}\|D_{s,n}\|^2\\
&\quad+
\Phi^-_{s,-N}
-\Phi^+_{s,N+1}
+\mathcal B_s.
\end{aligned}
\]

The proof combines:

- the existing one-cell positive Green identity;
- the proved incidence/Green coefficient comparison;
- internal collar cancellation;
- the lower chart on the negative hierarchy;
- the upper chart on the positive hierarchy; and
- their unique mismatch \(\mathcal B_s\).

Now take \(N\to\infty\). The already proved theta tail estimates give

\[
\Phi^-_{s,-N}\to0,
\qquad
\Phi^+_{s,N+1}\to0.
\]

After proving summability of the positive detail energies, obtain

\[
\boxed{
\|\psi_s\|^2-\|T_s\psi_s\|^2
=\sum_{n\in\mathbb Z}\|D_{s,n}\|^2
+\mathcal B^{\Xi}_s.}
\]

## 7. Only now use a zero

At a completed Euler/Xi zero,

\[
\mathcal B^{\Xi}_s=0.
\]

Therefore

\[
\|\psi_s\|^2-\|T_s\psi_s\|^2
=\sum_{n\in\mathbb Z}\|D_{s,n}\|^2\ge0.
\]

For the separately proved nonzero Mellin mode, this gives forward passivity:

\[
\eta^{\operatorname{Re}(s)-1/2}\le1,
\qquad
\operatorname{Re}(s)\le\tfrac12.
\]

Reflection supplies the opposite inequality and hence

\[
\operatorname{Re}(s)=\tfrac12.
\]

This deduction is the final formal consequence. The RH-strength content lies
in Sections 3--6, especially the two boxed comparison identities.

## 8. Lean implementation ledger

Implemented in

`EEPRH/AnalyticEEP/NativeEulerCAPAnalyticCompletion.lean`

with the following status.

1. Define the exact hierarchy log scale and cells — **complete**.
2. Define the lower/upper analytic primitives in the CAP carrier —
   **complete**.
3. Prove both finite-difference identities — **complete**.
4. Prove lower and upper CAP tail vanishing — **complete**.
5. Define the analytic exterior mismatch — **complete**.
6. Prove cut independence and equality with the centered-theta transform —
   **complete**.
7. Prove centered \(\Xi\) equals the intrinsic CAP boundary — **complete**.
8. Prove the weighted Hat-collar completion and Xi readout converge —
   **already complete and reused**.
9. Prove the differentiated centered-theta transform equals centered
   \(\Xi\) — **not proved; exact comparison isolated**.
10. Decompose the analytic cell integral into authenticated prime,
    Archimedean, and pole source currents — **not proved**.
11. Identify the resulting routed collar with the analytic cell phase —
    **not proved**.
12. Construct the routed Hilbert state and bilateral Green identity —
    **blocked on 9--11**.
13. Derive passivity and apply reflection — **not proved**.

The focused audit must print the axioms of every comparison and completion
theorem. The final theorem is acceptable only if it has no premise equivalent
to center-line selection, universal admission, weighted completion, or RH.

## 9. Non-circular acceptance tests

| Test | Required outcome |
|---|---|
| Source densities | Imported from the intrinsic Euler/theta construction |
| Router | The existing authenticated 66-seam carrier |
| Cell increment | Derived from an interval integral |
| Collar primitive | Derived from lower/upper centered-theta primitives |
| Tail vanishing | Reuses independently proved analytic estimates |
| Exterior seam | The lower/upper mismatch, retained explicitly |
| Xi comparison | Proved for all admissible parameters |
| Positive detail | The existing fixed Hilbert metric |
| Use of a zero | Only after the completed Green identity |
| Reflection | Only in the final center-line deduction |

## 10. Exact scientific boundary

The finite router has solved the local incidence problem. The remaining
analytic comparison is not a cosmetic repackaging: it must show that the
arithmetic current integrated over every Hat scale cell is exactly the current
seen by the authenticated CAP collar, and that the unique mismatch between
the two vanishing primitive charts is completed Xi.

If those identities are derived from the existing primitive sources, this
closes the intended architecture. If they fail, the failure identifies the
precise mismatch between the finite CAP router and the analytic Euler/theta
flow. They cannot be repaired by defining the mismatch to equal Xi or by
assuming the resulting passivity law.
