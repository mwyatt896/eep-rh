# The fixed source-aware CAP spectral colligation

> **Route status (Wave 80):** the rank-one fixed-source operator and its
> finite/infinite Weyl calculus are implemented and retained as a diagnostic.
> The proposed main continuation is now the role-by-chirality matrix-valued
> construction in
> [`EEP_MULTIPORT_CAP_WEYL_REALIZATION_PLAN.md`](EEP_MULTIPORT_CAP_WEYL_REALIZATION_PLAN.md).
> This file remains the record of the scalar route and its exact rigidity
> boundary.

## Purpose

The scalar arithmetic calculation is complete on the strict centered right
half-plane:

\[
\mathcal C_\theta(s)
  =\Xi_{\mathrm{EEP}}(s)\,\det{}_2(I-T_p(s)),
\qquad
\det{}_2(I-T_p(s))\ne0,
\]

and hence

\[
\mathcal C_\theta(s)\det{}_2(I-T_p(s))^{-1}
  =\Xi_{\mathrm{EEP}}(s).
\]

This proves a global scalar relative-determinant identity. It does **not** yet
prove that a zero of the scalar is a spectral point of a fixed self-adjoint
operator. A transfer function can vanish by cancellation even when no
operator eigenvalue or boundary resonance is present.

The exact remaining construction is therefore a fixed, source-aware Hat/CAP
operator system whose boundary/Weyl determinant is the already proved
counterterm. The direction of construction must be

\[
\text{primitive incidence}
\longrightarrow
\text{fixed operator and boundary ports}
\longrightarrow
\text{Schur/Weyl response}
\longrightarrow
\mathcal C_\theta,
\]

not the reverse.

![Architecture of the fixed CAP spectral colligation](assets/eep-fixed-cap-spectral-colligation-overview-v1.png)

## What already exists

### Arithmetic dynamics

For each finite prime cutoff `J`, Lean has the fixed Hermitian generator

\[
L_J=\operatorname{diag}(\log p),
\]

and proves

\[
e^{-sL_J}=\operatorname{diag}(p^{-s}).
\]

The source-block Schur complement is `I - exp(-s L_J)`. Its regularized
determinant converges and is nonzero for `Re(s) > 1/2`.

### Continuous Hat/CAP scale dynamics

Lean has the parameter-independent symmetric core

\[
G_\theta=-i\frac d{dt}+S_{\mathrm{CAP}}
\]

on the complete positive multichannel Hat/CAP Hilbert carrier. Its closure is
proved self-adjoint, and its full-carrier Cayley transform is unitary. No
arithmetic role, chirality channel, or scale-memory coordinate is projected
to a scalar.

### Theta completion

The bilateral centered-theta Mellin transform is globally convergent and is
proved equal to the completed Euler function. Combining this channel with
the nonvanishing prime `det₂` gives the scalar counterterm above.

### Exact logical boundary

Lean now proves on `Re(s) > 1/2`:

\[
\mathcal C_\theta(s)=0
\iff
\Xi_{\mathrm{EEP}}(s)=0.
\]

It also proves that a real-spectral-parameter theorem for this counterterm
would exclude every strict-right zero. That real-spectrum theorem must come
from the operator domain; it is not supplied by the scalar factorization.

## Physical intuition

Think of the construction as two already working machines:

1. The prime machine is an infinite bank of oscillators with natural
   frequencies `log p`.
2. The theta/CAP machine is a lossless, two-sided scale channel carrying the
   Archimedean flow, chirality, boundary memory, and inflation hierarchy.

We have proved that two external gauges, when combined algebraically, display
`Xi`. But equal gauge readings do not prove that the two machines form one
closed conservative device. The missing coupling is the physical junction
that routes flow between them while preserving the complete energy ledger.

Once that junction is constructed, eliminating its inaccessible internal
reservoir must reproduce the gauge formula. At that point a zero is not just
destructive interference in an externally defined scalar: it is failure of
invertibility of the boundary problem for one fixed conservative operator.

## Correct operator architecture

The natural ambient carrier is

\[
\mathcal H
=\mathcal H_p\oplus\mathcal H_\theta\oplus\mathcal H_m,
\]

where:

- `H_p` is the prime-orbit source carrier;
- `H_theta` is the existing continuous positive Hat/CAP carrier;
- `H_m` retains source/collar memory needed to make routing conservative.

The intended formal object is a symmetric boundary system, schematically

\[
\mathcal A=
\begin{pmatrix}
L_p & B^*\\
B   & G_\theta
\end{pmatrix},
\]

with memory incorporated either into the lower block or as a third explicit
row and column. The coupling `B` must satisfy all of the following:

- it is fixed before the spectral parameter `s` is introduced;
- it is derived from authenticated arithmetic roles, Hat/CAP incidence,
  chirality, and collar orientation;
- its adjoint is the reverse oriented routing law;
- it is bounded, relatively bounded, or implemented through a proved
  boundary triple so that the resulting extension is self-adjoint;
- it retains the full state and does not use `Xi`, a zero predicate, or a
  desired norm defect in its definition.

The earlier phrase “intertwine with the continuous CAP operator” must be read
carefully. The complete coupled operator cannot be globally equivalent to
`G_theta`, because it has a real arithmetic source sector. The required law
is instead:

- away from the source seam, projection to the theta channel agrees with the
  existing `G_theta` action; and
- the source-coupled extension is self-adjoint by a Green/boundary theorem.

## Intended proof

![Exact finite-to-infinite proof plan](assets/eep-fixed-cap-spectral-colligation-proof-plan-v1.png)

### Theorem 1 — the infinite prime-log operator

Define

\[
(L_px)_p=(\log p)x_p,
\qquad
\mathcal D(L_p)=
\left\{x:\sum_p(\log p)^2|x_p|^2<\infty\right\}.
\]

Prove directly that `L_p` is positive and self-adjoint and that its finite
coordinate compressions are the existing matrices `L_J`.

This step removes the last finite-cutoff ambiguity from the arithmetic
generator. It does not yet couple arithmetic to theta.

### Theorem 2 — authenticated source boundary maps

Construct boundary maps

\[
\Gamma_0,\Gamma_1:\mathcal D(S_0^*)\to\mathcal K
\]

from the actual prime, Archimedean, pole, collar, boundary, chirality, and
scale-memory seams. Here `S_0` is the minimal uncoupled restriction of
`L_p direct-sum G_theta` and `K` is the finite or trace-class boundary port.

The finite local theorem must be the Green identity

\[
\langle S_0^*x,y\rangle-
\langle x,S_0^*y\rangle
=
\langle\Gamma_1x,\Gamma_0y\rangle-
\langle\Gamma_0x,\Gamma_1y\rangle.
\]

The proof must be a sum of oriented local incidence identities. Internal Hat
seams cancel in pairs; only the authenticated source/collar ports survive.

### Theorem 3 — the fixed self-adjoint coupling

Choose a fixed self-adjoint boundary relation `Theta` derived from the same
role-labelled CAP junction and define

\[
\mathcal D(A_\Theta)=
\{x\in\mathcal D(S_0^*):\Gamma_1x=\Theta\Gamma_0x\}.
\]

Prove that `A_Theta` is self-adjoint. Depending on the final source vector,
this will use one of two exact routes:

1. bounded/relatively bounded coupling and Kato--Rellich; or
2. a surjective boundary triple and the standard self-adjoint-extension
   theorem.

The second route is safer if the prime source is distributional rather than
an ordinary `l2` vector.

### Theorem 4 — finite Schur/Weyl calculation

At finite prime cutoff `J` and finite theta collar `R`, calculate the Weyl
function `M_{J,R}(z)` of the boundary system. Prove by literal block
elimination that

\[
\det(\Theta-M_{J,R}(z))
\]

equals the finite source-aware theta counterterm, up to the already explicit
nonzero prime regularization.

This is the decisive finite symbolic identity. Its proof may use only:

- the diagonal prime-log semigroup;
- the centered theta source coefficients;
- the authenticated role/Fold incidence table;
- chirality and orientation signs; and
- ordinary block determinant algebra.

It may not call `eepXi`, a zero predicate, critical-line centering, endpoint
admission, or a predeclared counterterm equality.

### Theorem 5 — completion

Send `J,R` to infinity and prove:

- strong or norm-resolvent convergence of the coupled operators;
- Hilbert--Schmidt/trace-ideal convergence of the relative resolvent;
- convergence of the finite Weyl determinants;
- cancellation of internal scale seams; and
- convergence to the already constructed theta counterterm.

The target identity is

\[
\det{}_2\!\bigl((A_\Theta-z)(A_0-z)^{-1}\bigr)
=
\mathcal C_\theta(s),
\qquad s=\tfrac12+i\alpha,
\]

or the corresponding boundary determinant if the perturbation is expressed
through a boundary triple.

### Theorem 6 — nonreal resolvent consequence

Because `A_Theta` is self-adjoint, every nonreal `alpha` lies in its
resolvent. The boundary determinant is therefore nonzero there. The already
proved nonvanishing of the prime `det₂` gives

\[
\Xi_{\mathrm{EEP}}(s)=0
\Longrightarrow
\alpha\in\mathbb R,
\qquad s=\tfrac12+i\alpha.
\]

Equivalently `Re(s)=1/2`. The existing global comparison then transfers the
native statement to Mathlib's exact formulation of the Riemann hypothesis.

This final deduction is already formalized conditionally. The new work is
Theorems 1--5, especially the incidence-derived boundary maps and finite Weyl
identity.

## Why this sounds familiar but is not already done

Earlier files prove all of the following separately:

- source-aware finite routers;
- Green and Pythagorean identities;
- a self-adjoint continuous CAP generator;
- full-carrier Cayley transport;
- theta/Mellin equality with `Xi`;
- prime `det₂` convergence; and
- many exact equivalences between proposed endpoint-admission statements and
  critical-line selection.

They do **not** yet prove that one independently defined source coupling has
both properties simultaneously:

1. its closed operator extension is positive/self-adjoint; and
2. its Weyl/Schur determinant is the theta counterterm.

Past candidates generally satisfied one side but not the other. Some were
lossless but retained a nonzero source residual; others reproduced the scalar
response only after an RH-strength admission condition was imposed. The
current relative-determinant work isolates the exact analytic normalization
needed, so the new construction is narrower than those earlier attempts.

## Acceptance tests

The operator realization is accepted only if all tests pass:

1. **Parameter independence:** the operator and boundary relation are defined
   before `s`, `alpha`, or a zero predicate appears.
2. **Geometric authentication:** every coupling coefficient is derived from
   a declared role-labelled Hat/CAP incidence or source law.
3. **Full-state retention:** no conditional expectation or scalar readout is
   used as the transported state.
4. **Green identity:** symmetry is proved from local seam cancellation.
5. **Closed positive domain:** self-adjointness is proved, not stored as a
   field.
6. **Finite factorization first:** the Schur/Weyl identity is established at
   finite cutoff before taking limits.
7. **Independent convergence:** all operator and determinant limits are
   justified without zero-location assumptions.
8. **No hidden RH premise:** axiom audits must show no admission, passivity,
   critical-line, or RH-strength hypothesis in the dependency graph.

## Failure criteria

## Execution checkpoint

The operator half of this plan has now been carried out.

- The prime-log multiplication operator is realized on its natural infinite
  domain.
- A fixed source channel is coupled by a bounded self-adjoint off-diagonal
  perturbation.
- The resulting parameter-independent colligation is proved self-adjoint.
- Its finite Schur response is calculated explicitly.
- Its infinite Weyl response is defined by an absolutely summable series off
  the real axis.
- Finite prime packets converge to that response.
- The Herglotz identity proves that the response has no nonreal zeros.

The exact remaining theorem is now the following realization statement:

\[
  \exists g\in\ell^2,\ \exists a\in\mathbb R,\ \forall s
  \quad
  M_{g,a}(\alpha(s))=C_\theta(s).
\]

The quantifier order is essential: one source and one operator must work for
all parameters.  Lean proves that this statement implies strict-right
zero-freeness of the completed Euler function and, after reflection, Mathlib's
`RiemannHypothesis`.  No source satisfying the identity has been constructed.
Thus the plan has produced the intended operator and has reduced its final
comparison to one explicit arithmetic realization theorem; it has not turned
that theorem into a definition or assumption.

The route must be stopped or redesigned if any of the following occurs:

- the source vector is not in the proposed Hilbert or boundary space;
- the coupling is not relatively bounded and no valid boundary triple is
  obtained;
- the finite Schur complement has an uncancelled local source residual;
- the Weyl determinant gives only an absolute square and loses phase;
- the limit determinant is inserted by definition rather than derived;
- a scalar transfer zero is treated as an eigenvalue without a proved
  Fredholm/Weyl equivalence; or
- self-adjointness requires assuming real zero parameters.

These checks make the route falsifiable. A failure would be a precise
operator-theoretic obstruction, not a reason to relabel the scalar identity
as a spectral proof.
