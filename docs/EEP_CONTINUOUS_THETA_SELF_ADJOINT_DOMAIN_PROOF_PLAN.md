# Continuous theta/CAP closed-domain and self-adjointness proof plan

> **Execution status (Wave 55): complete.**  The positive `L²` carrier,
> unbounded Schwartz core, Green symmetry, Fourier normal form, exact
> imaginary resolvents, dense shift ranges, unconditional essential
> self-adjointness, maximal-domain equality, and Schwartz graph-core theorem
> are now machine checked.  See
> `EEP_CONTINUOUS_THETA_SELF_ADJOINT_DOMAIN_EXECUTION.md`.  The remaining
> Euler–theta issue is a separate spectral-mode realization problem, not an
> unproved self-adjointness premise.

![Roadmap from the local port to the global operator](figures/self-adjoint-global-operator-roadmap.png)

![Closed-domain and self-adjointness theorem](figures/closed-domain-self-adjointness-theorem.png)

## 1. Why this sounds familiar

Most of the ingredients have already been constructed, but at three
different logical levels:

| Level | Already machine checked | What it does not yet imply |
|---|---|---|
| Pointwise/local | theta differential laws, primitive pair coefficient, positive three-role port, finite Green identity | an operator on a complete Hilbert space |
| Profile/global-formal | lower and upper modes are differentiable, nonzero, and satisfy the same open-port law; the bilateral return seam closes at a centered Xi zero | that integration by parts remains valid on the closed operator domain |
| Abstract spectral | a nonzero mode of a positive symmetric centered pencil has real centered parameter | that the concrete theta/CAP differential pencil is such a self-adjoint realization |

Thus the remaining step is familiar because its **formal Green algebra** has
already appeared repeatedly. The new content is functional analytic:

1. choose the Hilbert completion;
2. define the unbounded graph relation on a dense core;
3. close it;
4. identify its adjoint domain; and
5. prove the chosen Hat/CAP seam is maximal self-adjoint, not merely
   symmetric.

## 2. One precision: start with a linear relation

The EEP pencil is generalized. Its gauge map can have a kernel, and the
theta source is an auxiliary port coordinate. Therefore the most accurate
first object is a **linear relation**, not an everywhere-defined operator.

For legal profile data \(Y\), let

\[
u=\mathcal L Y,
\qquad
v=-\mathcal GY,
\]

and define

\[
\mathfrak A_0
=\{(u,v):u=\mathcal LY,\ v=-\mathcal GY,
          \ Y\in\mathcal D_0\}
\subset \mathcal H\oplus\mathcal H.
\tag{1}
\]

If \(\mathcal L\) is later proved injective on the closed legal domain, this
relation is the graph of an ordinary operator. That single-valuedness is not
needed for spectral reality: a self-adjoint relation also has real
eigenvalues.

The diagrams use “operator” for readability, but the Lean construction
should use (1) until injectivity is proved.

## 3. The exact Hilbert carrier

Write the two chiral copies of the three-role port as

\[
Y=(Y_-,Y_+),
\qquad
Y_\chi=(r_\chi,\kappa_\chi,\rho_\chi)\in\mathbb C^3.
\]

The existing positive chiral CAP Gram matrix is

\[
M_{\rm CAP}=\begin{pmatrix}3&2\\2&3\end{pmatrix}>0.
\]

Apply it independently to the visible, source, and reservoir roles:

\[
W=M_{\rm CAP}\otimes I_3>0.
\tag{2}
\]

The coefficient Hilbert space is

\[
\mathcal H
=L^2\!\left(\mathbb R,\mathbb C^6;
             W\,dx\right).
\tag{3}
\]

Equivalently, use the existing CAP Gram factor to embed (3) isometrically
into ordinary \(L^2(\mathbb R;\mathbb C^{12})\). The second form is likely
easier in Lean because positivity becomes the ordinary `PiLp` inner product.

The weight and embedding are fixed before a spectral parameter or zero is
introduced.

## 4. The differential expression on the legal core

Let

\[
K=\mathsf{centeredThetaLogKernel},
\qquad
V=(K')^2-KK'',
\qquad
p'=V'=K'K''-KK'''.
\]

The visible normalized channel already has

\[
\mathcal L_{\rm vis}r=-iK^2r',
\tag{4}
\]

\[
\mathcal G_{\rm vis}r
=-K^2r''-KK'r'+Vr.
\tag{5}
\]

The positive reservoir has

\[
\mathcal L_{\rm res}\rho=\rho,
\qquad
\mathcal G_{\rm res}\rho
=-i\rho'+i\frac{p'}2\rho.
\tag{6}
\]

The authenticated off-diagonal source connection is

\[
C_{p'}(r,\kappa,\rho)
=\left(
 i\frac{p'}2\rho,
 -i\rho,
 -i\frac{p'}2r+i\kappa
 \right).
\tag{7}
\]

Equation (7) and its adjoint return are lossless in (2). On the diagonal
polarization \(\rho=r\), its reservoir row is exactly

\[
-i\bigl(r'-(-i\alpha r+\kappa)\bigr).
\tag{8}
\]

The initial core \(\mathcal D_0\) should consist of smooth compactly
supported six-channel profiles that:

- satisfy the typed CAP role constraints;
- use the genuine coefficient \(p'\) from the theta atoms;
- obey the fixed chirality/orientation convention; and
- have no condition involving \(\alpha\), a zero, passivity, or RH.

## 5. First theorem: density and finite Green symmetry

### 5.1 Density

Prove that compact legal profiles are dense in \(\mathcal H\). The intended
proof is:

1. approximate an arbitrary \(L^2\) profile by compactly supported simple
   profiles;
2. smooth by convolution on logarithmic scale;
3. apply the fixed CAP role projection; and
4. use boundedness of that finite-dimensional projection to preserve
   convergence.

The key theorem will have the shape

```lean
theorem denseRange_legalThetaCAPCore :
  DenseRange legalThetaCAPCoreInclusion
```

### 5.2 Integrated Green identity

Sum the proved one-cell Green identity over atom pairs and chiral channels,
then integrate over \([-R,R]\):

\[
\langle \mathcal GY,\mathcal LZ\rangle_{[-R,R]}
-\langle \mathcal LY,\mathcal GZ\rangle_{[-R,R]}
=\mathcal B_R(Y,Z)-\mathcal B_{-R}(Y,Z).
\tag{9}
\]

For compactly supported core profiles, the two endpoint terms vanish. Hence

\[
\langle v_Y,u_Z\rangle=\langle u_Y,v_Z\rangle,
\]

so \(\mathfrak A_0\) is symmetric.

This step uses only the local theorem already proved plus the fundamental
theorem of calculus. It does not use an Euler zero.

## 6. Second theorem: closure and maximal domain

Define the graph norm

\[
\|Y\|_{\rm graph}^2
=\|\mathcal LY\|_{\mathcal H}^2
+\|\mathcal GY\|_{\mathcal H}^2.
\tag{10}
\]

Since every symmetric relation is closable, let

\[
\mathfrak A_{\min}=\overline{\mathfrak A_0}.
\]

Independently define the maximal relation by locally absolutely continuous
profiles:

\[
\mathcal D_{\max}
=\left\{Y:
  \mathcal LY,\mathcal GY\in\mathcal H,
  \ Y\text{ is locally AC and satisfies the CAP typing}
 \right\}.
\tag{11}
\]

The target theorem is

\[
\mathfrak A_0^*=\mathfrak A_{\max}.
\tag{12}
\]

The proof of (12) has two directions:

- local integration by parts puts every maximal profile in the adjoint;
- testing against compact local profiles shows every adjoint element has
  the weak derivatives and local regularity required by (11).

## 7. Third theorem: boundary traces and CAP gluing

For \(Y\in\mathcal D_{\max}\), prove the endpoint Green traces exist. Package
them as boundary maps

\[
\Gamma_-Y,\Gamma_+Y\in\mathcal P,
\]

where \(\mathcal P\) is the finite-dimensional visible/source/reservoir port
space. Then prove the global Lagrange identity

\[
\langle v_Y,u_Z\rangle-\langle u_Y,v_Z\rangle
=\langle\Gamma_+Y,J\Gamma_+Z\rangle
-\langle\Gamma_-Y,J\Gamma_-Z\rangle.
\tag{13}
\]

The Hat/CAP seam is a fixed, parameter-independent unitary

\[
U_{\rm CAP}:\mathcal P\to\mathcal P
\]

coming from chirality reversal and the already proved adjoint-return rule.
Define the closed legal domain by

\[
\mathcal D_{\rm CAP}
=\{Y\in\mathcal D_{\max}:
      \Gamma_+Y=U_{\rm CAP}\Gamma_-Y\}.
\tag{14}
\]

Prove that the graph of (14) is a maximal isotropic—or Lagrangian—subspace
for the boundary form in (13). This proves symmetry and rules out adding any
larger symmetric boundary domain.

## 8. Fourth theorem: self-adjointness

Maximal boundary isotropy should give

\[
\mathfrak A_{\rm CAP}=\mathfrak A_{\rm CAP}^*.
\tag{15}
\]

For a direct Lean proof, verify the equivalent range criterion

\[
\operatorname{Ran}(\mathfrak A_{\rm CAP}\pm i)=\mathcal H.
\tag{16}
\]

The intended proof of (16) is a variation-of-constants construction:

1. solve the inhomogeneous first-order port system on each half-line;
2. choose the unique square-integrable lower solution at \(-\infty\) and
   upper solution at \(+\infty\);
3. use the CAP seam matrix to solve the finite matching system; and
4. use the existing theta decay/tail estimates to prove the solution and its
   graph image lie in \(\mathcal H\).

This is the most load-bearing part. Merely showing that (13) vanishes proves
symmetry; proving (16), or an equivalent deficiency-index theorem, proves
self-adjointness.

## 9. Fifth theorem: the Euler mode inhabits the domain

Only after (15) is established do we insert a centered Xi zero. For every
\(\alpha\) with

\[
\mathsf{centeredXiEEP}(\alpha)=0,
\]

the existing bilateral source-port theorem gives:

1. the lower mode solves the genuine affine transport;
2. the upper mode solves the same transport;
3. their adjoint-return seam vanishes; and
4. the lower and upper modes glue.

The remaining membership proof must add the global estimates:

\[
\mathcal L\Psi_\alpha\in\mathcal H,
\qquad
\mathcal G\Psi_\alpha\in\mathcal H,
\qquad
\Gamma_+\Psi_\alpha
=U_{\rm CAP}\Gamma_-\Psi_\alpha.
\tag{17}
\]

The existing nonvanishing theorem supplies

\[
\mathcal L\Psi_\alpha\ne0.
\tag{18}
\]

Together, (17)--(18) give a nonzero eigenpair of the self-adjoint relation:

\[
(u_\alpha,\alpha u_\alpha)
\in\mathfrak A_{\rm CAP},
\qquad u_\alpha\ne0.
\tag{19}
\]

## 10. Final spectral deduction

Self-adjointness and (19) imply

\[
\alpha\|u_\alpha\|^2
=\langle\alpha u_\alpha,u_\alpha\rangle
=\langle u_\alpha,\alpha u_\alpha\rangle
=\overline\alpha\|u_\alpha\|^2.
\]

Since \(u_\alpha\ne0\),

\[
\alpha=\overline\alpha,
\qquad \operatorname{Im}(\alpha)=0.
\tag{20}
\]

For

\[
\alpha=\tau+i\left(\frac12-\sigma\right),
\]

equation (20) gives

\[
\sigma=\frac12.
\]

The already proved centered-Xi/classical-Xi and Riemann-reduction theorems
then supply the final implication to Mathlib's `RiemannHypothesis`.

## 11. Lean package to construct

The intended implementation sequence is:

1. `NativeContinuousThetaCAPHilbertCarrier.lean`
   - \(W=M_{\rm CAP}\otimes I_3\), isometric Gram embedding, \(L^2\) carrier.
2. `NativeContinuousThetaCAPCoreRelation.lean`
   - legal compact core, maps \(\mathcal L,\mathcal G\), graph relation.
3. `NativeContinuousThetaCAPIntegratedGreen.lean`
   - finite-interval identity, compact-core symmetry, density.
4. `NativeContinuousThetaCAPMaximalRelation.lean`
   - graph closure, maximal domain, adjoint characterization.
5. `NativeContinuousThetaCAPBoundaryTriplet.lean`
   - endpoint traces, global Lagrange identity, CAP seam unitary.
6. `NativeContinuousThetaCAPSelfAdjoint.lean`
   - maximal isotropy and range/deficiency proof.
7. `NativeContinuousThetaCAPEulerMode.lean`
   - Xi-zero mode membership and nonvanishing.
8. `NativeContinuousThetaCAPRiemann.lean`
   - spectral reality, critical-line law, final RH implication.

## 12. Non-circular acceptance tests

The construction is accepted only if:

- \(\mathcal H,\mathcal D_0,\mathcal G,\mathcal L\), and \(U_{\rm CAP}\) are
  defined without \(\alpha\), a zero, the critical line, or RH;
- the primitive coefficient is the proved theta-atom determinant;
- density and the adjoint-domain characterization are proved;
- endpoint traces and their decay are proved from theta/CAP estimates;
- self-adjointness uses maximal isotropy plus (16), not a declared field;
- the Xi-zero premise is first used only for the mode-gluing/membership
  theorem; and
- the resulting eigenmode is proved nonzero in the positive carrier.

If any of those gates fails, the failure identifies a genuine analytic
obstruction. Passing all of them would complete the concrete Hilbert--Pólya
step rather than merely restating it.

## 13. Physical intuition

The local construction is a lossless tiled waveguide. Each Hat/CAP cell has
three coupled currents: the visible wave, the theta pump, and an elastic
reservoir. The local valves conserve energy; adjacent seams cancel.

On an infinite guide, however, local conservation does not by itself prevent
energy from escaping at the two ends. The graph domain determines which
infinite-energy profiles are excluded, and the boundary maps measure the
remaining endpoint flux. The chiral CAP rule glues incoming and outgoing
ports. Self-adjointness is the statement that this gluing closes **every**
possible leak and introduces no hidden sink or source.

Once that global guide is proved self-adjoint, a closed nonzero theta wave
cannot carry a complex growth rate. Its scale frequency must be real, which
is exactly the centered critical-line condition.
