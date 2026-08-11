# Coupled theta-source CAP port: intended proof

![Scalar obstruction and coupled repair](figures/coupled-multichannel-cap-port.png)

![Finite proof to global pencil](figures/coupled-theta-source-cap-port-proof-roadmap.png)

## 1. Exact status

The earlier construction established two correct lifts of the continuous
theta mode, but in different scalar carriers.

The polarization-preserving lift uses

\[
q=r.
\]

It cancels the visible Green bulk because the visible and reservoir
polarizations agree.  The arbitrary-parameter reservoir lift instead obeys

\[
q'=\left(\frac{p'}2-i\alpha\right)q.
\]

For the genuine centered theta mode,

\[
r'=-i\alpha r+K,
\]

so the diagonal lift leaves the exact residual

\[
-i\left(K-\frac{p'}2r\right).
\]

This is not a failure of the theta mode, positivity, or the primitive-pair
decomposition.  It says that one scalar coordinate is being asked to carry
two independent pieces of information: the visible amplitude and its affine
theta source.

## 2. What is already available

| Component | Status | Reusable formal source |
|---|---|---|
| Genuine theta atoms and derivatives through order three | proved at every finite cutoff | `NativeContinuousThetaPrimitiveAtoms.lean` |
| Ordered pair potential and \(\sum P'_{\mu\nu}=V'\) | proved | `NativeContinuousThetaPairPotential.lean` |
| Positive scalar dynamic reservoir | proved | `NativeContinuousThetaDynamicPairReservoir.lean` |
| Exact diagonal mismatch | proved | `NativeContinuousThetaCoupledPairCell.lean` |
| Positive chiral CAP fibre | proved for arbitrary Hilbert coefficients | `NativeChiralCAPFiberHilbertLift.lean` |
| Signed and graded Green ports | proved | `NativeEulerCAPGradedGreenColligation.lean` |
| Source-facing CAP boundary | proved | `NativeEulerCAPSourceFacingColligation.lean` |
| Global oriented positive CAP pencil for a symmetric scale operator | proved | `NativeGlobalOrientedCAPPencil.lean` |
| One theta-source cell combining all of the above | **not yet proved** | next construction |

Thus the familiar outer machinery is real.  The missing theorem is the
finite intertwiner that puts the actual continuous theta source and the
primitive-pair reservoir inside one positive CAP state.

## 3. Primitive off-diagonal source identity

For an ordered atom pair \((\mu,\nu)\), define the two jet vectors

\[
a_\mu=
\begin{pmatrix}
k''_\mu\\
k_\mu
\end{pmatrix},
\qquad
b_\nu=
\begin{pmatrix}
k'''_\nu\\
k'_\nu
\end{pmatrix},
\qquad
J=
\begin{pmatrix}
0&1\\
-1&0
\end{pmatrix}.
\]

Then the already-authenticated primitive coefficient is exactly

\[
a_\mu^{\mathsf T}Jb_\nu
=k''_\mu k'_\nu-k_\mu k'''_\nu
=P'_{\mu\nu}.
\tag{1}
\]

Equation (1) is the proposed source of the new connection.  It is important
that \(J\) and both jet vectors are defined before a spectral parameter,
zero, norm inequality, or passivity statement appears.

The first new Lean theorem should therefore be a literal finite identity:

```lean
theorem primitiveThetaSource_symplectic_eq_pairDerivative
    (mu nu : Fin count) (x : ℝ) :
    thetaSourceSymplecticFlux count mu nu x =
      finiteThetaPairPotentialDerivative count mu nu x := by
  ...
```

## 4. The coupled cell

Use one typed state for each ordered pair and chirality:

\[
Y_{\mu\nu,\chi}
=\bigl(r,\kappa,\rho\bigr)_{\mu\nu,\chi}.
\]

The roles are:

- \(r\): the visible normalized theta amplitude;
- \(\kappa\): the primitive theta source, whose finite sum is \(K\);
- \(\rho\): the lossless pair-potential storage channel;
- \(\chi\in\{+,-\}\): the oriented CAP boundary copy.

The visible row of the pencil is fixed by the actual theta equation:

\[
G_{\mathrm{vis}}(r,\kappa)
=-ir'+i\kappa,
\qquad
L_{\mathrm{vis}}(r,\kappa)=r.
\tag{2}
\]

Indeed, if \(r'=-i\alpha r+\kappa\), then

\[
G_{\mathrm{vis}}(r,\kappa)+\alpha L_{\mathrm{vis}}(r,\kappa)=0.
\tag{3}
\]

This removes the scalar mismatch without making \(\kappa\) a function of
\(r\) or of a zero.  The source is an independent coordinate constructed
from the theta atoms.

The off-diagonal source connection must be paired with its CAP adjoint.  In
block form the connection is required to have the lossless structure

\[
A_{\mathrm{src}}
=
\begin{pmatrix}
0&C_{\mu\nu}\\
-C_{\mu\nu}^{\sharp}&0
\end{pmatrix},
\tag{4}
\]

where \(C^{\sharp}\) is the adjoint in the positive CAP metric.  Thus the
source transfers energy between channels but does not create it.

## 5. Positive CAP realization

The existing positive chiral embedding is

\[
B(x,y)=(x+y,x+y,x,y),
\]

with Gram matrix

\[
M=B^*B=
\begin{pmatrix}
3&2\\
2&3
\end{pmatrix}>0.
\tag{5}
\]

The new multi-channel metric should be constructed as a Gram factor

\[
H_{\mu\nu}=R_{\mu\nu}^*R_{\mu\nu},
\tag{6}
\]

using the chiral CAP lift and the primitive atom channels.  Positivity then
follows from the construction rather than from a desired energy inequality.

The decisive finite matrix identity is

\[
H'_{\mu\nu}
+A_{\mu\nu}^*H_{\mu\nu}
+H_{\mu\nu}A_{\mu\nu}
=-P'_{\mu\nu}\Pi_{\mathrm{vis}}
+\partial_{\mathrm{CAP}}C_{\mu\nu}.
\tag{7}
\]

The entries of \(A_{\mu\nu}\) must come only from:

1. the atom jets in (1);
2. the authenticated CAP orientation and incidence maps;
3. the visible/source row (2); and
4. the adjoint-return rule (4).

No entry may depend on a zero, on \(\operatorname{Re}(s)=1/2\), or on a
square root of a desired norm deficit.

## 6. One-cell Green theorem

Polarizing (7) gives the target local identity

\[
\begin{aligned}
&\langle G_{\mathrm{cell}}Y,
          L_{\mathrm{cell}}Z\rangle_H
-\langle L_{\mathrm{cell}}Y,
          G_{\mathrm{cell}}Z\rangle_H\\
&\qquad=
-iP'_{\mu\nu}\,\overline{r_Y}r_Z
+\partial_x B_{\mu\nu}(Y,Z)
+\partial_{\mathrm{CAP}}S_{\mu\nu}(Y,Z).
\end{aligned}
\tag{8}
\]

The visible theta channel already contributes

\[
+iP'_{\mu\nu}\,\overline{r_Y}r_Z.
\]

Therefore the two bulk terms cancel within the same typed state.  This is
stronger than the earlier scalar theorem: no external condition \(q=r\) is
needed because the visible readout and the reservoir polarization are two
projections of one coupled cell.

## 7. Exact theta-mode inhabitance

For every finite cutoff and every complex \(\alpha\), construct

\[
Y_{\alpha,N}
=\bigl(r_{\alpha,N},\kappa_N,\rho_{\alpha,N}\bigr)
\]

directly from the finite theta atoms and prove

\[
(G_N+\alpha L_N)Y_{\alpha,N}=0.
\tag{9}
\]

The first component of (9) is already equation (3).  The remaining
components are the finite source and reservoir transport identities derived
from (1), (4), and CAP incidence.  This is the main new compatibility test.

The theorem must be proved for arbitrary \(\alpha\); centeredness cannot be
used to construct the state.

## 8. From one cell to the global pencil

Once (7)--(9) are proved:

1. sum over ordered pairs, using \(\sum_{\mu,\nu}P'_{\mu\nu}=V'\);
2. glue opposite chiral CAP boundaries, so internal cellular seams cancel;
3. telescope across Hat inflation levels using the existing graded Green
   colligation;
4. pass from finite theta cutoffs to the bilateral theta completion using
   the existing tail estimates;
5. close the compact legal core in the positive graph norm; and
6. apply the existing symmetric centered-pencil consequences.

The expected global conclusion of this construction is a positive symmetric
continuous theta/CAP pencil.  It should not be described as an RH proof unless
the local coupling, mode inhabitance, limit passage, and final spectral
deduction are all independently checked.

## 9. Acceptance tests

The construction passes only if all of the following hold:

- the off-diagonal coefficient is the primitive determinant (1), not an
  invented spectral correction;
- the positive metric is obtained by the Gram construction (6);
- \(A_{\mathrm{src}}\) is independent of \(\alpha\);
- the visible equation is exactly the existing theta equation;
- the same state supplies both the visible readout and the Green ledger;
- the one-cell identity is proved before gluing or taking limits;
- no zero, half-plane, passivity, admission, or RH hypothesis occurs in the
  constructors or local proofs.

If these equations have no positive solution, the coupled-port route fails.
That outcome would be a genuine mathematical obstruction rather than a
missing wrapper.  If they do have a positive solution, most of the remaining
finite-to-global machinery is already present in the project.

## 10. Physical interpretation

The visible theta channel is a main fluid channel.  The theta source
\(\kappa\) is an active pump distributed along it.  The primitive-pair
reservoir \(\rho\) is a lossless elastic side chamber.  A single scalar side
chamber could either mirror the main pressure or obey its own free transport,
but not both.

The coupled CAP port adds a physical valve between the pump and the elastic
chamber.  Its reverse, adjoint valve returns exactly the complementary force.
Because those two arrows are one lossless connection, the pump's work is
routed into storage rather than silently created or destroyed.  Opposite
chiral copies orient that exchange, and shared Hat seams cancel when the
cells are glued.

## 11. Execution status

The construction has now been executed through the finite and bilateral
port stages. See `EEP_COUPLED_THETA_SOURCE_CAP_PORT_EXECUTION.md` for the
machine-checked theorem ledger.

The crucial correction found during implementation is that the independent
theta source is a port coordinate, not a homogeneous eigenvector for every
spectral parameter. The lower and upper Hat/CAP copies solve the true affine
transport separately for arbitrary parameter; their Hilbert-adjoint return
waves cancel exactly at the native Mellin/Xi seam. The remaining global task
is the positive closed-domain/self-adjointness theorem for the unbounded
logarithmic-scale operator.
