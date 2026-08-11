# Intended proof of the Xi-zero positive spectral lift

![Carrier fork](figures/eep-xi-zero-spectral-carrier-fork-v1.png)

![Exact proof route](figures/eep-xi-zero-positive-spectral-lift-route-v1.png)

## 1. What the remaining statement means

The current Lean boundary is

\[
\Xi_{\mathrm{EEP}}(\alpha)=0
\Longrightarrow
\exists\psi\ne0,
\qquad
(\psi,-\alpha\psi)\in\mathfrak R_+.
\tag{1}
\]

Here \(\mathfrak R_+\) must be fixed before \(\alpha\) is chosen.  Equation
(1) says more than “the lower and upper theta profiles satisfy the same
local differential equation.”  It says that the globally glued profile is
an admitted spectral mode of one positive, closed, lossless Hat/CAP system.

The physical distinction was initially:

- an ordinary \(L^2\) eigenvector is a standing current with finite total
  energy over the entire infinite hierarchy;
- a generalized eigenmode may have finite energy on every finite window but
  infinite total energy, like a monochromatic traveling wave on an infinite
  channel; and
- a merely pointwise solution need satisfy neither the positive boundary
  law nor the admissible growth condition.

The carrier audit is now complete for the scalar closed mode: it belongs to
the first category.  Lean proves two-sided exponential decay, ordinary
\(L^2\) membership, and nonvanishing.  The rigged-Hilbert branch below is
therefore retained only as design history; it is not needed merely to house
the scalar Xi-zero theta mode.

## 2. First theorem: classify the Xi-zero mode

Let \(\Phi\) be the positive CAP Schwartz test space, \(\mathcal H_+\) its
\(L^2\) completion, and \(\Phi'\) its continuous anti-dual:

\[
\Phi\subset\mathcal H_+\subset\Phi'.
\tag{2}
\]

For a centered parameter \(\alpha\), assemble the existing lower and upper
theta currents, source roles, reservoir roles, and chiral CAP embedding into
one source-extended profile \(Y_\alpha\).  At a native Xi zero the already
proved seam theorem identifies the lower and upper return traces, so
\(Y_\alpha\) is a single global closed profile rather than two unrelated
half-channel solutions.

The proved analytic theorem is the stronger first branch of the former
dichotomy:

\[
\Xi_{\mathrm{EEP}}(\alpha)=0
\Longrightarrow
u_\alpha\in L^2(\mathbb R),\qquad u_\alpha\ne0.
\tag{3}
\]

This is proved from the explicit theta tails, not postulated as admission.
On the positive end, rewrite the glued lower primitive as the upper tail;
on the negative end, rewrite the upper primitive as the lower tail.  The
already proved exponential-moment integrability of the centered theta
kernel then supplies either square-integrability or, at minimum, polynomial
growth against every Schwartz seminorm.

The proved estimates have the form

\[
|Y_\alpha(x)|
\le C_{\alpha,N}(1+|x|)^N
\tag{4}
\]

for some finite \(N\), together with analogous weak-derivative estimates.
In particular, the stronger integral

\[
\int_{\mathbb R}\|Y_\alpha(x)\|_+^2\,dx<\infty
\tag{5}
\]

holds and the ordinary Hilbert branch is used.  The construction then embeds
\(u_\alpha\) faithfully in the visible/reservoir diagonal of both positive
CAP channels, producing the canonical nonzero state \(\Psi_\alpha\).

For reference, if a later source or gauge observable fails to be \(L^2\),
(4) can still define

\[
\Psi_\alpha(\varphi)
=\int_{\mathbb R}
  \langle Y_\alpha(x),\varphi(x)\rangle_+\,dx,
\qquad \varphi\in\Phi,
\tag{6}
\]

as a tempered positive CAP generalized state.

## 3. Construct the correct positive generator

The operator cannot discard the source and reservoir coordinates before
forming its graph.  The exact three-role calculation already showed why:
the visible gauge has a kernel, and scale transport does not descend through
that quotient by itself.

Use the completed source-extended port profile as the maximal relation
carrier.  Its graph contains

\[
U(Y)=\mathcal L_Kr,
\qquad
V(Y)=-\mathcal L_K(Dr),
\tag{7}
\]

while retaining the source and reservoir coordinates that determine the
otherwise lost representative.

The primitive CAP Green identity must give

\[
\langle V(Y),U(Z)\rangle_+
-\langle U(Y),V(Z)\rangle_+
=\omega(\Gamma_+Y,\Gamma_+Z)
-\omega(\Gamma_-Y,\Gamma_-Z).
\tag{8}
\]

The concrete return maps \(\Gamma_\pm\) are already formalized.  Impose the
fixed chirality seam

\[
\Gamma_+Y=U_{\mathrm{CAP}}\Gamma_-Y.
\tag{9}
\]

Because \(U_{\mathrm{CAP}}\) preserves the boundary Green form, (8) vanishes
on the closed domain.  Maximality of the Lagrangian seam—or equivalently
surjectivity of both imaginary shifts—then proves that the resulting
relation \(\mathfrak R_+\) is self-adjoint.

The present project already has:

- the abstract theorem that (8) and (9) imply symmetry;
- the concrete maps in (9);
- unconditional self-adjointness of the raw logarithmic CAP backbone; and
- the Hermitian finite-dimensional source coupling.

What must still be connected is the full source-extended Green relation,
rather than substituting the raw backbone graph for it.

## 4. Place the canonical mode in the source-extended relation

Since (5) is proved for \(u_\alpha\), the primary target is directly

\[
Y_\alpha\in\operatorname{Dom}(\mathfrak R_+),
\qquad
(\psi_\alpha,-\alpha\psi_\alpha)\in\mathfrak R_+,
\tag{10}
\]

using the existing division-free pencil and the closed seam.

The raw self-adjoint CAP graph cannot simply be used in (10): it discards the
affine theta source.  The exact three-role calculation shows that the
reservoir component closes but the visible and source components remain
adjoint-return ports.  Thus (10) must be proved in the source-extended
relation of Section 3.

Only if a later gauge/source observable has merely (4), extend the closed
relation to the rigged dual.  For a
self-adjoint generator \(G_+\) preserving \(\Phi\), define

\[
\langle G_+^\times\Psi,\varphi\rangle
=\langle\Psi,G_+\varphi\rangle,
\qquad \Psi\in\Phi',\ \varphi\in\Phi.
\tag{11}
\]

For a relation, (11) is expressed using its graph pairing rather than a
single-valued output, but the boundary-triple calculation is unchanged.

Test the primitive theta transport equation against
\(\varphi\in\Phi\).  Integrate by parts.  The bulk terms cancel by the
source/reservoir Green law, the far theta tails vanish against Schwartz
tests, and the finite lower/upper seam cancels because
\(\Xi_{\mathrm{EEP}}(\alpha)=0\).  This yields

\[
G_+^\times\Psi_\alpha=-\alpha\Psi_\alpha.
\tag{12}
\]

Nonvanishing follows from the already proved nonzero division-free gauge:
construct one compactly supported test profile on a region where the gauge
is nonzero and show \(\Psi_\alpha(\varphi)\ne0\).

## 5. The generalized spectral-reality theorem

An ordinary Hilbert eigenvector would permit the familiar inner-product
argument.  A generalized mode cannot be paired with itself, so the correct
argument uses the resolvent.

Suppose

\[
G_+^\times\Psi=-\alpha\Psi,
\qquad \Psi\ne0,
\tag{13}
\]

and \(\operatorname{Im}\alpha\ne0\).  Self-adjointness places
\(-\alpha\) in the resolvent set.  Prove the stronger test-space statement

\[
(G_++\alpha):\Phi\longrightarrow\Phi
\quad\text{is surjective}.
\tag{14}
\]

For the logarithmic CAP operator, (14) follows in Fourier coordinates.  Its
symbol is a real frequency plus a finite Hermitian CAP matrix.  When
\(\operatorname{Im}\alpha\ne0\), the shifted symbol is invertible for every
real frequency, and its inverse and all derivatives have polynomial bounds.
It therefore maps Schwartz profiles to Schwartz profiles.

For arbitrary \(\varphi\in\Phi\), choose \(\chi\in\Phi\) with

\[
\varphi=(G_++\alpha)\chi.
\]

Equation (13) gives

\[
\Psi(\varphi)
=\Psi((G_++\alpha)\chi)
=0.
\]

Hence \(\Psi=0\), contradicting (13).  Therefore

\[
\operatorname{Im}\alpha=0.
\tag{15}
\]

This proof excludes nonreal generalized modes by the independently fixed
positive resolvent.  It does not define the domain by demanding a real
parameter.

## 6. Finish the critical-line reduction

For the centered Euler parameter

\[
\alpha=\tau+i\left(\frac12-\sigma\right),
\]

(15) gives

\[
\sigma=\frac12.
\]

The already proved native/classical Xi comparison and Riemann reduction then
yield Mathlib's `RiemannHypothesis`.

This conclusion is valid only after the construction in Sections 2--5 is
proved.  The theorem is not completed by naming
`HasPositiveLiftsForAllNativeXiZeros`; that name presently records the exact
interface which these constructions must inhabit.

## 7. Lean implementation plan

### Stage A — settle the carrier (complete for the scalar mode)

1. Define the positive CAP Schwartz test carrier `PositiveCAPSchwartz`.
2. Define its continuous anti-dual `PositiveCAPTempered`.
3. Prove the explicit glued Xi-zero profile is measurable and locally
   integrable. **Complete.**
4. Prove the two theta-tail growth estimates. **Complete.**
5. Prove `MemLp 2`, construct its `Lp` class, and prove it nonzero.
   **Complete.**
6. Embed that specific state faithfully in the positive chiral CAP carrier.
   **Complete.**

### Stage B — instantiate the full positive port

7. Instantiate `PositivePortBoundarySystem` with the actual three-role,
   two-chirality theta/CAP profile.
8. Derive its global Green identity from the existing raw, reservoir, and
   Hermitian source identities.
9. Prove the fixed source-return seam is Lagrangian.
10. Prove the resulting source-extended relation is symmetric (self-adjoint
    maximality is optional for the eigenvalue-reality deduction).

### Stage C — generalized eigenmode

11. Integrate the theta transport law against a test profile while retaining
    its affine source-return coordinates.
12. Use the Xi-zero seam theorem to remove the finite boundary term.
13. Use the proved theta-tail convergence to remove the two infinite boundary
    terms.
14. Prove the canonical ordinary-\(L^2\) graph equation.  Nonvanishing is
    already complete.

### Stage D — reality and RH

15. Apply the already proved symmetric-relation reality theorem.
16. Derive the centered critical-line law.
17. Invoke the existing native/classical Xi comparison and final RH
    reduction.

## 8. Non-circular acceptance tests

- \(\Phi\), \(\mathcal H_+\), \(\Phi'\), the boundary maps, and the seam are
  fixed before \(\alpha\).
- The positive Green identity is derived from primitive source/CAP
  coefficients.
- Xi zero is used only to glue the already constructed lower and upper
  currents.
- \(L^2\) membership is proved from theta-tail estimates. **Passed.**
- The generalized eigen-equation is obtained by testing the primitive
  transport law, not stored as a structure field.
- The resolvent theorem is proved for every nonreal parameter before it is
  applied to a Xi zero.
- Reality is the conclusion of the resolvent contradiction.

## 9. Physical picture

The Hat/CAP rules build an infinite, lossless channel.  The lower and upper
theta profiles are currents entering from opposite logarithmic directions.
A Xi zero closes their return seam, but seam closure alone does not say how
much total energy the infinite current stores.

The total scalar energy is now proved finite, so the closed theta current is
an ordinary state in the channel.  What remains is not its existence but the
lossless plumbing law: the affine source that drives the current must be
retained until the input/output Green pairing is formed.  Once that
source-extended relation is proved symmetric and the canonical theta state is
proved to be its edge, a nonreal frequency is impossible by the ordinary
positive inner-product argument.
