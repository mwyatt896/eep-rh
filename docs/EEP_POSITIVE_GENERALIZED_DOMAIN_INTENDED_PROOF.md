# Intended proof of the positive Hat/CAP generalized spectral domain

![Proof roadmap](figures/eep-positive-domain-proof-roadmap-v2.png)

![Physical intuition](figures/eep-positive-domain-physical-intuition-v2.png)

## 1. Executive statement

The completed formalization already proves two facts that must be kept
separate:

1. for every complex \(\alpha\), the lower and upper theta profiles solve the
   visible division-free equation
   \[
   \mathcal L_K(Du)+\alpha\mathcal L_K(u)=0;
   \]
2. at a centered Xi zero, the two profiles additionally glue across the
   bilateral Hat/CAP seam.

The first fact is local and therefore also holds at the explicitly nonreal
parameter \(\alpha=i\).  The second is global.  The remaining construction
must turn that global seam into the boundary condition of one positive
self-adjoint **linear relation**.

The word “relation” is essential.  The gauge

\[
\mathcal L_Ku=KDu-uDK
\]

has a nontrivial kernel, and the scale generator does not automatically
preserve that kernel.  Consequently \(\mathcal L_K(Du)\) is not a
well-defined ordinary operator of \(\mathcal L_Ku\) alone.  The already
constructed source and reservoir roles are precisely the extra port data
needed to retain that missing information.

## 2. What is already complete

| Ingredient | Status | Role in the final proof |
|---|---|---|
| Positive chiral CAP metric | Complete | Positive Hilbert energy |
| Logarithmic-scale `L²` carrier | Complete | Completed analytic state space |
| Self-adjoint raw CAP transport backbone | Complete | Functional-analytic foundation |
| Primitive theta kernel and both chiral modes | Complete | Explicit Euler–theta state |
| Affine theta differential law | Complete | Reservoir equation |
| Division-free gauge equation | Complete | Visible generalized eigen-equation |
| Gauge visibility/nonvanishing | Complete | Rules out the zero observable |
| Hermitian source coupling | Complete | Cancels the raw gauge bulk defect |
| Bilateral return seam | Complete | Boundary trace of the open port |
| Xi zero implies seam closure | Complete | Global gluing condition |
| Natural full-vector residual calculation | Complete | Shows why an ordinary vector equation is wrong |
| Abstract positive closed-port relation | Complete | Green-preserving seams give a symmetric relation |
| Concrete parameter-independent source-return traces | Complete | Defines the fixed bilateral seam before choosing a spectral parameter |
| Fixed positive self-adjoint CAP spectral relation | Complete | The graph of the proved self-adjoint logarithmic-scale CAP operator |
| Spectral reality inside that relation | Complete | Every nonzero edge with parameter \(\alpha\) has \(\operatorname{Im}\alpha=0\) |
| Xi-zero source-seam membership | Complete | Every native Xi zero closes the concrete fixed source-return seam |
| Xi-zero lift into the fixed positive spectral relation | **Not constructed** | The remaining cross-carrier theorem |

The self-adjoint theorem concerns the raw operator
\(-i\partial_x+S_{\mathrm{CAP}}\) on coefficient profiles.  The generalized
theta equation concerns the source-extended pair
\((\mathcal L_Ku,-\mathcal L_KDu)\).  A theorem intertwining these two
objects has not yet been proved.  That is why the prior self-adjointness
result cannot simply be cited to make the generalized parameter real.

The implementation now makes this distinction formal.  It proves both

\[
\Xi_{\mathrm{EEP}}(\alpha)=0
\Longrightarrow
Y_\alpha\in\mathcal D_{\mathrm{seam}}
\]

and

\[
(\psi,-\alpha\psi)\in\mathfrak R_+,
\quad \psi\ne0
\Longrightarrow
\operatorname{Im}\alpha=0.
\]

What is not proved is the middle arrow

\[
Y_\alpha\in\mathcal D_{\mathrm{seam}}
\Longrightarrow
\exists\psi\ne0,
(\psi,-\alpha\psi)\in\mathfrak R_+.
\tag{A}
\]

Statement (A) is the exact positive spectral lift.  It cannot be replaced by
pointwise seam closure or by the bare generalized differential equation:
both of those statements also hold for locally valid modes outside the
positive Hilbert graph.

## 3. The parameter-independent maximal port domain

Let \(K\) be the positive centered theta kernel and \(D=-i\partial_x\).
Use two chiral copies of the three-role profile

\[
Y_\chi=(r_\chi,\kappa_\chi,\rho_\chi),
\qquad \chi\in\{-,+\}.
\]

Define \(\mathcal D_{\max}\) before choosing \(\alpha\).  A profile belongs
to it when:

- all six channels are locally absolutely continuous;
- the carrier and generator observables have finite positive CAP energy;
- the coefficient \(p'(x)\) is the primitive theta-pair coefficient already
  derived from Hat/CAP incidence;
- the fixed orientation and role typing are respected; and
- the endpoint/return traces exist.

No zero, critical line, passivity claim, or spectral parameter occurs in
this definition.

## 4. Define the source-extended linear relation

For \(Y\in\mathcal D_{\max}\), let

\[
U(Y)=\mathcal L_K r
\]

be the visible gauge observable and let

\[
V(Y)=-\mathcal L_K(Dr)
\]

be its scale image.  The source and reservoir coordinates are retained in
\(Y\); they are not projected away before forming the graph.

Define

\[
\mathfrak R_{\max}
=\{(U(Y),V(Y)):Y\in\mathcal D_{\max}\}.
\tag{1}
\]

This is allowed to be multivalued.  If two profiles have the same visible
gauge but different hidden source data, both graph edges remain visible to
the relation.  This avoids the already-proved false step of forcing the
scale generator through the quotient by \(\ker\mathcal L_K\).

In Lean, (1) should be a complex submodule of
\(\mathcal H_+\times\mathcal H_+\), not initially a `LinearPMap`.

## 5. Construct the boundary maps

The two nonzero rows in the exact three-role residual are not failed bulk
equations.  They are the conjugate boundary ports.  Package them as

\[
\Gamma_0Y=\text{visible return},
\qquad
\Gamma_1Y=\text{source return}.
\tag{2}
\]

The already proved source connection specifies these maps pointwise.  The
bilateral source-seam theorem proves that their lower–upper difference is a
fixed image of the Mellin seam.

Thus, for the explicit theta profiles,

\[
\Xi_{\mathrm{EEP}}(\alpha)=0
\quad\Longrightarrow\quad
(\Gamma_0Y_+,\Gamma_1Y_+)
=U_{\mathrm{CAP}}(\Gamma_0Y_-,\Gamma_1Y_-),
\tag{3}
\]

where \(U_{\mathrm{CAP}}\) is the parameter-independent chirality reversal.

## 6. Prove the integrated Green identity

The target finite-interval theorem is

\[
\begin{aligned}
&\langle V(Y),U(Z)\rangle_{[-R,R]}
-\langle U(Y),V(Z)\rangle_{[-R,R]}\\
&\qquad=
\omega(\Gamma_RY,\Gamma_RZ)
-\omega(\Gamma_{-R}Y,\Gamma_{-R}Z),
\end{aligned}
\tag{4}
\]

with

\[
\omega((a,b),(c,d))=\langle b,c\rangle-\langle a,d\rangle.
\]

The proof must be obtained by summing the existing primitive identities:

1. the raw normalized gauge Green calculation;
2. cancellation of its \(V'\)-bulk term by the dynamic pair reservoir;
3. Hermitian cancellation of the off-diagonal source connection;
4. positive chiral CAP lifting; and
5. ordinary integration by parts on \([-R,R]\).

Equation (4) is the decisive arithmetic–geometry tie.  It says that every
failure of symmetry is an exposed Hat/CAP boundary current—there is no
unaccounted interior energy creation.

## 7. Impose the closed Hat/CAP boundary condition

Define the positive domain by the fixed seam rule

\[
\mathcal D_+
=\left\{Y\in\mathcal D_{\max}:
(\Gamma_0Y_+,\Gamma_1Y_+)
=U_{\mathrm{CAP}}(\Gamma_0Y_-,\Gamma_1Y_-)
\right\}.
\tag{5}
\]

This is a rule on arbitrary profiles, not a statement about Xi or
\(\alpha\).  Prove that \(U_{\mathrm{CAP}}\) is unitary for the positive CAP
metric.  Substitution of (5) into (4) then cancels the two boundary forms and
proves symmetry of

\[
\mathfrak R_+
=\{(U(Y),V(Y)):Y\in\mathcal D_+\}.
\]

Next prove maximality.  There are two acceptable routes:

- show the seam trace subspace is Lagrangian for \(\omega\); or
- solve both imaginary-shift equations
  \((\mathfrak R_+\pm i)Y=F\) and prove their ranges are all of
  \(\mathcal H_+\).

Either result yields

\[
\mathfrak R_+^*=\mathfrak R_+.
\tag{6}
\]

This is the positive-domain theorem.  It is derived from Green transport and
CAP gluing, rather than from a desired restriction on \(\alpha\).

## 8. Admit the explicit Xi-zero mode

Only now fix \(\alpha\) and assume
\(\Xi_{\mathrm{EEP}}(\alpha)=0\).  Use

\[
Y_-=(r_-,K,r_-),
\qquad
Y_+=(r_+,K,r_+).
\tag{7}
\]

The existing theorems already provide:

- the reservoir differential equation;
- equality of the lower and upper return traces; and
- nonzero division-free gauge.

The remaining membership estimates are:

\[
U(Y),V(Y)\in\mathcal H_+,
\tag{8}
\]

obtained by rewriting each far-field primitive as the opposite theta tail at
a zero and applying the proved theta decay.  Equations (3), (7), and (8)
give \(Y\in\mathcal D_+\).

The division-free pencil then gives the graph edge

\[
\bigl(U(Y),-\alpha U(Y)\bigr)\in\mathfrak R_+,
\qquad U(Y)\ne0.
\tag{9}
\]

Notice why the bare \(\alpha=i\) example does not contradict this step: it
supplies a local lower mode, but no Xi-zero premise supplies its bilateral
seam membership in \(\mathcal D_+\).

## 9. Spectral reality

For a self-adjoint relation, (9) gives

\[
-\alpha\lVert U(Y)\rVert^2
=\langle V(Y),U(Y)\rangle
=\langle U(Y),V(Y)\rangle
=-\overline\alpha\lVert U(Y)\rVert^2.
\]

Since \(U(Y)\ne0\),

\[
\alpha=\overline\alpha.
\tag{10}
\]

Writing

\[
\alpha=\tau+i\left(\frac12-\sigma\right)
\]

turns (10) into \(\sigma=1/2\).  The already formalized Xi comparison and
Riemann reduction would then finish the RH implication.

## 10. Lean implementation status

1. `NativePositivePortLinearRelation.lean` — complete.
   It defines an abstract positive port, its fixed seam domain, its graph
   relation, the Green-cancellation proof of symmetry, and the
   spectral-reality lemma for nonzero edges.
2. `NativeContinuousThetaPositivePortBoundaryMaps.lean` — complete.
   It defines the concrete lower/upper source-return maps and proves that a
   centered Xi zero places the explicit bilateral source state in the fixed
   seam domain.
3. `NativeContinuousThetaPositiveSpectralRelation.lean` — complete.
   It packages the already proved self-adjoint logarithmic-scale CAP
   operator as a fixed self-adjoint relation and proves spectral reality.
4. `NativeContinuousThetaXiZeroPositiveLift.lean` — downstream reduction
   complete, construction incomplete.
   It gives a precise type to (A), proves that every such lift has real
   centered parameter, and proves that lifts for all native Xi zeros imply
   Mathlib's exact `RiemannHypothesis`.
5. `NativeContinuousThetaPositiveDomainAudit.lean` — complete.
   It checks the exported theorem signatures and confirms that they use only
   Mathlib's ordinary foundational axioms (`propext`, `Classical.choice`, and
   `Quot.sound`), with no project-specific admission axiom.

The remaining implementation target is not another conditional wrapper.  It
is a concrete construction of `PositiveThetaSpectralLift alpha` from the
explicit bilateral theta/CAP source profile at a native Xi zero.  Such a
construction must establish finite positive energy, membership in the
closed operator domain, the graph equation, and nonvanishing in the same
carrier.

## 11. Non-circular acceptance tests

- The carrier, relation, and seam domain are fixed before \(\alpha\).
- The local Green identity is derived from primitive Hat/CAP coefficients.
- The source/reservoir channel cancels the known bulk defect explicitly.
- Xi-zero is used only to place the explicit arithmetic profile in the
  already-defined bilateral seam.
- Finite energy is proved from theta tails, not included in an admission
  field.
- Self-adjointness is proved by maximality or imaginary-shift surjectivity.
- The reality of \(\alpha\) occurs only after the nonzero eigen-edge is in
  the self-adjoint relation.

## 12. Physical intuition

A local differential equation is like the rule governing a small eddy.  It
does not decide whether that eddy belongs to a globally closed river.  The
positive Hat/CAP domain is the full channel:

- the positive metric measures actual stored flow energy;
- the source and reservoir account for energy temporarily hidden from the
  visible current;
- the two chiral completions are opposite banks of the same channel; and
- the CAP seam rule says the outgoing boundary of one bank is exactly the
  incoming boundary of the other.

The nonreal bare mode is a locally valid flow with no demonstrated closed
global channel.  A Xi zero supplies the missing seam closure.  If the closed
channel is then proved self-adjoint and the current has finite positive
energy, it cannot amplify or decay exponentially under logarithmic scale;
its admitted scale frequency must be real.
