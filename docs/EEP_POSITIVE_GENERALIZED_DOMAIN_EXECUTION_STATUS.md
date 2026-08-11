# Positive generalized-domain execution status

## 2026-08-05 normalized-source correction

The source-extended audit has now advanced beyond the raw carrier described
later in this document.  The positive Green calculation is written in the
normalized coordinate (u=Kr), so the correct source state is not the raw
triple ((u,K,u)).  It is

\[
\left(r,\;1-\frac{K'}K r,\;r\right),
\qquad r=\frac uK.
\]

Lean now proves, without a zero or spectral-admission premise,

\[
u'=-i\alpha u+K
\quad\Longrightarrow\quad
r'=-i\alpha r+
\left(1-\frac{K'}K r\right),
\]

and therefore the authenticated reservoir row satisfies

\[
-ir'+i\left(1-\frac{K'}K r\right)=-\alpha r.
\]

It also proves that this change of coordinate preserves the visible
division-free gauge exactly,

\[
KDu-uDK=-iK^2r',
\]

that the finite source/CAP Green block remains lossless, and that a centered
Xi zero glues both the normalized coordinate and its normalized source across
the two chiral boundary traces.

The implementation is in
`NativeContinuousThetaNormalizedSourceRelation.lean`, with a focused
compilation audit in
`Tests/NativeContinuousThetaNormalizedSourceRelation.lean`.

### 2026-08-05 boundary-port acceptance result

The next boundary audit is now formalized in
`NativeContinuousThetaNormalizedSourceBoundaryAudit.lean`.  It proves that
the normalized coordinate correction does **not** erase the affine source.
At the central scale,

\[
K'(0)=0,
\qquad
s_\alpha(0)=1-\frac{K'(0)}{K(0)}r_\alpha(0)=1.
\]

The source-erased reservoir Green defect is

\[
\mathcal G_{\rm erased}
=\partial_x B
-i\bigl(\bar s_L r_R+\bar r_Ls_R\bigr).
\]

An identity seam does not cancel that distributed term.  Lean gives the
explicit closed-seam witness with identical traces

\[
(r_L,s_L)=(r_R,s_R)=(1,1),
\]

for which the source cross-flux is nonzero.  Retaining the adjoint source row
cancels it exactly, as the earlier Hermitian source-connection calculation
requires.

This invalidates the sentence in the previous execution plan that the source
could simply be "treated as a boundary port" after normalization.  Trace
closure and Green cancellation are distinct.  The remaining valid choices
are now narrower:

1. retain a homogeneous source companion in the positive carrier and prove
   the canonical theta state satisfies its companion equation; or
2. derive an additional oriented CAP cancellation law for the distributed
   source cross-flux from primitive incidence.

Neither condition follows merely from equality of the lower and upper
source traces.  Installing either as an admission premise would reproduce
the missing spectral theorem rather than prove it.

This correction removes a genuine coordinate mismatch in the earlier
source-witness proposal.  It does **not** yet finish the global positive
relation.  The remaining construction must treat the normalized source as a
boundary port while completing the visible-gauge/reservoir Green ledger.  If
it is instead promoted to a third ordinary Hilbert eigen-coordinate, the
extra source-companion equation reappears and is not implied by primitive
theta transport.

The detailed proposed construction of the remaining lift and the resolvent
proof of spectral reality is in
[`EEP_XI_ZERO_POSITIVE_SPECTRAL_LIFT_INTENDED_PROOF.md`](EEP_XI_ZERO_POSITIVE_SPECTRAL_LIFT_INTENDED_PROOF.md).

## Result

The positive-domain plan has now been separated into two independently
checked halves.

First, Lean has a parameter-independent positive spectral relation

\[
\mathfrak R_+
=\operatorname{graph}(\overline{-i\partial_x+S_{\mathrm{CAP}}})
\]

and proves that it is self-adjoint.  Consequently,

\[
(\psi,-\alpha\psi)\in\mathfrak R_+,
\qquad \psi\ne0
\quad\Longrightarrow\quad
\operatorname{Im}\alpha=0.
\]

Second, Lean has concrete lower and upper Hat/CAP source-return traces whose
closed seam is fixed before any spectral parameter is chosen.  It proves

\[
\Xi_{\mathrm{EEP}}(\alpha)=0
\quad\Longrightarrow\quad
Y_\alpha\in\mathcal D_{\mathrm{seam}}
\]

at every logarithmic cut.

Third, the analytic carrier question has been settled for the scalar closed
theta mode.  Lean derives two-sided exponential decay from the centered-theta
tails and proves

\[
\Xi_{\mathrm{EEP}}(\alpha)=0
\quad\Longrightarrow\quad
u_\alpha\in L^2(\mathbb R),\qquad u_\alpha\ne0.
\]

The mode is embedded faithfully into the positive chiral CAP Hilbert carrier,
giving a canonical state \(\Psi_\alpha\).  This removes both the earlier
ordinary/rigged carrier fork for this state and the ambiguity in an
existential lift that could have been witnessed by an unrelated eigenvector.

The downstream reduction is complete: if every native Xi zero supplies a
nonzero edge of the fixed positive relation, then every centered parameter
is real and Mathlib's exact `RiemannHypothesis` follows.

## The exact remaining theorem

The unproved statement is the cross-carrier lift

\[
\Xi_{\mathrm{EEP}}(\alpha)=0
\Longrightarrow
\exists\psi\ne0,
(\psi,-\alpha\psi)\in\mathfrak R_+.
\tag{LIFT}
\]

The older existential spelling is named
`HasPositiveLiftsForAllNativeXiZeros`.  The stronger and now preferred
spelling is `HasCanonicalPositiveAdmissionsForAllNativeXiZeros`; it requires
the graph edge to use the actual nonzero \(L^2\) theta state.  Neither is an
axiom and neither is asserted by the root module.  Their files prove only
consequences of explicitly supplied proofs.

`LIFT` must not be confused with either of the following already proved
facts:

1. the explicit lower and upper profiles satisfy the pointwise generalized
   theta equation for every complex parameter; or
2. a native Xi zero closes their source-return seam.

The first fact also has explicit nonreal examples.  The second is a boundary
condition, not yet a Hilbert-graph membership theorem.

## Formal artifacts

- `NativePositivePortLinearRelation.lean`: abstract positive closed ports,
  Green cancellation, symmetric relations, and spectral reality.
- `NativeContinuousThetaPositivePortBoundaryMaps.lean`: concrete fixed
  source-return traces and Xi-zero seam closure.
- `NativeContinuousThetaPositiveSpectralRelation.lean`: the unconditional
  self-adjoint CAP graph and its real-parameter theorem.
- `NativeContinuousThetaXiZeroPositiveLift.lean`: exact `LIFT` interface and
  the completed implication to RH.
- `NativeContinuousThetaXiZeroL2Mode.lean`: unconditional two-sided decay,
  square-integrability, and nonvanishing of the closed Xi-zero mode.
- `NativeContinuousThetaXiZeroCanonicalCarrier.lean`: faithful embedding of
  that particular mode into the positive chiral CAP carrier and the canonical
  admission-to-RH reduction.
- `NativeContinuousThetaXiZeroSourceCarrier.lean`: full affine source witness,
  fixed seam membership, and exact source-erasure comparison with the
  canonical completed state.
- `NativeContinuousThetaPositiveDomainAudit.lean`: theorem and axiom audit.

## Verification

Both the focused audit and the complete project build pass:

```text
lake build EEPRH.Tests.NativeContinuousThetaXiZeroSourceCarrierAudit
Build completed successfully (3964 jobs).

lake build EEPRH
Build completed successfully (4285 jobs).
```

The exported theorems depend only on Mathlib's ordinary foundational axioms
`propext`, `Classical.choice`, and `Quot.sound`; no project-specific RH or
admission axiom appears.

## Next mathematically valid implementation step

The remaining step is no longer carrier construction or a tail estimate.  It
is to construct the **source-extended positive relation** whose input is the
canonical \(L^2\) theta state and whose output retains the affine theta-source
return.  The existing raw graph is not that relation: it drops the source
return, and the exact three-role calculation proves that its visible/source
rows do not vanish even though its reservoir row closes.

The required construction must therefore prove, without inserting a
spectral-admission premise:

1. a parameter-independent linear profile domain retaining visible, source,
   reservoir, and both chiral CAP channels;
2. the integrated source/reservoir Green identity on that domain;
3. cancellation under the already fixed source-return seam; and
4. the canonical edge
   \((\Psi_\alpha,-\alpha\Psi_\alpha)\) at every native Xi zero.

The first three items make the relation symmetric; the fourth connects the
Euler--theta construction to it.  Their combination yields the already
formalized RH reduction.  At present item 4 is not derived from the primitive
source/CAP identities, so the project does not yet contain an unconditional
proof of RH.

## 2026-08-05 normalized-source and homogeneous-carrier acceptance result

The source-extended repair has now been tested in both of its minimal forms.

First, set `r = u / K`.  The primitive affine theta equation becomes

\[
r'=-i\alpha r+s,
\qquad
s=1-\frac{K'}K r.
\]

Lean proves that the authenticated reservoir row then has the exact
homogeneous output

\[
-ir'+is=-\alpha r.
\]

This fixes the earlier coordinate mismatch without changing the visible
division-free gauge.  It also proves that lower and upper normalized traces
glue at every native centered-Xi zero.

Second, the source cannot simply be erased at that glued seam.  At the central
scale `s(0) = 1`, and the identical trace `(r,s) = (1,1)` retains nonzero
source cross-flux.  Therefore equality of the two boundary traces is not the
same assertion as cancellation of the source term in the Green identity.

The smallest homogeneous alternative retains `s` as a second state
coordinate.  Its first row is automatic; its second row is exactly

\[
-is'-ir=-\alpha s.
\tag{SC}
\]

The formal finite-jet audit then constructs an explicit counterexample:

\[
K=1,\quad K'=K''=0,\quad \alpha=0,\quad
u=u'=1,\quad r''=0.
\]

This jet satisfies the primitive affine transport and the normalized visible
CAP pencil, but its source-companion residual is `-i ≠ 0`.  Consequently
those already-proved laws do not entail (SC).  A valid completion must derive
an additional authenticated source-companion/cancellation law; it cannot be
obtained merely by reclassifying the existing affine source as an endpoint or
by adjoining it as an ordinary homogeneous coordinate.

The checked artifacts are:

- `NativeContinuousThetaNormalizedSourceRelation.lean`;
- `NativeContinuousThetaNormalizedSourceBoundaryAudit.lean`;
- `NativeContinuousThetaHomogeneousSourceCarrierAudit.lean`;
- their corresponding test modules.

This is an acceptance result, not an RH assumption: it records exactly which
part of the proposed source-extended relation follows from the current
primitive rules and gives a concrete witness showing which part does not.

## 2026-08-05 oriented cancellation and quotient acceptance result

The remaining chiral-cancellation proposal has now been separated into two
exact statements in
`NativeContinuousThetaOrientedSourceQuotientAudit.lean`.

First, the two Hat/CAP copies do repair the one-sided Green calculation.  If
the lower and upper normalized traces agree, their **oriented** source flux is

\[
  \mathcal X_-(r_-,s_-)-\mathcal X_+(r_+,s_+)=0.
\]

This is true even at the central unit-source trace, where each individual
flux is nonzero.  Thus the earlier single-copy audit did not disprove chiral
Green cancellation; it only proved that an identity seam must be interpreted
with the opposite boundary orientations.

The result has also been lifted from the isolated cross term to the full
source-erased first-order Green defect.  Lean proves that any pair of closed
lower/upper jets obeys the pure oriented boundary identity, and that the
actual normalized lower and upper theta jets meet those closure conditions
pointwise at every centered-Xi zero.  This supplies the finite chiral Green
relation without asking the normalized source to satisfy the false
source-companion eigen-equation.

That repair has a precise limitation.  On a duplicated closed pair, both the
oriented Green defect and its oriented boundary derivative vanish for
**arbitrary** jets.  Lean supplies an explicit duplicated transport jet at
the nonreal parameter `alpha = i` with the same zero oriented ledger.  The
lower-minus-upper identity is therefore a genuine incidence cancellation,
but it is not a positive spectral constraint: on the closed diagonal it has
discarded the same bulk information it was meant to control.

Second, the most direct quotient implementation of that intuition fails for
the already authenticated three-role connection.  Let `e_v`, `e_s`, and
`e_r` denote its visible, source, and reservoir basis vectors.  Lean proves

\[
  A e_s=i e_r,
  \qquad
  A e_r=i\frac d2 e_v-i e_s,
\]

and hence

\[
  A^2 e_s=-\frac d2 e_v+e_s.
\]

For every nonzero primitive pair derivative `d`, the invariant submodule
generated by `e_s` is therefore the entire three-role fibre.  Its quotient is
subsingleton and the visible arithmetic basis maps to zero.  Consequently
one may use the lower-minus-upper orientation in the **boundary Green form**,
but one may not quotient the source orbit of the current operator: that would
erase the Euler--Mellin signal along with the neutral source.

This sharpens the next valid construction.  A successful source-extended
positive relation must retain the full three-role state and implement the
oriented cancellation in its boundary form, or introduce a genuinely new
reducing source representation.  The current source direction is not such a
reducing subspace.  This conclusion is derived without a zero-location,
admission, critical-line, or RH premise.

## 2026-08-06 nondegenerate positive-boundary acceptance result

![Nondegenerate chiral boundary repair](assets/eep_nondegenerate_chiral_boundary_repair-v2.png)

The next proposed repair has now been implemented and tested in
`NativeContinuousThetaNondegenerateChiralBoundaryRelation.lean`.

The successful half is exact.  Move the source coordinate out of the
positive energy readout while retaining it as an input to the visible and
reservoir generator rows.  For a diagonal three-role jet satisfying the
genuine affine theta law

\[
u'=-i\alpha u+K,
\]

the two retained energy coordinates satisfy

\[
G_E(u,K,u)=-\alpha\,(u,0,u).
\]

Lean proves this first for an arbitrary jet, then for both explicit theta
completions, and finally for the canonical closed energy carrier at every
centered-Xi zero.  Thus the pointwise graph equation does not require a
source-companion spectral equation.

The Green half fails for the existing oriented source seam.  Positive CAP
energy adds the lower and upper bulk defects, whereas the old chiral seam
subtracts equal source traces.  The formal unit witness is the duplicated
full source state

\[
Y_- = Y_+ = (1,1,1),\qquad Y'_-=Y'_+=0.
\]

For this legal finite jet, Lean proves

\[
\mathfrak G_{+}(Y,Y)\ne0,
\qquad
\mathcal X_-(Y,Y)-\mathcal X_+(Y,Y)=0.
\]

It follows that there is no universal Green identity equating this positive
bulk defect with the existing lower-minus-upper source flux.  This is stronger
than a failed simplification: the project now contains an explicit theorem
negating that proposed identity for all jets.

The two earlier alternatives are therefore exhaustive for the currently
authenticated connection:

1. retain the source coordinate in the positive bulk, which restores the
   exact Green identity but requires the independently false/unproved
   source-companion eigen-equation for the canonical theta profile; or
2. erase the source from the positive bulk and cancel it by the old oriented
   seam, which preserves the canonical graph equation but fails the positive
   Green identity by the unit witness above.

The next admissible object must therefore be genuinely additional primitive
data: a nondegenerate cross-role boundary port whose Green form equals the
positive source cross-term, together with an independently authenticated
Hat/CAP incidence derivation.  Defining that port directly from the desired
bulk defect would be tautological, and declaring its closedness at Xi zeros
would insert the missing spectral-selection theorem.  No RH conclusion is
obtained from the present acceptance result.

## 2026-08-06 cross-role boundary-port execution result

![Cross-role boundary-port roadmap](assets/eep-cross-role-boundary-port-plan-v1.png)

The nondegenerate cross-role port requested by the preceding audit is now an
explicit Lean construction in
`NativeContinuousThetaCrossRoleBoundaryPort.lean`.

For a three-role fibre `Y = (v, κ, r)`, Lean extracts the source trace `κ`
and the cross-role momentum `m = v + r`.  The already authenticated source
incidences inject `iκ` into the visible and reservoir rows.  A finite
coordinate calculation proves that their contribution to the positive CAP
Green defect is exactly

\[
-i\left(\langle\kappa,m\rangle_P+
         \langle m,\kappa\rangle_P\right),
\qquad
P=\begin{pmatrix}3&2\\2&3\end{pmatrix}.
\]

The full Green defect therefore splits into its source-free part plus this
cross-role boundary form.  The duplicated unit-source witness, which defeated
the old oriented seam, is balanced exactly and nontrivially by the new port.
The same form is proved to equal a fixed skew multiple of incoming-minus-
outgoing positive CAP power.

The authenticated chirality involution swaps the lower and upper CAP
channels.  Lean proves that this swap preserves the positive pairing and that
its scattering graph is isotropic for the new boundary form.  Thus the finite
Green repair and its positive scattering interpretation both pass.

The canonical theta gate fails for this direct swap.  On a closed bilateral
state with common visible amplitude `u`, swap-scattering membership is
equivalent to `u = 0`.  The centered theta mode is not the zero function.
Consequently Lean proves:

\[
\Xi_{\mathrm{EEP}}(\alpha)=0
\Longrightarrow
\exists x,\quad
Y_\alpha(x)\text{ is seam-closed but }
Y_\alpha(x)\notin\mathcal D_{\mathrm{swap}}.
\]

This localizes the remaining boundary more sharply.  The missing datum is no
longer a Green form or a positive port; those have been constructed.  It is a
different authenticated positive-metric boundary colligation whose action on
the canonical theta trace factors through the Xi seam.  No such colligation
is supplied by the current primitive lower/upper swap, and defining one from
the desired Xi residual would insert the spectral-selection theorem rather
than derive it.  Hence this execution does not prove RH.
