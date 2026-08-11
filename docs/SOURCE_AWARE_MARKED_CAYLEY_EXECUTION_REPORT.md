# Source-aware marked Hat/CAP transfer: execution report

## Executive result

The approved full-state transfer construction is complete and verified in
Lean.

The implementation does **not** reduce the Hat/CAP state to a scalar.  Its
carrier retains the full continuous theta profile, authenticated Hat
occurrence data, visible/detail split, source memory, and the genuine
two-sided inflation hierarchy.  The scalar Cayley coordinate is only the
phase by which a proposed scale mode transforms.

The main finite theorem is

\[
U\Psi_N-\lambda\Psi_N
=
\iota_{-1}(U_0v)-
\lambda\,\iota_N(v_N).
\]

Every interior marked Hat collar cancels exactly.  The residual consists of
only the incoming and outgoing cutoff collars.

## What was constructed

### 1. A positive local source-memory Hilbert port

The authenticated stationary-\(H\) source occurrence is normalized by its
proved incidence weight.  This gives an isometric source-to-detail map.  The
fixed local colligation is a genuine complex unitary on

\[
\mathcal H_{\mathrm{local}}
=
\mathcal H_{\mathrm{visible}}
\oplus
\mathcal H_{\mathrm{memory}}.
\]

It routes a normalized source-memory input to the corresponding visible
authenticated detail without losing profile information.

### 2. A complete source-aware hierarchy unitary

The local unitary was combined with the true two-sided Hat hierarchy shift:

\[
(U\Psi)(h)
=
U_0\bigl(\Psi(\operatorname{unshift}(h))\bigr).
\]

Lean proves that this map is invertible and norm preserving on the complete
\(\ell^2\) hierarchy carrier.

### 3. The inverse-Cayley graph relation

The parameter-independent graph relation is

\[
(U-I)y=i(U+I)x.
\]

For a proposed centered spectral parameter \(\alpha\), setting
\(y=-\alpha x\) is equivalent to

\[
(\alpha+i)Ux=(\alpha-i)x.
\]

Lean proves that any nonzero exact edge of this relation forces
\(\operatorname{Im}(\alpha)=0\).  This is the full-carrier spectral-reality
theorem.

### 4. Isometric marked-orbit synthesis

For every integer scale \(n\), a complete copy of the local source-aware
port is inserted at the authenticated hierarchy state
\(\operatorname{markedScaleHierarchy}(n)\).  Distinct scales are proved
orthogonal.  Their Hilbert sum embeds isometrically into the full hierarchy
carrier.

The scale unitary obeys

\[
U\,\iota_n(v)=\iota_{n-1}(U_0v).
\]

This is the exact scale-detail intertwiner that the earlier scalar-readout
route lacked.

### 5. Coherent finite Cayley packets

Starting with a full local state \(v_0\), define

\[
v_{n+1}=\lambda U_0v_n,
\qquad
\Psi_N=\sum_{n=0}^{N}\iota_n(v_n).
\]

Lean proves

\[
U_0v_{n+1}=\lambda v_n
\]

and then proves the two-endpoint residual formula above by structural
induction.  No zero hypothesis, critical-line premise, or admission
predicate occurs in this construction.

### 6. Canonical theta-source instantiation

The arbitrary base state was then replaced with the actual finite centered
theta source cutoff, inserted through the normalized authenticated Hat
source-memory channel.  Thus the finite transfer theorem now applies to the
project's canonical theta source rather than to a freely selected witness.

For

\[
\lambda(\alpha)=\frac{\alpha-i}{\alpha+i},
\]

the division-free Cayley equation holds in every interior collar.  When
\(\alpha\) is real, Lean additionally proves
\(|\lambda(\alpha)|=1\), so every local coefficient has exactly the same
full-state norm.

## The one-collar audit

The execution also formally rejects a tempting but incorrect shortcut.  A
pure source-memory inlet at one collar is routed to a pure visible-detail
outlet.  Because those are orthogonal roles, the one-collar state cannot be
an eigenmode for any finite \(\alpha\).  A completed mode must be coherent
over the marked scale orbit.

This is why the new construction is not merely a repetition of the earlier
source-aware node.  The node is the local valve; the marked packet is the
flow through the whole pipe.

## Exact endpoint-energy theorem

The two exposed collars have now been computed in the positive Hilbert
norm.  For a nonzero base state and a unit-modulus phase, Lean proves

\[
\|\Psi_{N+1}\|^2=(N+1)\|v\|^2,
\qquad
\|R_N\|^2=2\|v\|^2,
\]

and hence

\[
\frac{\|R_N\|^2}{\|\Psi_{N+1}\|^2}
=\frac{2}{N+1}\longrightarrow0.
\]

The converse is also proved.  Because the hierarchy transport is unitary,
the reverse triangle inequality gives

\[
|1-|\lambda||
\leq
\frac{\|U\Psi_{N+1}-\lambda\Psi_{N+1}\|}
     {\|\Psi_{N+1}\|}.
\]

Therefore, for every nonzero complete local carrier,

\[
\boxed{
\text{relative endpoint leakage tends to zero}
\iff |\lambda|=1.
}
\]

For the inverse-Cayley phase

\[
\lambda(\alpha)=\frac{\alpha-i}{\alpha+i},
\]

this becomes

\[
\boxed{
\text{marked endpoint admission for }\alpha
\iff \operatorname{Im}(\alpha)=0.
}
\]

Using the already constructed nonzero canonical theta carrier at every
native Xi zero, Lean finally proves

\[
\boxed{
\text{universal native-Xi marked endpoint admission}
\iff
\text{the native critical-line law}.
}
\]

This equivalence is a dependency result.  It prevents the cutoff theorem
from being mistaken for an independent derivation of endpoint admission.

## Scientific boundary after execution

The operator-packaging, scalar-collapse, local-source-routing, and finite
endpoint-energy problems are resolved.  The remaining RH-strength statement
is now exactly the independent arithmetic-to-geometric admission theorem:

> For every canonical Euler/Xi zero, the two endpoint collars of the
> normalized coherent marked packet disappear, cancel under the intrinsic
> chiral completion, or become negligible relative to the packet norm.

The finite Hat bulk cannot prove that by itself: the bulk theorem says that
all *internal* seams cancel and displays the two external seams explicitly.
For real \(\alpha\), unit-modulus transport gives the standard generalized
bilateral scale mode.  For nonreal \(\alpha\), the Cayley phase has nonunit
modulus and one direction amplifies.  The new iff theorem proves formally
that deriving canonical endpoint admission at every Xi zero has exactly the
strength of the critical-line conclusion.  It cannot be inserted as a
definition or inferred from ordinary cutoff convergence without an
additional independent intertwining theorem.

Accordingly, this execution is a substantial positive construction and a
sharper boundary, but it is not an unconditional RH proof.

## Formal artifacts

- `NativeProfileFaithfulHatThetaScaleMemoryUnitary.lean`
- `NativeProfileFaithfulHatThetaSourceMemoryHilbert.lean`
- `NativeProfileFaithfulHatThetaSourceAwareBoundaryRelation.lean`
- `NativeProfileFaithfulHatThetaSourceAwareScaleUnitary.lean`
- `NativeProfileFaithfulHatThetaSourceAwareCayleyRelation.lean`
- `NativeProfileFaithfulHatThetaSourceAwareAdmissionAudit.lean`
- `NativeProfileFaithfulHatThetaSourceAwareMarkedSynthesis.lean`
- `NativeProfileFaithfulHatThetaSourceAwareMarkedCayleyPackets.lean`
- `NativeProfileFaithfulHatThetaSourceAwareCanonicalTransfer.lean`
- `NativeProfileFaithfulHatThetaSourceAwareEndpointEnergy.lean`
- `NativeProfileFaithfulHatThetaSourceAwareEndpointAdmission.lean`
- `Tests/NativeProfileFaithfulHatThetaSourceAwareTransferAudit.lean`
- `Tests/NativeProfileFaithfulHatThetaSourceAwareEndpointAdmissionAudit.lean`

The complete project build and the new focused audit pass.  The dependency
audit reports only Lean's standard classical/quotient axioms:
`propext`, `Classical.choice`, and `Quot.sound`.  The project root builds
successfully.
