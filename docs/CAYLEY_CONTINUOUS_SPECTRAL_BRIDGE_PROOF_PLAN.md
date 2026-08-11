# Cayley continuous spectral bridge: intended proof

## Executive statement

The first profile-faithful `Q/D` system node is a correct, positive,
lossless source router.  It cannot also be the Euler spectral generator:
its coarsening map fixes the parent readout,

\[
P(Wp+d_K)=p,
\]

whereas identifying the same output with `c Wp` would force `p=cp`.
For a nonzero parent, this permits only `c=1`.

The repair is not another parameter-dependent local junction.  It is a fixed
lossless feedback system in which:

* the proved `Q/D` node performs local source/detail routing;
* the continuous Hat hierarchy supplies a bilateral scale delay;
* the already proved self-adjoint logarithmic-scale operator `G` supplies
  the continuous generator;
* the spectral parameter appears only as a Cayley boundary phase.

The target implication is

\[
G\Psi_\alpha=-\alpha\Psi_\alpha
\quad\Longleftrightarrow\quad
U_C\Phi_\alpha=z(\alpha)\Phi_\alpha,
\]

where `U_C` is fixed and unitary, and

\[
z(\alpha)=\frac{\alpha-i}{\alpha+i}.
\]

The bridge is to be constructed without a Xi-zero, reality, critical-line,
admission, or RH premise.  A Xi zero is used only afterward to identify the
completed theta current that is fed to the fixed relation.

![From the lossless Hat router to the continuous spectral bridge](figures/cayley-continuous-spectral-bridge-plan.png)

## 1. What has already been proved

| Object | Status | Formal source |
|---|---|---|
| Profile-faithful Hat refinement `W`, coarsening `P`, and detail split | proved | `NativeProfileFaithfulHatThetaScaleMemoryColligation.lean` |
| Fixed positive `Q/D` colligation and exact energy conservation | proved | `NativeProfileFaithfulHatThetaScaleMemoryColligation.lean` |
| Authenticated theta source occurrence and source-aware node | proved | `NativeProfileFaithfulHatThetaSourceSystemNode.lean` |
| Parent-readout no-go for direct spectral scaling | proved | `thetaSourceSystemNodeOutput_visible_ne_scaled_refinement` |
| Parameter-independent source-separated finite differential identity | proved | `NativeProfileFaithfulHatThetaFiniteIntertwining.lean` |
| Symmetric-cutoff `L²` completion and Hat-lifted convergence | proved | `NativeProfileFaithfulHatThetaCutoffCompletion.lean` |
| Positive continuous CAP Hilbert carrier | proved | existing continuous theta/CAP carrier files |
| Self-adjoint closure of the unbounded logarithmic-scale operator `G` | proved | `NativeContinuousThetaCAPEssentialSelfAdjoint.lean` |
| Fixed positive spectral relation `Graph(G)` and reality of admitted nonzero eigenvalues | proved | `NativeContinuousThetaPositiveSpectralRelation.lean` |
| Nonzero canonical theta state at a Xi zero | proved | `NativeContinuousThetaXiZeroCanonicalCarrier.lean` |

The unproved part is the cross-operator identity that makes the completed
source-separated theta current an edge of the independently constructed
graph of `G`.

## 2. Physical picture

The `Q/D` node is a lossless valve.  It can redirect source energy from a
detail port into child occurrences, but a pressure gauge placed after
coarsening reads the same parent flow.  Asking that valve alone to multiply
the parent by an arbitrary `-alpha` is therefore physically inconsistent.

The spectral response belongs to the whole closed channel:

1. the local valve routes the source;
2. the hierarchy carries it through logarithmic scale;
3. the boundary feeds it back;
4. a standing phase is selected only after a complete circuit.

This is the same distinction as between one passive pipe junction and the
resonant frequency of an entire lossless pipe network.  No individual valve
contains the frequency.  The frequency is an eigenparameter of the fixed
network.

## 3. The exact Cayley theorem

Let `H` be the positive continuous CAP Hilbert space and let `G` be the
already constructed self-adjoint logarithmic-scale operator.  On `Dom(G)`,
define the two boundary ports

\[
J_-\psi=(G-iI)\psi,
\qquad
J_+\psi=(G+iI)\psi.
\]

### Lemma 3.1: equal port energy

For every `psi` in `Dom(G)`, symmetry of `G` gives

\[
\|J_-\psi\|^2
=\|G\psi\|^2+\|\psi\|^2
=\|J_+\psi\|^2.
\]

The mixed terms cancel because `inner (G psi) psi` is real.

### Lemma 3.2: the fixed unitary Cayley relation

Self-adjointness makes `G-iI` and `G+iI` surjective.  Hence the rule

\[
U_C(J_-\psi)=J_+\psi
\]

defines one parameter-independent unitary `U_C : H -> H`.  Equivalently,

\[
U_C=(G+iI)(G-iI)^{-1}.
\]

This unitary is not a new assumption: it is a construction from the
unconditional self-adjoint operator already present in the formalization.

### Lemma 3.3: division-free spectral conversion

For any complex `alpha` and nonzero `psi` in `Dom(G)`,

\[
G\psi=-\alpha\psi
\]

is equivalent to

\[
(\alpha+i)J_+\psi=(\alpha-i)J_-\psi.
\]

When `alpha != -i`, this is equivalently

\[
J_+\psi=z(\alpha)J_-\psi,
\qquad
z(\alpha)=\frac{\alpha-i}{\alpha+i}.
\]

The division-free equation is the primary formal statement, so no exceptional
denominator is hidden.

If `G` is self-adjoint and `psi` is nonzero, then `alpha` is real.  In Cayley
coordinates the same fact appears as

\[
|z(\alpha)|=1 \quad\Longleftrightarrow\quad \operatorname{Im}(\alpha)=0.
\]

Because the project uses

\[
s=\frac12+i\alpha,
\]

real `alpha` is exactly `Re(s)=1/2`.

## 4. The geometry-derived fixed feedback colligation

The abstract Cayley unitary is not yet enough.  The geometry-specific bridge
must show that its action is realized by the same Hat/CAP currents already
constructed.

Define a parameter-independent carrier

\[
\mathcal K
=H_{\rm visible}\oplus H_{\rm detail}\oplus H_{\rm memory}
\oplus H_{\rm boundary}.
\]

Construct a fixed colligation

\[
\mathcal U_{\rm Hat}=
\begin{bmatrix}
A&B\\ C&D
\end{bmatrix}
\]

from only:

* the proved `Q/D` source router;
* authenticated source and collar occurrences;
* the profile-faithful Hat refinement/coarsening maps;
* bilateral logarithmic-scale translation;
* chiral boundary orientation and recovery.

No block may contain `alpha`, `Xi`, a zero predicate, or an admission
predicate.

For a boundary phase `z`, close the memory loop by the equation

\[
m=z(Am+Bu).
\]

The resulting boundary transfer function is operator-valued:

\[
\Theta(z)=D+zC(I-zA)^{-1}B.
\]

The theorem to prove is not that the local `Q/D` node equals `G`, and it is
not the ill-typed assertion that the `z`-dependent function `Theta(z)` equals
one fixed operator for every `z`.  Instead construct a parameter-independent
unitary identification `V` between the completed geometric port sector and
the Cayley port space and prove the operator intertwining

\[
V\,\mathcal U_{\rm Hat}=U_C\,V.
\]

The scalar `z(alpha)` then appears only in the eigenphase or boundary-kernel
condition

\[
\mathcal U_{\rm Hat}\Phi_\alpha=z(\alpha)\Phi_\alpha,
\qquad \Phi_\alpha\ne0.
\]

Equivalently, a nonzero vector lies in the kernel of the appropriate
operator-valued boundary relation.  The full role, chirality, occurrence,
and hierarchy coordinates remain in `Phi_alpha`; they are not compressed to
the scalar `z(alpha)`.

At the finite level this must be derived as a cellular identity from the
same occurrence/refinement rules.  The global statement then follows by
telescoping and completion.

## 5. The finite commuting identity

For the symmetric cutoff `n`, construct an actual finite, multichannel
Hat/CAP graph edge

\[
(\psi_n,g_n)
\]

from the primitive source, Fold, detail, collar, and boundary currents,
together with a geometric port state `Phi_n`.  They must satisfy the two
finite intertwining relations

\[
V_n\Phi_n-J_{-,n}\psi_n=f_n,
\]

and

\[
V_n\mathcal U_{\rm Hat,n}\Phi_n-J_{+,n}\psi_n=e_n,
\]

where `e_n` and `f_n` are supported only on the two outer cutoff collars.

Independently, the already proved source-separated theta equation supplies

\[
(\alpha+i)J_{+,n}\psi_n-
(\alpha-i)J_{-,n}\psi_n=r_n.
\]

The local incidence proof must identify every interior contribution in
opposite-oriented pairs.  Therefore only outer collars remain, and the
theta tail estimates must prove

\[
\|e_n\|\to0,
\qquad
\|f_n\|\to0,
\qquad
\|r_n\|\to0.
\]

This is the decisive new finite theorem.  It is the exact place where the
source router, continuous scale delay, and boundary feedback are assembled.

## 6. Completion and graph admission

At a centered Xi zero, the existing cutoff theorem already proves

\[
\psi_n\longrightarrow\Psi_\alpha,
\qquad
g_n\longrightarrow-\alpha\Psi_\alpha.
\]

The new finite commuting theorem additionally makes every approximating pair
an edge of the fixed geometric graph, up to the vanishing boundary residual.
Closedness of the self-adjoint graph then gives

\[
(\Psi_\alpha,-\alpha\Psi_\alpha)\in\operatorname{Graph}(G).
\]

The canonical state is already proved nonzero.  Symmetry therefore yields

\[
\operatorname{Im}(\alpha)=0.
\]

Uncentering gives `Re(s)=1/2`; the existing reduction then concludes RH.

## 7. Lean construction plan

### File A: `NativeContinuousThetaCAPCayleyBridge.lean`

1. define `cayleyInputPort` and `cayleyOutputPort`;
2. prove the equal-port-energy identity;
3. construct the fixed unitary Cayley map from the proved imaginary-shift
   surjectivity;
4. prove the division-free eigen/phase equivalence;
5. prove the unit-circle/reality equivalence.

### File B: `NativeProfileFaithfulHatThetaFeedbackColligation.lean`

1. define the four-role feedback carrier;
2. embed the existing `Q/D` router as the local source block;
3. add the bilateral hierarchy delay and authenticated boundary maps;
4. prove the full block is fixed, positive, and lossless;
5. define its transfer relation without dividing by a potentially singular
   operator.

### File C: `NativeProfileFaithfulHatThetaFiniteCayleyIntertwining.lean`

1. construct finite cutoff port states from primitive theta/CAP currents;
2. prove the one-cell commuting identity;
3. telescope it through refinement;
4. identify the remainder with the two outer collars;
5. prove the residual norms tend to zero.

### File D: `NativeProfileFaithfulHatThetaCompletedCayleyAdmission.lean`

1. combine the existing cutoff convergence with the new port residual limit;
2. pass to the closed graph;
3. prove canonical graph admission at every native Xi zero;
4. invoke the existing self-adjoint spectral-reality theorem;
5. invoke the existing `riemannHypothesis_of_canonicalPositiveAdmissions`.

## 8. Non-circular acceptance tests

The bridge is accepted only if all of the following hold.

1. `G`, `U_C`, and the Hat feedback blocks are independent of `alpha`.
2. No bridge theorem assumes a Xi zero, the critical-line law, graph
   admission, parameter reality, or RH.
3. The local finite identity is proved from authenticated incidence,
   refinement, orientation, and source coefficients.
4. The only use of a Xi zero is to close the external Xi seam and identify
   the canonical completed theta state.
5. Residual convergence is proved analytically from the already established
   theta tails, not declared as a field of a structure.
6. The final theorem has no project-specific admission hypothesis.
7. A nonreal synthetic control must fail either the unit-circle boundary
   relation or membership in the positive self-adjoint graph.

## 9. Exact present boundary

The Cayley construction from the already self-adjoint `G` should be routine.
The load-bearing research theorem is the geometry-derived full-carrier
intertwining

\[
V\,\mathcal U_{\rm Hat}=U_C\,V
\]

on the completed canonical CAP sector, proved through the finite commuting
identity and vanishing outer-collar residuals.  That theorem is not currently
proved.  It is exactly the bridge that must be established before the
existing conditional graph-admission-to-RH chain becomes unconditional.
