# The source-aware CAP system-node proof

> **Execution update (2026-08-06).** The authenticated theta source,
> positive `Q/D` router, finite source-separated theta equation, symmetric
> cutoff completion, and profile-faithful Hat limit are now formalized and
> audited.  The same audit proves that the `Q/D` router preserves its parent
> readout and therefore cannot itself be an arbitrary scalar spectral map on
> a nonzero parent.  See
> `SOURCE_AWARE_CAP_SYSTEM_NODE_EXECUTION_REPORT.md` for the theorem-level
> result and the corrected transfer-function boundary.

## Executive distinction

The earlier work did construct a positive, parameter-independent source
port.  It proved that the affine theta forcing

\[
u'=-i\alpha u+K
\]

can be absorbed by the **reservoir row** of a three-role carrier

\[
(\text{visible},\text{source},\text{reservoir})=(u,K,u).
\]

It also proved that the lower and upper source-return seams agree at a native
Xi zero.  What it did not construct was one closed, same-space positive
spectral relation whose complete output is \(-\alpha\) times its complete
state.  The source coordinate was either left as an open boundary port or
erased before returning to the old diagonal CAP companion.

The new local audit detects exactly that assembly error:

\[
r_1+4r_0=-5iK.
\]

Thus the earlier source port was a necessary component, not the completed
closed operator.

![Why the earlier source port was necessary but not sufficient](figures/source-port-obstruction-and-system-node.png)

## What is already proved

| Component | Formal status | Meaning |
|---|---:|---|
| Native affine theta law | Complete | The visible mode receives the genuine source \(K\). |
| Three-role source carrier | Complete | \(K\) is retained rather than silently discarded. |
| Hermitian off-diagonal source coupling | Complete | Source exchange is lossless in a positive finite fibre. |
| Reservoir-row closure | Complete | The source term is absorbed in the reservoir equation for every \(\alpha\). |
| Bilateral source-return seam | Complete | At a Xi zero, lower and upper open-port returns glue. |
| Profile-faithful Hat synthesis | Complete | The full continuous profile survives every finite Hat insertion. |
| Scale-memory colligation | Complete | Visible/detail energy is redistributed by a fixed incidence-derived isometry. |
| Full diagonal companion assembly | Refuted | The old companion leaves the nonzero bulk witness \(-5iK\). |

The distinction can be stated in one line:

\[
\boxed{\text{open port closure is proved; closed graph admission is not.}}
\]

## Correct mathematical category

The source \(K\) must be treated as **boundary input**, not as an ordinary
eigenvector coordinate.  At finite Hat depth \(n\), use

\[
\mathcal H_n
  =\text{positive profile-faithful Hat/CAP energy space},
\qquad
\mathcal B_n
  =\text{source/return boundary space}.
\]

The intended fixed system node has block form

\[
U_n=
\begin{pmatrix}
A_n&B_n\\
C_n&D_n
\end{pmatrix}:
\mathcal H_n\oplus\mathcal B_n
\longrightarrow
\mathcal H_n\oplus\mathcal B_n,
\]

with

\[
\binom{y_n}{p_n}
=U_n\binom{x_n}{q_n}.
\]

Here:

- \(x_n\) is the internal positive CAP state;
- \(q_n\) is the incoming theta source, canonically \(K\);
- \(y_n\) is the internal generator output;
- \(p_n\) is the returned boundary wave.

Only the internal state obeys the spectral equation

\[
y_n=-\alpha x_n.
\]

The source does not have to satisfy the false equation
\(-\alpha K=0\).  Instead it obeys a fixed boundary scattering law.

## The intended proof

### Theorem 1 — native cross-role Green identity

Use the already authenticated source-incidence injection and its Hilbert
adjoint to prove

\[
\langle A_nx,z\rangle_P-
\langle x,A_nz\rangle_P
=
\langle p_x,q_z\rangle-
\langle q_x,p_z\rangle.
\]

This is the finite CAP analogue of conservation of energy in a pipe with an
open inlet and outlet.  Most of this algebra is already present in the
off-diagonal source-port and cross-role Green modules.

### Theorem 2 — incidence-derived positive colligation

Combine the source port with the already proved visible/detail scale-memory
colligation.  The result must satisfy

\[
U_n^*(P\oplus I)U_n=P\oplus I.
\]

The memory coordinate is not a freely chosen witness.  It must be the
canonical orthogonal Hat detail

\[
d_n=(I-W_nP_n)\,j_n
\]

coming from authenticated refinement and coarsening.  This is the
non-circularity gate: no \(\alpha\), Xi value, zero predicate, or desired
norm defect may occur in the definition of \(U_n\).

### Theorem 3 — canonical theta intertwining

Insert the canonical finite theta/Euler current and prove directly, before
assuming a zero,

\[
y_{\alpha,n}=-\alpha x_{\alpha,n},
\]

and

\[
p_{\alpha,n}-S_nq_{\alpha,n}
=M_n\,\Xi_{\mathrm{EEP}}(\alpha)+t_{\alpha,n}.
\]

The first identity says the bulk source has been completely routed through
the boundary port.  The second says that the only failure of boundary
closure is the intrinsic Xi seam plus an explicit finite-cutoff tail.

The maps \(S_n\) and \(M_n\) must be fixed by CAP incidence and chirality.
They cannot be selected after seeing \(\alpha\) or a zero.

### Theorem 4 — finite positive balance

From Theorems 1–3 derive the one-scale ledger

\[
\|x_{\alpha,n}\|_P^2+\|q_{\alpha,n}\|^2
=
\|y_{\alpha,n}\|_P^2+\|p_{\alpha,n}\|^2.
\]

Equivalently, after substituting the spectral equation, the apparent source
excess is stored in the authenticated boundary/detail port rather than left
as the bulk term \(-5iK\).

### Theorem 5 — refinement compatibility and telescoping

Prove the node commutes with Hat refinement:

\[
(W_n\oplus V_n)U_n
=U_{n+1}(W_n\oplus V_n).
\]

Then internal collar contributions cancel between consecutive scales.  The
only surviving terms are the exterior Xi seam and the two analytic tails.

### Theorem 6 — analytic cutoff completion

Use the already proved theta decay and profile-faithful norm completion to
show

\[
x_{\alpha,n}\to\Psi_\alpha,
\qquad
t_{\alpha,n}\to0.
\]

At a native Xi zero,

\[
\Xi_{\mathrm{EEP}}(\alpha)=0,
\]

so the boundary mismatch also tends to zero.  Closedness then yields

\[
(\Psi_\alpha,-\alpha\Psi_\alpha)
\in\operatorname{graph}(G_+).
\]

### Theorem 7 — spectral conclusion

The canonical state is already proved nonzero.  Symmetry of the fixed
positive graph therefore gives

\[
\alpha\in\mathbb R.
\]

Under the existing centered change of variables, this is

\[
\operatorname{Re}(s)=\tfrac12.
\]

This final implication is already formalized conditionally.  The new work is
Theorems 2–5, especially the incidence-derived boundary map in Theorem 3.

![The source-aware CAP system-node proof](figures/source-aware-cap-system-node-proof.png)

## Physical interpretation

The old diagonal construction put a pump inside the pipe and then evaluated
the pipe as though the pump were absent.  The residual \(-5iK\) is the meter
detecting that continuing injection.

The corrected construction does not attempt to make the pump disappear.
It moves the pump to an authenticated inlet, sends its return wave through a
separate outlet, and stores temporary imbalance in real Hat scale detail.
If the entire junction is lossless, every unit of injected flow is either:

1. present in the internal state;
2. returned through the boundary port; or
3. carried to the next inflation collar as scale memory.

At a Xi zero the two chiral exterior seams agree.  If the incidence-derived
system node is correct, no unmatched source remains and the completed state
lies in the positive symmetric graph.

## Acceptance tests

The construction is accepted only if all of the following hold:

1. `U_n` and the boundary seam are defined before `alpha` and before any zero
   hypothesis.
2. Positive losslessness is proved from the primitive CAP incidence and
   orthogonal visible/detail decomposition.
3. The source `K` remains an explicit port throughout; it is never erased by
   definitional equality.
4. The canonical theta intertwining is a direct finite identity.
5. Xi occurs only as the computed exterior boundary mismatch.
6. Tail convergence uses independent theta estimates.
7. No admission, critical-line, passivity, or RH statement appears among the
   premises of Theorems 1–6.

If these tests pass, the resulting graph-admission theorem is independent.
If the finite intertwining fails, the candidate colligation is refuted before
any RH conclusion is claimed.
