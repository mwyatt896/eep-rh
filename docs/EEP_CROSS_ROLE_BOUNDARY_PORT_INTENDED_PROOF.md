# Intended proof of the nondegenerate cross-role Hat/CAP boundary port

![Cross-role boundary-port roadmap](assets/eep-cross-role-boundary-port-plan-v1.png)

## Execution result — 2026-08-06

The finite port proposed below has now been constructed and proved in Lean.
The result separates the repair into a successful Green-form component and a
failed canonical-gluing component.

The following statements are unconditional consequences of the existing
three-role Hat/CAP source connection:

1. the source-incidence part of the positive bulk Green defect is exactly the
   cross-role form pairing the source `κ` with `m = v + r`;
2. the full positive defect splits as the source-free defect plus this new
   boundary form;
3. the duplicated unit-source witness is balanced by the new port and the
   port value is nonzero;
4. the port has an exact incoming-minus-outgoing positive scattering
   decomposition;
5. the authenticated lower/upper channel swap preserves the positive CAP
   metric; and
6. its scattering graph is isotropic for the new Green form.

The canonical admission gate does **not** pass for this primitive swap.  On
a closed bilateral state with common visible amplitude `u`, the swap boundary
equation is equivalent to

\[
u=0.
\]

The canonical theta mode is not the zero function.  Hence, for every
centered-Xi zero, Lean proves that there is a cut at which the canonical
bilateral theta state is geometrically seam-closed but does not belong to the
swap scattering domain.

This is not a failure of the cross-role port.  It proves that the direct
chirality swap is too restrictive to be the arithmetic boundary colligation.
Any continuation must derive a different fixed positive-metric scattering
map from additional authenticated incidence data (or enlarge the primitive
role carrier).  Declaring a map whose residual vanishes exactly at Xi zeros
would merely insert the missing spectral-selection theorem.

## 1. Why another boundary port is needed

The current construction has already proved two exact but incompatible
partial statements.

1. Erasing the source from the positive energy coordinate preserves the
   canonical theta graph equation
   \[
   G_EY_\alpha=-\alpha E Y_\alpha.
   \]
2. The existing lower-minus-upper source seam cancels on a closed chiral
   pair.

What fails is their proposed Green identity.  Positive CAP energy adds the
two chiral bulk defects, whereas the old seam subtracts the two equal source
fluxes.  The duplicated unit-source witness therefore has

\[
\mathfrak G_+(Y,Y)\ne0,
\qquad
\mathcal X_-(Y,Y)-\mathcal X_+(Y,Y)=0.
\]

The repair must expose the missing positive cross-role flux rather than ask
the old oriented scalar seam to carry it.

## 2. Primitive finite carrier

At one CAP collar let

\[
Y=(v,\kappa,r),
\]

where `v` is the visible Euler channel, `κ` is the theta-source channel, and
`r` is the recovery/reservoir channel.  The two chiral copies are coefficient
vectors over the positive CAP matrix

\[
P=\begin{pmatrix}3&2\\2&3\end{pmatrix}>0.
\]

The positive energy state keeps

\[
E(Y)=(v,r).
\]

The authenticated source connection injects `iκ` into the visible and
reservoir rows.  Consequently its source contribution to the positive Green
defect pairs `κ` with the **cross-role sum**

\[
m(Y)=v+r.
\]

This suggests the port trace

\[
\Gamma_\times Y=(\kappa,m(Y)).
\tag{1}
\]

Equation (1) is not defined from a desired norm defect.  Both entries are
existing primitive role coordinates, and the two incidences
`κ → v` and `κ → r` are the rows already present in the source connection.

## 3. The finite cross-role Green identity

Equip the port with the skew-Hermitian form

\[
\omega_\times((\kappa,m),(\lambda,n))
=-i\bigl(\langle\kappa,n\rangle_P
          +\langle m,\lambda\rangle_P\bigr),
\tag{2}
\]

with the sign adjusted only to Lean's inner-product convention.

The first theorem to prove is

\[
\begin{aligned}
&\langle G_EY,EZ\rangle_P
-\langle EY,G_EZ\rangle_P\\
&\qquad=
\mathsf{ordinaryBoundary}(Y,Z)
+\omega_\times(\Gamma_\times Y,\Gamma_\times Z).
\end{aligned}
\tag{3}
\]

The proof of (3) is a finite expansion of the authenticated incidence rows:

1. the source-free differential and reservoir terms give the already proved
   ordinary CAP boundary form;
2. the `κ → v` incidence gives the `κ-v` cross-pairing;
3. the `κ → r` incidence gives the `κ-r` cross-pairing;
4. their sum is exactly (2).

The duplicated unit source must now produce the same nonzero value on both
sides of (3).  This is the first acceptance test.  If it does not, the port
is rejected before any Xi zero is mentioned.

## 4. Incoming and outgoing port variables

Use the Cayley/scattering coordinates

\[
a(Y)=\frac{\kappa+m(Y)}{\sqrt2},
\qquad
b(Y)=\frac{\kappa-m(Y)}{\sqrt2}.
\tag{4}
\]

After the finite identity is proved, (2) becomes a difference of positive
port powers,

\[
\omega_\times(\Gamma_\times Y,\Gamma_\times Y)
=c_i\bigl(\|a(Y)\|_P^2-\|b(Y)\|_P^2\bigr),
\tag{5}
\]

where `c_i` is the fixed imaginary unit/sign dictated by the chosen Green
convention.  This is the nondegeneracy that the old signed seam lacked:
nonzero cross-role work cannot disappear merely because the lower and upper
source values agree.

## 5. Derive the fixed chiral scattering law

Let `Cχ` be the already authenticated chirality involution on the two CAP
channels.  The target boundary rule is

\[
b(Y)=U_\chi a(Y),
\tag{6}
\]

where `Uχ` is built only from:

- `Cχ`;
- the CAP positive metric `P`;
- the fixed visible/source/reservoir incidence signs; and
- the lower/upper outward orientations.

Before any analytic completion, Lean must prove

\[
U_\chi^* P U_\chi=P.
\tag{7}
\]

Equations (5)--(7) imply zero exterior port power and hence symmetry of the
closed relation.  Neither `α`, `Xi`, a zero predicate, nor a desired
passivity inequality may occur in the definitions of `Γ×` or `Uχ`.

The finite matrix feasibility problem is the decisive near-term gate.  The
same `Uχ` must satisfy all of the following:

1. `P`-unitarity;
2. compatibility with the primitive Hat/CAP incidence rows;
3. preservation of the visible/recovery channel;
4. cancellation of the affine source return by orientation; and
5. nondegeneracy on the duplicated unit-source witness.

If no such matrix exists, this precise repair is impossible on the present
three-role carrier and another primitive role is necessary.

## 6. Canonical theta seam calculation

Assuming the finite gate passes, substitute the explicit bilateral theta
profile `Yα` into (4) and prove the **trace factorization**

\[
b(Y_\alpha)-U_\chi a(Y_\alpha)
=M_x(\alpha)\,\Xi_{\mathrm{EEP}}(\alpha),
\tag{8}
\]

where `Mx(α)` is constructed explicitly from the free phase and fixed CAP
incidence.  Equation (8) must be obtained from:

- the lower/upper theta primitive decomposition;
- the proved Mellin/Xi identity;
- equality of the primitive theta source in the two chiral channels; and
- the fixed incidence action of `Uχ`.

It may not be postulated as a field of a boundary structure.  At a Xi zero,
(8) then gives (6) without assuming that `α` is real.

The explicit nonreal local control `α=i` must fail (6) whenever it is not a
Xi zero.  This checks that the boundary rule is not another universally
closed, spectrally empty seam.

## 7. Refinement and analytic completion

Once the one-collar identity is established:

1. prove `Γ×`, `a`, `b`, and `Uχ` commute with Hat/CAP refinement;
2. sum (3) over a finite hierarchy, canceling internal port pairs;
3. pass to the inverse/direct-limit completed EEP carrier;
4. prove the trace maps are closed and the scattering graph (6) is
   maximal isotropic; and
5. conclude that the resulting positive linear relation is self-adjoint.

This step uses the already completed CAP telescoping, theta-tail convergence,
and positive Hilbert carrier.  It must not reintroduce a freely selected
completion fibre.

## 8. Final implication if every gate passes

For every centered Xi zero `α`, equation (8) places a nonzero canonical theta
edge in the fixed positive self-adjoint relation.  Spectral reality gives

\[
\operatorname{Im}(\alpha)=0.
\]

Under the existing centered change of variables
`s = 1/2 + iα`, this yields

\[
\operatorname{Re}(s)=\frac12.
\]

Reflection supplies the paired formulation and the existing Mathlib bridge
then yields `RiemannHypothesis`.

This last chain is already formal conditionally.  The new work is exactly
(1)--(8), especially the simultaneous matrix feasibility and theta-trace
factorization.  Until those are derived from primitive incidence, this is an
intended proof, not a completed RH proof.

## 9. Lean execution order and acceptance ledger

| Gate | Required theorem | Acceptance condition |
|---|---|---|
| 1 | `positiveBulkGreenDefect_eq_sourceFree_add_crossRole` | **Passed**; finite algebra, no `α` or `Xi` |
| 2 | `two_mul_crossRoleBoundaryGreenForm_eq_scattering` | **Passed**; unit witness also balances |
| 3 | `crossRoleChiralSwap_preserves_positivePairing` | **Passed** for authenticated chirality swap |
| 4 | `crossRoleBoundaryGreenForm_eq_zero_of_mem_chiralSwap` | **Passed**; the finite swap graph is isotropic |
| 5 | canonical theta trace under the primitive swap | **Failed exactly**: membership iff the common visible mode is zero |
| 6 | canonical theta membership at a Xi zero | **Refuted** for the primitive swap at some cut |
| 7 | completed self-adjoint relation | Not promoted because Gate 5 fails |
| 8 | `eep_riemannHypothesis` | Not obtained |

The checked implementation is
`EEPRH/AnalyticEEP/NativeContinuousThetaCrossRoleBoundaryPort.lean`, with
axiom audit in
`EEPRH/Tests/NativeContinuousThetaCrossRoleBoundaryPort.lean`.
