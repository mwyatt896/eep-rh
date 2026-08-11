# Draft full-Hodge Hat/CAP repair plan

**Status:** review draft only; not approved and not merged into the canonical
physical-collared Green plan  
**Date:** 9 August 2026  
**Purpose:** replace the rejected one-row source Gram with a genuinely
positive interior-to-boundary construction on the existing fused EEP carrier

![The full-Hodge Hat/CAP repair](visuals/physical_collared_green_plan/23_full_hodge_dtn_repair_draft.png)

## 1. The exact result of the last execution

The existing carrier is not being replaced.  It already keeps the required
data inseparable:

\[
\text{arithmetic roles}
+\text{collared Hat geometry}
+\text{directed physical incidence and chirality}
+\text{AP/H}^{1}\text{ topology}
+\text{coherent refinement address}.
\]

The first source-aware block used the fixed conservation row

\[
  \text{child}+\text{source}-\text{parent}.
\]

This row is correct, parameter independent, and lossless.  The canonical
current lies in its kernel, so its Gram residual is exactly zero.  Its mixed
child/source boundary response, however, is the generally nonzero corrected
Fold flux `D`.  Therefore this row cannot be the desired positive
Dirichlet-to-Neumann operator.

Lean now proves that directly postulating one fixed positive response mapping
every canonical Xi-zero child trace to its Fold normal is equivalent to the
native critical-line law.  The repair must consequently derive positivity
from a larger primitive interior energy before any zero is inspected.

## 2. The proposed repair in one sentence

Keep the corrected fused carrier and construct its **full covariant physical
Hat differential**.  The existing radial Fold energy is one summand.  The
collar/chiral, AP/topological, and source-role directions form a transverse
summand whose positive energy is derived by finite Green--Stokes and becomes
the corrected boundary flux after the Xi boundary and hierarchy tails close.

The target finite identity is

\[
\boxed{
D_N(J_s)
=Q_{\perp,N}(J_s)
+B_{\Xi,N}(J_s)
+\Phi_{N+1}(J_s)-\Phi_N(J_s),
}
\]

where

\[
Q_{\perp,N}(J)=\|\nabla_{\perp,N}J\|^2\ge 0
\]

is constructed without `s`, a Xi-zero premise, or a critical-line premise;
`B_{Xi,N}` is proved to factor through the actual native-Xi exterior trace;
and the final difference is an independently controlled hierarchy tail.

At a completed native-Xi zero,

\[
B_{\Xi,N}\longrightarrow0,
\qquad
\Phi_{N+1}-\Phi_N\longrightarrow0,
\]

so

\[
D(J_s)=\|\nabla_\perp J_s\|^2\ge0.
\]

The existing reflection argument then supplies the opposite inequality and
the already compiled terminal suffix yields `RiemannHypothesis`.

## 3. What changes and what does not

| Item | Rejected source block | Proposed full-Hodge repair |
|---|---|---|
| Carrier | Correct fused carrier | Same carrier; no redesign |
| Local object | One conservation row | Full collared Hat differential |
| Energy | Norm of a residual that vanishes | Norm of interior transverse gradients |
| Scale direction | Present | Reused as the radial summand |
| Collar/chirality | Only routed | Contributes to the metric energy |
| AP/H¹ topology | Not present in the Gram row | Retained as named harmonic/topological ports |
| Theta source | Makes the row close | Enters the interior equation and boundary trace |
| Boundary response | Compared after construction | Derived by Green--Stokes from the same differential |
| Positivity | Too rigid: `0=D` | Intended conclusion: `D=Q_perp+boundary+tail` |

## 4. Construction waves

### H0 — Freeze the existing carrier and theorem interfaces

Do not construct another EEP carrier.  Reuse:

- `CanonicalEulerTileCarrier` and its normalized all-depth source;
- the authenticated physical phase-5 seam and its refinement address;
- the role/scale-coloured AP chain and the physical crosswalk;
- the corrected same-current Fold tangent, collar, source, and return ports;
- the existing positive radial hierarchy energy;
- the completed theta/Mellin/Xi identities and tail theorems; and
- the reflection-to-RH suffix.

Add one compilation checkpoint importing these precise interfaces.  It must
not import a terminal admission predicate as data.

**Acceptance test:** every new object is a projection or operator on this
carrier; none accepts independently supplied arithmetic amplitudes,
geometric patches, or AP coordinates.

### H1 — Define the finite full covariant Hat differential

For a finite collared physical patch at depth `N`, define

\[
\nabla_N J=
\bigl(
\nabla_{\mathrm{scale},N}J,
\nabla_{\mathrm{collar/chiral},N}J,
\nabla_{\mathrm{AP},N}J,
\nabla_{\mathrm{source},N}J
\bigr).
\]

Requirements:

1. `nabla_scale` is definitionally or theorem-level equal to the compiled
   Fold finite difference.
2. `nabla_collar/chiral` uses the authenticated opposite orientations of
   physical collared Hat seams.
3. `nabla_AP` retains exact chains and named H¹ cycles instead of quotienting
   them away.
4. `nabla_source` uses the already authenticated role-labelled theta source
   incidence.
5. All weights come from fixed physical incidence, PF/QECC mass, and collar
   orientation.  No coefficient may depend on `sigma`, `tau`, `nativeXiEEP`,
   or a desired defect.

Suggested Lean interface:

```lean
def fusedPhysicalCovariantDerivative
    (depth : ℕ) :
    FusedFiniteCurrent depth →ₗ[ℝ] FusedFiniteGradient depth
```

### H2 — Construct and certify the positive local metric

Define a fixed block metric `W_N` and the finite energy

\[
E_N(J)=\langle\nabla_NJ,W_N\nabla_NJ\rangle.
\]

Prove from the finite matrices:

- `W_N` is positive semidefinite;
- refinement is isometric or energy-compatible;
- the radial orthogonal projection recovers the existing `Q_rad`;
- the complement
  `Q_perp = E_N - Q_rad` is a sum of squares, not a declared difference;
- `Q_perp` is nonnegative; and
- `Q_perp` is not identically zero on the legal finite carrier.

This is the first decisive kill gate.  If primitive physical incidence does
not admit such a nontrivial positive complement, stop and record the finite
counterexample.  Do not move the desired sign into a definition.

### H3 — Prove the canonical finite interior equation

Construct the canonical finite Euler/theta current by projection from the
same fused carrier.  Prove one local commuting identity showing that its
prime, Archimedean, pole, collar, boundary, chirality, and AP components
satisfy the full interior equation.

The proof may use the already compiled Fold chain rule, theta-source
identity, physical seam crosswalk, and AP refinement square.  It may not use
a Xi-zero premise.

**Required distinction:** conservation of the source row remains true, but
the new transverse gradient must not collapse to that zero residual.

### H4 — Derive the finite Hodge--Green identity

Polarize the local energy and prove finite summation by parts.  Internal
physical seams must cancel by opposite orientation.  Named AP/H¹ cycles must
either cancel as exact internal chains or remain as explicit topological
boundary ports.

For the canonical current, identify the remaining terms with:

- the existing corrected Fold boundary quantity `D_N`;
- a boundary term `B_Xi,N` that factors through the same carrier's native-Xi
  trace; and
- the already defined hierarchy storage difference.

The theorem must be valid for every parameter before any zero is assumed.
The Xi term may depend on the parameter through the evaluated canonical
current, but the operator and local metric may not.

### H5 — Prove refinement covariance and pass to completion

Prove:

1. the finite differentials commute with authenticated refinement;
2. the finite energies telescope across nested collars;
3. internal AP and physical seams cancel coherently;
4. the completed current is the inverse-limit current already constructed;
5. the existing theta/Mellin analytic tails discharge the two exposed ends;
   and
6. the finite Xi boundary factor converges to `nativeXiEEP` times its proved
   bounded witness.

This wave should reuse the existing analytic completion rather than rebuild
Gamma, Mellin, Xi, or the continuous scale Hilbert space.

### H6 — Close the zero argument and reflection

Only here assume

```lean
hzero : nativeXiEEP sigma tau = 0
```

Deduce

\[
D(J_s)=Q_\perp(J_s)\ge0,
\]

then reuse the compiled equivalence between nonnegative corrected Green flux
and the forward half-plane inequality.  Apply chiral/reflection symmetry for
the reverse inequality, conclude `sigma = 1/2`, obtain
`NativeXiCriticalLineLaw`, and finally invoke the existing Mathlib bridge.

The intended final theorem must have no extra premise:

```lean
theorem eep_riemannHypothesis : RiemannHypothesis := by
  ...
```

### H7 — Run the adversarial audit before declaring completion

The terminal theorem is accepted only if all of the following pass:

1. **Parameter independence:** the differential and metric are fixed before
   `sigma` and `tau` are supplied.
2. **No zero smuggling:** the finite Green theorem does not use `hzero`.
3. **Same-current typing:** arithmetic, physical, AP, and analytic traces all
   descend from the same fused carrier inhabitant.
4. **No scalar collapse:** the proof retains the full multichannel and H¹
   state until the final boundary evaluation.
5. **Nontrivial positivity:** `Q_perp` is an actual sum of squares and is not
   the zero residual of the rejected block.
6. **Topology census:** every nonexact AP/H¹ direction is retained or appears
   as an explicit boundary port.
7. **Reflected-pair test:** the earlier `(0,0)` versus `(1,0)` countermodel is
   absorbed by a nonzero Xi boundary term away from zeros; it must not falsely
   prove global positivity of `D` for arbitrary parameters.
8. **Quantifier order:** no operator is chosen after inspecting a zero.
9. **No equivalent premise:** no `Has...Admission`, source-dominance,
   critical-line, or RH-equivalent field occurs in the proof dependencies.
10. **Axiom audit:** the closed theorem has only the accepted Mathlib
    foundation footprint and no project axiom or `sorry`.

## 5. Earliest finite experiments

Before implementing the completion layer, perform three small symbolic
experiments on the compiled physical collar:

1. **Matrix census:** assemble the scale, collar/chiral, AP, and source rows
   and compute the exact local Gram matrix.
2. **Schur test:** eliminate interior variables and compare the resulting
   boundary form coefficient-by-coefficient with the corrected finite `D_N`
   plus the Xi and tail ports.
3. **Kernel test:** classify the Gram kernel.  It may contain exact internal
   chains and gauge directions, but it must not contain every canonical
   transverse current.

These tests determine whether the physical incidence already supplies the
needed metric relation.  They are deliberately finite and symbolic; no
million-state frontier is required.

## 6. Confidence and branch points

This is the strongest non-circular continuation currently supported by the
compiled project because it attacks the exact failure of the one-row block:
the absence of a nontrivial positive interior complement.

The highest-risk step is H2--H4.  Existing Hat/CAP incidence may or may not
force a positive transverse metric with the required boundary factorization.
The plan is therefore a research plan, not a promise that RH will result.

If the local matrix fails the PSD or Schur tests, the failure will identify
one precise missing authenticated physical coefficient or show that this
route cannot work with the present primitive rules.  The fallback is not to
insert that coefficient from `D`; it is to derive it from a richer physical
collaring/QECC incidence theorem or abandon this operator route.

## 7. Approval boundary

Until this draft is approved:

- do not modify
  `EEP_UNCONDITIONAL_RH_PHYSICAL_COLLARED_GREEN_PLAN.md`;
- do not create the H1--H6 Lean modules; and
- treat the accompanying image as a planning illustration, not evidence that
  Panels 4--7 have been proved.
