# Duhamel physical Stokes closure: low-level execution plan

**Status:** historical execution plan whose proposed two-term closing theorem
has now been formally rejected.  The zero-free finite carrier, fixed physical
incidence operator, and positive one-cell Green identity were successfully
constructed.  Lean then proved that, at any native-Xi zero, the proposed
two-term closure would erase the affine theta source and is impossible.  The
authoritative continuation is the source-aware three-term law and execution
result in `EEP_DUHAMEL_PHYSICAL_STOKES_EXECUTION_RESULT.md`.

> **Do not try to construct**
> `HasCanonicalXiZeroDuhamelPhysicalStokesClosure`.  The theorem
> `not_duhamelPhysicalStokesClosure_of_nativeXiZero` is the formal firewall.
> The corrected finite law is
> `return trace + positive Duhamel bulk + endpoint collar = root/source trace`.

## 1. Exact target

The current compiled endpoint is

```lean
def HasCanonicalXiZeroDuhamelPhysicalStokesClosure : Prop :=
  ∀ (sigma tau : ℝ), ∀ hzero : nativeXiEEP sigma tau = 0,
    Tendsto
      (fun n => canonicalFusedThetaDuhamelPhysicalStokesResidual n hzero)
      atTop (nhds 0)
```

where the residual is

\[
\mathcal R_n=
  \mathcal G_{\mathrm{physical}}
  -\bigl(\mathcal E^{\mathrm{Duhamel}}_n+
          \mathcal E^{\mathrm{endpoint}}_n\bigr).
\]

The project already proves

\[
\mathcal E^{\mathrm{Duhamel}}_n\ge 0,
\qquad
\mathcal E^{\mathrm{endpoint}}_n\longrightarrow 0,
\]

and proves that `Tendsto R_n 0` implies forward passivity, reflection, the
native critical-line law, and Mathlib's `RiemannHypothesis`.

The remaining job is not to assume `R_n → 0`.  It is to produce `R_n` as the
outer boundary of a finite, fixed, physical collared-Hat Green--Stokes
calculation and then prove that outer boundary vanishes under completion.

![Low-level mixed-trace closure plan](visuals/duhamel_physical_stokes_closure/01_low_level_mixed_trace_plan.png)

## 2. What was already proved, and why it looked familiar

| Proved branch | Current theorem-level content | Why it is not yet the join |
|---|---|---|
| Physical hierarchy Green--Stokes | Exact incidence Green identity and positive hierarchy bulk | It acts on the Fold/return physical boundary current, not yet on the Duhamel occurrence differential |
| Role-coloured physical seam | The phase-5 scale/return seam and its Green pairing are authenticated | It identifies the boundary port, but does not identify its interior energy with the theta Duhamel bulk |
| Euler--theta Duhamel law | Exact affine translation defect equals interval source memory | It is analytic and same-current, but not yet the normal trace of the physical incidence operator |
| Fused occurrence transport | Duhamel interior plus exposed collars is preserved through Hat synthesis and occurrence refinement | It preserves the full state, but preservation alone is not a Green identity |
| Positive CAP promotion | The Duhamel defect has a nonnegative bulk plus an explicit endpoint-polarization error | It gives the desired positive interior quantity, but not its equality with the independently constructed physical boundary pairing |
| Completion | Endpoint collars and endpoint-polarization error tend to zero | It closes only terms already identified as endpoint terms |
| RH suffix | Physical pairing = completed positive bulk implies RH | This is compiled as a reduction and awaits the mixed-trace constructor |

Thus earlier work completed both sides of a commuting square:

\[
\begin{array}{ccc}
\text{physical collared-Hat current}
 &\xrightarrow{\text{physical trace}}&
 \mathcal G_{\mathrm{physical}}\\
\downarrow\scriptstyle{\text{same-current theta/Duhamel synthesis}}
 && \mathrel{?}\\
\text{positive Duhamel occurrence}
 &\xrightarrow{\text{positive metric}}&
 \mathcal E_n^{\mathrm{Duhamel}}+
 \mathcal E_n^{\mathrm{endpoint}}.
\end{array}
\]

The missing theorem is the question mark: a fixed mixed-trace operator and
one local Green identity showing that these are the boundary and bulk of the
same finite cell calculation.

## 3. Low-level construction

### S0. Freeze the theorem contract and reuse map

Create no new terminal predicate.  The final constructor must have the exact
type

```lean
theorem canonicalXiZeroDuhamelPhysicalStokesClosure :
    HasCanonicalXiZeroDuhamelPhysicalStokesClosure := by
  ...
```

Reuse, without redefining:

- `carrierPhysicalRoleScaleIncidenceGreenPairing` for the physical boundary;
- `canonicalFusedThetaDuhamelPositiveBulkEnergy` for the interior energy;
- `canonicalFusedThetaDuhamelPositiveEndpointError` for the exposed collars;
- the phase-5 physical occurrence and refinement address;
- the fused arithmetic--geometry--topology cutoff and its positive CAP metric.

### S1. Remove the zero hypothesis from the finite Duhamel carrier

The pointwise finite Duhamel partition is already unconditional.  Some
bundled finite `L²` definitions currently receive `hzero` because they were
constructed through the completed state.  Before proving the local law:

1. prove compact-support `MemLp` for each finite Duhamel interior and endpoint
   function for arbitrary `sigma,tau`;
2. define the finite profiles without `hzero`;
3. prove they agree with the existing zero-specialized profiles when a zero
   is later supplied.

This ensures that neither the finite operator nor its Green identity can
inspect a Xi zero.

### S2. Construct one fixed physical Duhamel mixed-trace operator

Define a parameter-independent operator from the primitive data:

```lean
def physicalDuhamelDifferential (depth : ℕ) :
    FusedPhysicalDuhamelCell depth →L[ℂ]
      PhysicalInterior depth ⊕ PhysicalBoundary depth
```

Its construction may use only:

- the authenticated phase-5 directed seam and its refinement address;
- physical role/scale incidence;
- Fold orientation and chirality;
- the AP/hull boundary map;
- the already fixed positive CAP metric.

The spectral parameter may occur in the input current, but not in the
operator, its incidence coefficients, or its metric.

The domain must be one fused object carrying the arithmetic roles, placed Hat
occurrence, chirality, AP class, refinement address, and theta scale profile.
It must not be a product of two unrelated carriers with an equality field.

### S3. Prove the one-cell mixed Green identity

For an arbitrary legal finite current `J`, prove before inspecting any zero:

\[
\mathcal G_{\partial}(J)
=
\|d_{\perp}J\|^2_G
+\mathcal B_{\Xi}(J)
+\mathcal C_{\mathrm{endpoint}}(J)
+\Phi_{\mathrm{out}}(J)-\Phi_{\mathrm{in}}(J).
\]

This should be a finite symbolic identity.  The proof order is:

1. expand the two oriented phase-5 boundary rows;
2. use the adjoint relation for the positive CAP metric;
3. cancel the `-X/+X` internal seam with role and orientation retained;
4. identify the remaining square as the positive transverse/Duhamel cell
   energy;
5. leave the Xi return, endpoint collars, and hierarchy potential as explicit
   boundary terms.

The identity should first be checked on every finite role/occurrence basis
vector and then promoted by linearity and polarization.  This is the most
important non-circular acceptance gate.

### S4. Prove the same-current projection identifications

Prove four commuting lemmas on the canonical finite Euler current:

1. root physical boundary =
   `carrierPhysicalRoleScaleIncidenceGreenPairing`;
2. interior square =
   `canonicalFusedThetaDuhamelPositiveBulkEnergy`;
3. exposed cutoff boundary =
   `canonicalFusedThetaDuhamelPositiveEndpointError`;
4. exterior arithmetic boundary = the existing native-Xi return trace.

Each proof must be an equality of projections of the same fused current.  No
scalar serializer, coarsened conditional expectation, or post-hoc equality
between unrelated carriers is acceptable.

### S5. Telescope through the collared hierarchy

Sum the one-cell identity over the finite nested Hat hierarchy:

\[
\mathcal G_{\mathrm{physical}}
=
\mathcal E_n^{\mathrm{Duhamel}}
+\mathcal E_n^{\mathrm{endpoint}}
+\mathcal B_{\Xi,n}
+\mathcal T_n.
\]

Here all internal physical/AP seams cancel pairwise.  `T_n` must be the
explicit outer hierarchy potential produced by the finite sum, not a new
name for the desired residual.

Prove independently:

- `B_Xi,n = 0` at a native-Xi zero using the existing return-port theorem;
- `E_endpoint,n → 0` using the compiled endpoint completion;
- `T_n → 0` from recovery/cofinal refinement and the finite-energy tail
  estimate.

It then follows definitionally that the already named physical Stokes
residual tends to zero.

### S6. Instantiate the compiled suffix

Construct

```lean
theorem canonicalXiZeroDuhamelPhysicalStokesClosure :
    HasCanonicalXiZeroDuhamelPhysicalStokesClosure
```

and apply

```lean
riemannHypothesis_of_duhamelPhysicalStokesClosure
  canonicalXiZeroDuhamelPhysicalStokesClosure
```

to obtain the desired closed theorem

```lean
theorem eep_riemannHypothesis : RiemannHypothesis := by
  ...
```

### S7. Mandatory adversarial audit

The final result is accepted only if all of the following pass:

1. the mixed operator contains no `sigma`, `tau`, Xi, zero, passivity, or RH
   field;
2. the finite Green theorem is valid for arbitrary legal finite currents;
3. all boundary terms are displayed before using `hzero`;
4. the proof does not identify the coloured seam with its abelianized zero
   chain;
5. replacing the physical phase-5 seam by the known wrong/uncoloured carrier
   breaks an explicit test;
6. the arbitrary-scalar serializer cannot inhabit the fused domain;
7. reflection acts equivariantly on the same fused carrier;
8. `#print axioms eep_riemannHypothesis` contains only the accepted Mathlib
   foundations and the full umbrella build passes.

## 4. What would count as a decisive failure

The plan must stop and report a mathematical obstruction if any finite basis
test shows that no fixed positive metric makes the physical incidence
boundary equal the Duhamel bulk.  In that case the legitimate alternatives
are:

1. add an independently authenticated memory role already visible in the
   collared-Hat substitution and repeat the finite test; or
2. construct the same identity as a closed quadratic-form/Dirichlet-to-
   Neumann theorem and prove its finite Schur complement equals the physical
   boundary operator.

Defining the missing residual to be zero, adding a dominance field to the
carrier, or using the desired critical-line inequality is not a repair.

## 5. End-to-end status

![End-to-end unconditional RH proof status](visuals/duhamel_physical_stokes_closure/02_e2e_unconditional_rh_status.png)

The route is structurally close: the fused carrier, two sides of the
commuting square, completion, reflection, and terminal Mathlib reduction are
compiled.  It is mathematically not yet complete because S2--S5 must derive
the one missing mixed-trace theorem rather than merely package it.
