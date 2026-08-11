# Primitive arithmetic CAP routing: audit and intended proof

## Latest execution: exact signed factorization and completion (2026-08-04)

The plan below asked for a finite signed Green law before attempting a
positive closed-state conclusion.  That signed law is now proved, refined,
telescoped, and completed.

For the authenticated five-role Euler parent \(\psi\) and hierarchy
multiplier \(m_s\), the new scale collar carries

\[
C_s\psi=(1-m_s)\psi
\]

and signed flux

\[
\Phi_s=2m_s(1-m_s)\lVert\psi\rVert^2.
\]

The resulting identity

\[
\lVert\psi\rVert^2-\lVert m_s\psi\rVert^2
=\lVert(1-m_s)\psi\rVert^2+\Phi_s
\]

holds for every parameter, not just one half-plane.  The same identity is
now transported through the corrected Hilbert \(\ell^2\) carrier: its data
are refinement-invariant, finite windows telescope, and the inverse-limit
completion is exact.

This resolves the previously missing *signed* local law.  It does not turn
the signed flux into a nonnegative detail on the strict right half-plane.
For a nonzero current, closing the new scale collar is machine-checked to be
equivalent to \(\operatorname{Re}(s)=1/2\).  Therefore the sole remaining
RH-strength statement is an independent primitive rule identifying this
scale-collar port with the exterior port at a Xi zero.  Existing five-role
incidence and ordinary closedness do not establish that identification.

No RH, critical-line, forward-admission, or weighted-completion premise was
used by the new construction or its completion proofs.

## Execution result (2026-08-03)

The proposed incidence-first route has now been executed through its
load-bearing finite identity and every finite hierarchy depth.  The result is
an exact obstruction, not the requested positive Green factorization.

The authenticated twenty-two-occurrence table routes each of the five Euler
roles independently.  It imposes no relation between the prime,
Archimedean, pole, collar, and boundary coefficients.  Lean now constructs an
explicit completed CAP current that:

1. satisfies cellular closedness;
2. is coherent under the exact occurrence-derived substitution at every
   depth;
3. has zero outer reciprocal boundary;
4. has a nonzero unit Mellin coordinate; and
5. remains the same unit Mellin mode after native reciprocal normalization at
   every depth.

At the concrete strict-right parameter `(sigma,tau)=(1,0)`, its weighted
visible Mellin channel has strictly more positive energy than the whole
input.  Therefore:

- no nonnegative detail energy can complete a lossless one-cell identity;
- no boundary functional that vanishes on closed boundaries can repair it;
- no finite telescoping sum of nonnegative CAP details can repair it at a
  later inflation depth; and
- bare primitive incidence cannot imply universal positive routing.

This does not disprove RH.  It proves that the currently authenticated CAP
incidence rules are insufficient to prove the RH-strength admission theorem.
A successful continuation must add an independently authenticated
**inter-role arithmetic routing law** that excludes the explicit current
above.  Restricting that law to native Xi zeros is machine-checked to be
equivalent to the native critical-line theorem.

New verified modules:

- `NativeDirectedEulerCAPCells.lean`
- `NativeEulerCAPBoundaryGreenIdentity.lean`
- `NativeEulerCAPGreenTelescoping.lean`
- `NativePrimitiveIncidenceEulerAdmission.lean`

Focused audit:

- `Tests/NativePrimitiveIncidenceEulerAdmissionAudit.lean`

## Executive conclusion

The project already constructs the complete geometric and analytic shell around
the desired theorem.  It does **not** yet derive the positive Euler-weighted
routing law solely from the primitive Hat/CAP occurrence rules.

The exact remaining theorem is not another existence theorem for Hat tilings,
another completion object, or another reflection argument.  It is a finite
arithmetic–geometric Green identity whose coefficients are derived from the
primitive Euler source cells and the authenticated CAP incidence table.

![Audit map](visuals/EEP_ARITHMETIC_ROUTING_AUDIT.png)

## What is already proved

| Component | Status | Principal Lean source |
|---|---:|---|
| Prime, Archimedean, pole, collar, and boundary source cells | Complete | `NativePrimitiveEulerCAPIntertwining.lean` |
| Arithmetic values carried by actual closed CAP face currents | Complete | `NativePrimitiveEulerCAPIntertwining.lean` |
| One-step normalized CAP commuting identity | Complete | `normalizedPrimitiveEulerCAPCellAt_succ` |
| Induction through every finite CAP depth | Complete | `normalizedPrimitiveEulerCAPCellAt_eq_source` |
| Finite-source cutoff convergence on the Euler half-plane | Complete | `primitiveEulerCAPIntertwining_global` |
| Exact occurrence-derived CAP substitution | Complete | `CAPAPFaceSubstitution.lean` |
| Xi zero kills the expanding CAP channel | Complete | `xiZero_annihilates_expandingCAP` |
| Xi zero preserves a nonzero Mellin channel | Complete | `xiZero_preserves_nonzero_contractingCAP` |
| Chirality converts the local Lorentz form into a positive metric | Complete | `NativeChiralCAPPositiveMetric.lean` |
| Geometry-only theta/CAP energy and finite-cell telescoping | Complete | `NativeThetaNormalizedGlobalCAPEnergy.lean` |
| Fixed positive completed CAP carrier | Complete | `NativeFixedPositivePrimitiveEulerCAPCarrier.lean` |
| Positive two-port scattering when `sigma ≤ 1/2` is supplied | Complete | `NativeEulerMellinArithmeticCAPScattering.lean` |
| Reflection converts forward admission into the critical line | Complete | `NativeClosedEulerRestrictedPositiveFibre.lean` |
| Positive arithmetic routing derived from primitive incidence | **Missing** | Target below |

The closest positive scattering theorem takes
`hpoint : sigma ≤ 1/2` as an input.  The closest unconditional telescoping
theorem concerns the parameter-free normalized CAP flow, not the
Euler-weighted transport `T_s`.  The choice construction selects an admitted
completion only after its fibre is known to be nonempty.

## Exact target

Let `Psi_(s,N,n)` be the cutoff-`N`, depth-`n` Euler current assembled from the
primitive prime, Archimedean, pole, collar, and boundary cells.  We seek maps
constructed from incidence alone:

- a visible Euler transport `V_(s,N,n)`;
- positive internal detail maps `D_(s,N,n,c)` indexed by CAP cells;
- two boundary traces `Gamma_0` and `Gamma_1`.

The finite local identity must be

```text
E_n(Psi) - E_n(V Psi)
  = sum_c ||D_c Psi||^2
    + Re <Gamma_1 Psi, Gamma_0 Psi>_boundary.
```

The requirements are:

1. `V` reads as the finite Euler–Mellin transport after CAP projection.
2. Every `D_c` is an actual disjoint chiral CAP cell channel.
3. `Gamma_0 Psi` is the finite completed Euler boundary.
4. `Gamma_1 Psi` is constructed from the same incidence current.
5. No definition or proof uses `sigma ≤ 1/2`, critical-line admission, RH,
   `sqrt (1 - m_s^2)`, or an arbitrary residual value.

The signed boundary term is essential.  A globally positive identity with no
boundary flux would incorrectly make `T_s` contractive for every `s`, which
is symbolically impossible on the strict right half-plane.

## Intended proof

### 1. Construct the directed arithmetic CAP complex

Use the existing collared face, edge, and vertex incidence data to retain the
orientation of every child occurrence.  Lift each primitive Euler source to
these directed cells.  The arithmetic coefficient is therefore a coefficient
of a legal cell current, not a scalar painted onto a completed hierarchy.

Define a chiral pair of directed cell spaces and use the existing chirality
involution `J`.  The local CAP Lorentz form `G` is already authenticated, and
the project proves that

```text
P = J G
```

is positive definite.  This `P` supplies the cell energy.

### 2. Define the Euler-twisted local incidence operator

Build a local operator `R_(s,N)` from:

- the authenticated face-to-edge and edge-to-vertex incidence maps;
- the primitive prime, gamma, and pole source cells;
- Fold multiplication;
- chirality and orientation reversal.

Its visible boundary compression must be proved equal to the finite
Euler–Mellin transfer.  This equality is a calculation from the source cells,
not a definition using the desired norm inequality.

### 3. Prove one finite discrete Green identity

Compute the positive-metric defect of `R_(s,N)`:

```text
Q_(s,N) = P - R_(s,N)^* P R_(s,N).
```

Factor the interior portion of `Q_(s,N)` through actual cell-detail maps and
identify the remainder as a boundary pairing:

```text
Q_(s,N)
  = sum_c D_(s,N,c)^* D_(s,N,c)
    + Gamma_1^* Gamma_0 + Gamma_0^* Gamma_1.
```

Evaluating this matrix identity on the canonical Euler current gives the
finite energy formula above.  This is the load-bearing new calculation.

### 4. Prove inflation compatibility and finite telescoping

Show that refinement commutes with `R`, `D`, and both boundary traces.
When the one-cell identity is summed over an inflated patch, oppositely
oriented internal boundary terms cancel in pairs.  Only the external boundary
trace survives.  Structural induction then proves the identity at every
finite hierarchy depth.

### 5. Pass through the analytic cutoff and hierarchy completion

Use the existing Euler cutoff convergence and CAP completion, supplemented by
uniform energy bounds for the new detail channels, to prove:

- convergence of the visible finite transport to `T_s`;
- convergence of the external boundary trace to `nativeXiEEP s`;
- convergence or monotone boundedness of the positive detail-energy sum;
- disappearance of the collar-tail error.

This yields the completed identity

```text
||psi_s||^2 - ||T_s psi_s||^2
  = E_detail(s) + Re <Lambda_s, nativeXiEEP(s)>,
```

with `E_detail(s) ≥ 0` because it is a limit of sums of squared norms.

### 6. Close the boundary at a Xi zero

If `nativeXiEEP(s) = 0`, the boundary pairing vanishes and the completed
identity becomes

```text
||T_s psi_s||^2 + E_detail(s) = ||psi_s||^2.
```

The nonzero Mellin theorem already proves `psi_s ≠ 0`.  Hence the closed Euler
current has a nonempty restricted positive fibre and the forward inequality
`Re(s) ≤ 1/2` follows.

### 7. Apply chirality and reflection

The reflected zero at `1 - s` has the same construction in the opposite
chiral sector.  Its forward inequality gives `Re(s) ≥ 1/2`.  Therefore
`Re(s) = 1/2`, and the already-checked native-to-Mathlib bridge yields RH.

![Intended proof](visuals/EEP_PRIMITIVE_ROUTING_PROOF_PLAN.png)

## Original Lean implementation order

1. `NativeDirectedEulerCAPCells.lean`
2. `NativeEulerCAPBoundaryGreenIdentity.lean`
3. `NativeEulerCAPGreenTelescoping.lean`
4. `NativeEulerCAPPositiveRoutingCompletion.lean`
5. `NativePrimitiveIncidenceEulerAdmission.lean`
6. Focused axiom/dependency audit
7. Root integration and completion-ledger update

The intended final acceptance theorem would have required no analytic
admission hypothesis:

```lean
theorem primitiveIncidence_everyClosedEulerHasPairedPositiveFibre :
    EveryClosedEulerHasPairedPositiveFibre := by
  ...

theorem eep_riemannHypothesis : RiemannHypothesis := by
  exact riemannHypothesis_of_everyClosedEulerHasPairedPositiveFibre
    primitiveIncidence_everyClosedEulerHasPairedPositiveFibre
```

The execution proves that this endpoint cannot be derived from the current
primitive rules: `not_primitiveIncidenceUniversalPositiveRouting` supplies a
symbolic counterexample.  Any future endpoint must first add a new primitive
arithmetic coupling and then confirm that neither theorem depends on
`EEPForwardAdmission`, `NativeXiCriticalLineLaw`, a weighted-completion
hypothesis, a custom axiom, `sorry`, or `admit`.

## Role of choice

Choice remains a global selection mechanism after nonemptiness is proved.  It
does not prove the finite Green identity and cannot select from an empty
restricted positive fibre.  If the incidence-derived identity above proves
every required fibre nonempty, choice may then select a coherent global
completion.  The mathematical work is the construction of the fibre; choice
is the final selection step.
