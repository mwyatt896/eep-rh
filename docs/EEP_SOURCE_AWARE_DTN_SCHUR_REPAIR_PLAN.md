# Source-aware DtN/Schur repair plan

**Document state:** audited revision.  Sections 1--7 preserve the initial
pre-audit proposal.  Section 8 records the source-wide audit and supersedes
the original execution order.  Both versions remain visible so the target
cannot move silently.

**Purpose:** construct the positive boundary-response theorem that the
corrected three-term Duhamel Green law does not itself supply.  The operator
must act on the fused arithmetic--geometry--topology EEP carrier, with the Hat
occurrence as the atomic unit and the theta source retained as a physical port.

## 1. Current compiled starting point

For every parameter and finite cutoff, Lean proves on one fused current

\[
\text{return trace}
+\text{positive Duhamel bulk}
+\text{endpoint collar}
=\text{root/source trace}.
\]

The endpoint collar vanishes in the completed native-Xi-zero state.  This is
an exact source-aware Green law, but it is an equality, not yet a positivity
theorem for the signed Fold/return response.

The previous two-term proposal is unavailable: Lean proves it false at every
actual native-Xi zero because it deletes the affine theta source.

## 2. Intended new object

Construct a fixed boundary colligation on a fused finite Hat collar:

\[
\mathcal A_n=
\begin{pmatrix}
G_{\mathrm{hull},n} & B_n\\
B_n^* & D_{\mathrm{src},n}
\end{pmatrix}.
\]

Its state retains, inseparably:

- the placed and collared Hat occurrence and its refinement address;
- the prime, Archimedean, pole, collar, boundary, and source roles;
- both chiral orientations;
- the AP chain/cochain and physical-hull sector;
- the continuous logarithmic theta profile and Duhamel memory; and
- the positive CAP metric.

`A_n`, `B_n`, and the metric must be fixed before `sigma`, `tau`, a Xi zero,
or any desired sign is inspected.

Eliminating the interior/source-memory coordinates should produce the finite
Dirichlet-to-Neumann response

\[
\Lambda_n
=D_{\partial,n}-B_n^*G_{\mathrm{int},n}^{-1}B_n,
\]

or the corresponding closed quadratic-form Schur complement when an inverse
is not available.

## 3. Low-level construction waves

### D0 — Freeze the fused boundary interface

Define one typed finite carrier whose boundary projection returns the root,
return, endpoint, AP/hull, and chiral traces from the same state.  Reuse the
existing fused carrier; do not build an equality-coupled product of older
carriers.

### D1 — Build the primitive source-aware incidence matrix

Derive every nonzero block of `A_n` from authenticated local data:

1. phase-5 collared-Hat directed incidence;
2. Fold orientation and chirality;
3. AP boundary/coboundary maps and refinement;
4. theta-source injection and source-memory return; and
5. the positive CAP metric.

The operator must be parameter-independent.  The Euler parameter appears
only in the canonical input current.

### D2 — Prove the finite adjoint and Green law

For arbitrary legal fused currents `u,v`, prove

\[
\langle \mathcal A_nu,v\rangle-
\langle u,\mathcal A_nv\rangle
=\langle \Gamma_1u,\Gamma_0v\rangle_{∂}
-\langle \Gamma_0u,\Gamma_1v\rangle_{∂}.
\]

This must be a finite cell/occurrence calculation.  Internal physical and AP
seams cancel with role and orientation retained; the root source, exterior
return, and cutoff collars remain visible.

### D3 — Construct the positive Schur/DtN response

Prove the interior block is positive and form the Schur complement or closed
quadratic-form response.  Establish for arbitrary legal boundary data `x`

\[
\langle x,\Lambda_nx\rangle
=\inf_{y\,\text{with boundary }x}
\mathcal E_n(x,y)\ge0.
\]

No scalar formula for the desired Fold response may be used to define
`Lambda_n`.

### D4 — Same-current Euler/theta identification

Specialize only after D0--D3.  For the canonical fused Euler current, prove
by projection of that one current:

1. the interior energy is the compiled positive Duhamel bulk;
2. the exposed finite boundary is the compiled endpoint collar;
3. the source boundary is the compiled root/source trace;
4. the return boundary is the native-Xi return trace; and
5. the DtN quadratic form is the corrected Fold/return response.

This is the decisive commuting square.  It may not be supplied as a field of
the canonical state.

### D5 — Refine, telescope, and complete

Prove covariance of the colligation and boundary maps under Hat refinement.
Telescope finite cells through the stationary hierarchy.  Use the already
proved endpoint-tail convergence and native-Xi seam closure.  Obtain a
completed nonnegative boundary response on the same inverse-limit state.

### D6 — Critical line and RH suffix

At a native-Xi zero, positivity gives the forward inequality
`hierarchyMultiplier <= 1`, equivalently `sigma <= 1/2`.  Apply the already
proved chiral/reflection theorem for the reverse inequality, then the global
native/classical Xi agreement to obtain Mathlib's `RiemannHypothesis`.

## 4. Required Lean endpoint

The accepted terminal theorem must be closed:

```lean
theorem eep_riemannHypothesis : RiemannHypothesis := by
  ...
```

It may not take a project-specific admission, dominance, spectral-selection,
DtN-realization, Schur-identification, critical-line, or RH premise.

## 5. Adversarial acceptance gates

1. `A_n`, its metric, and its domain contain no parameter or Xi-zero test.
2. The finite Green and positivity theorems hold for arbitrary legal fused
   currents, not only the canonical Euler current.
3. Geometry, arithmetic, topology, source memory, and chirality remain in one
   carrier until after the boundary response is proved.
4. The arbitrary-scalar serializer cannot construct a legal fused current.
5. Replacing the physical collared occurrence by the abstract AP chain alone
   breaks a focused regression test.
6. Replacing the source-aware carrier by the homogeneous/two-term carrier
   breaks a focused regression test.
7. The Schur complement is derived from elimination or an energy minimum,
   never defined to equal the desired response.
8. The same-current commuting square is proved, not stored as a certificate
   field whose premise is equivalent to the critical-line law.
9. Reflection is equivariant on the same completed carrier.
10. The final axiom audit contains only accepted Mathlib foundations.

## 6. Pre-audit reuse hypotheses

The repository is expected to contain earlier versions of:

- finite and infinite DtN operators;
- Schur-complement identities;
- positive Green and Herglotz/Weyl responses;
- fixed-source colligations;
- theta/Mellin/Xi identifications; and
- fused or full-Hodge carrier bridges.

The audit must classify each as one of:

1. directly reusable on the exact fused source-aware carrier;
2. reusable after a proved typed isometry/intertwiner;
3. algebraically reusable but carried by the wrong state type;
4. conditional on the desired response or zero location; or
5. a diagnostic/countermodel only.

## 7. Initial visual map

![Initial high-level source-aware DtN/Schur plan](visuals/source_aware_dtn_schur_repair/01_initial_high_level.png)

![Initial finite proof gates](visuals/source_aware_dtn_schur_repair/02_initial_low_level.png)

- `visuals/source_aware_dtn_schur_repair/01_initial_high_level.png`
- `visuals/source_aware_dtn_schur_repair/02_initial_low_level.png`

## 8. Post-audit revision

The audit is complete and recorded in
`audit/16_SOURCE_AWARE_DTN_SCHUR_REUSE_AUDIT.md`.

### 8.1 Main correction

Nearly every object proposed in D0--D2 already exists, and much of D4--D6 is
also complete.  Rebuilding a generic block operator would repeat prior work.
Moreover, the exact Duhamel two-term comparison suggested by one reading of
D4 is formally impossible at an actual native-Xi zero: it erases the affine
theta source and forces the nonzero theta mode to vanish.

The revised target is not a new generic DtN operator.  It is a positive
finite boundary **relation** on the existing fused traces.

### 8.2 Reuse ledger

| Original wave | Audited status |
|---|---|
| D0 fused boundary interface | Done by `CanonicalEulerFusedHodgeCarrier`, its normalized all-depth source, physical currents, and AP boundary |
| D1 primitive incidence | Substantially done: physical-QECC boundary operator, source row, theta source, AP boundary, and positive profile embeddings all exist |
| D2 finite Green law | Done in source-aware, physical-QECC, full-Hodge, profile, and Duhamel forms |
| D3 positive Schur/DtN | Generic and two-ended versions done; the required positive child/source boundary relation is not done |
| D4 same-current identification | Child/source response equals Fold scale flux and, at Xi closure, the corrected mismatch; full-profile Green integrals are also identified |
| D5 completion | Componentwise refinement, theta tails, endpoint convergence, and Xi completion are done |
| D6 RH suffix | Done conditionally on nonnegativity of the corrected same-current boundary response |

### 8.3 Revised execution waves

#### R0 — Freeze and compile the exact existing interface

Create one focused import/audit module exposing:

- the corrected fused carrier;
- its normalized all-depth source;
- the physical-QECC/AP seam and refinement;
- the child Dirichlet trace and theta-source normal;
- the finite interior/source/theta differential; and
- the exact corrected-mismatch boundary theorem.

No new carrier, serializer, multiplier, or independently supplied state is
allowed.

#### R1 — Define the finite fused interior solution space

Assemble the existing parameter-independent incidence rows into a linear
interior operator `L_int,n`.  Define its solution subspace without a Xi-zero
premise.  Retain source memory and the AP/H1 port explicitly.

The old source conservation row is one row of this system, not its energy and
not its entire normal response.

#### R2 — Define the boundary relation, not an assumed inverse

Let `Gamma0` be the existing child/Dirichlet trace and `Gamma1` the existing
Fold-derived theta-source normal.  Define

```lean
def fusedSourceAwareDtNRelation (n : ℕ) :
    Submodule ℝ (BoundaryHilbert × BoundaryHilbert) :=
  -- image of ker L_int,n under (Gamma0,Gamma1)
```

This formulation survives gauge and AP harmonic kernels.  Only after proving
single-valuedness on the appropriate quotient may it be presented as a Schur
operator.

#### R3 — Run the finite PSD/Schur kill gate

Compute the exact Gram/boundary matrix from primitive incidence.  Prove, or
refute with a concrete legal current,

\[
  (x,y)\in\Lambda_n
  \Longrightarrow
  0\le\operatorname{Re}\langle x,y\rangle.
\]

This is the sole new load-bearing finite theorem.  It must not use:

- `nativeXiEEP sigma tau = 0`;
- source dominance or critical-line selection;
- the full Duhamel energy as the one-ended response; or
- a Schur matrix defined from the desired coefficient.

If the exact finite matrix is not positive, stop at this wave and record the
missing authenticated incidence row.  Do not proceed to completion.

#### R4 — Prove canonical membership by existing same-current equations

Show that the canonical fused Euler/theta current lies in the interior
solution subspace and that its boundary pair is definitionally or by existing
rewrites:

\[
(\Gamma_0u_s,\Gamma_1u_s)
=
(\text{canonical child},\text{canonical theta-source normal}).
\]

Reuse the already proved theorem that their pairing is the corrected
Fold/return Green quantity when the Xi return closes.

#### R5 — Lift the finite relation through refinement

Prove covariance of `L_int`, `Gamma0`, `Gamma1`, and the positive relation
under the authenticated physical Hat/AP refinement.  Quotient only exact
internal/gauge directions.  Reuse existing endpoint and theta-tail
completion rather than rebuilding the analytic layer.

#### R6 — Zero, reflection, and closed RH theorem

At a native-Xi zero, relation positivity and the existing same-current
boundary identification yield the forward inequality.  Reuse reflection for
the reverse inequality, global native/classical Xi agreement, and the Mathlib
bridge.

The endpoint remains:

```lean
theorem eep_riemannHypothesis : RiemannHypothesis := by
  ...
```

with no project-specific premise.

### 8.4 New mandatory regression tests

1. The old one-row Gram remains zero while the mixed response can be nonzero.
2. Two-ended collar positivity still does not imply terminal positivity.
3. The new relation does not imply vanishing of the full Duhamel memory.
4. Removing AP/H1 data or source memory makes the focused test fail.
5. The reflected `(0,0)`/`(1,0)` carrier test is not falsely assigned one
   parameter-independent scalar residual.
6. The relation and metric are constructed before parameters or zeros.
7. `#print axioms` on the final theorem contains no project axiom or `sorry`.

### 8.5 Audited visuals

![Audited high-level plan](visuals/source_aware_dtn_schur_repair/03_audited_high_level.png)

![Audited finite boundary-relation plan](visuals/source_aware_dtn_schur_repair/04_audited_low_level.png)

- `visuals/source_aware_dtn_schur_repair/03_audited_high_level.png`
- `visuals/source_aware_dtn_schur_repair/04_audited_low_level.png`

## 8.7 Face-driven Gate K4 closure

The independent edge variable has now been removed.  The collared edge
response is defined only as the boundary pushforward of the authenticated
face substitution:

\[
e_{n+1}=\partial_2^{\mathrm{col}}S_2^{\mathrm{col}}p_n.
\]

The canonical fused current remains in the kernel.  Both exact finite ghost
checks are true, so Gate K4 is closed on the complete 180-face/2,430-edge
carrier rather than on the old 15-scalar approximation.

## 8.8 Panel-5 source-aware Stokes correction

The first finite boundary form tested was the bare response

\[
q_{\mathrm{bare}}(p)
=\operatorname{Re}\langle S p,p-S p\rangle .
\]

It is not PSD: the phase-5 root delta gives the negative substitution-column
energy.  This is a valid finite counterexample to the bare form, not a
failure of the fused carrier.

The authorized source-aware correction is now represented explicitly by

\[
q_{\mathrm{Stokes}}(p)
=q_{\mathrm{bare}}(p)+\|p-S p\|^2
=\operatorname{Re}\langle p,p-S p\rangle .
\]

This correction repairs the exact phase-5 root test with value `1`.  Two
acceptance gates remain before Panel 5 can close:

1. prove `q_Stokes(p) >= 0` on the complete legal face-driven kernel, not
   merely on the root delta or canonical state; and
2. prove a typed isometric same-current intertwiner identifying this finite
   form with the already positive fused Duhamel energy and the existing
   Fold/theta/native-Xi boundary traces.

The existing corrected flux `D` is retained as a readout of the canonical
current.  It is signed and parameter-dependent through that current; it is
not itself used to define the finite positive form.  This prevents the
desired critical-line sign from being inserted as a counterterm.

Gate K6 and the infinite completion remain locked until both Panel-5 gates
are proved.

The initial diagrams are retained as `01` and `02` for direct comparison.

## 8.6 Execution result: R3 rejected the present relation

**Execution date:** 2026-08-10.

The revised waves were executed in
`EEPRH/AnalyticEEP/NativeCanonicalEulerFusedSourceAwareDtNFiniteGate.lean`
and checked by
`EEPRH/Tests/NativeCanonicalEulerFusedSourceAwareDtNFiniteGateAudit.lean`.

| Wave | Executed result |
|---|---|
| R0 | **Complete.** The exact fused carrier, normalized all-depth source, physical/AP seam, child trace, source normal, Mellin read, Xi read, and corrected Green readout are frozen in one premise-free interface. |
| R1 | **Finite distinction proved.** The existing five-port census is not a homogeneous interior operator: its AP/H1 port is always nonzero, and its theta-transverse port is nonzero at positive cutoff. The only existing homogeneous parent/child/source row is `child + source - parent = 0`. |
| R2 | **Complete for the relation actually generated by the present rows.** Its child/source image is the entire boundary product. Even additionally zeroing both independently stored physical normal rows does not reduce it. |
| R3 | **Completed with a counterexample.** The legal scalar boundary pair `(1,-1)` has negative pairing. Therefore the present primitive rows do not generate a positive DtN relation. |
| R4 | **Complete.** The canonical fused Euler/theta pair lies in the source-closed relation, and at a native-Xi zero its mixed pairing is exactly the corrected Fold/return mismatch. |
| R5 | **Not entered.** Refining a relation already proved nonpositive cannot repair the finite sign defect. |
| R6 | **Not entered.** No unconditional RH theorem follows from the rejected relation. |

The key formal statements are:

```lean
theorem existingSourceAwareDtNRelation_universal ...
theorem existingHomogeneousFullHodgeDtNRelation_universal ...
theorem not_existingSourceAwareDtNRelationIsPositive_real ...
theorem canonicalFusedBoundaryPair_mem_existingSourceAwareDtNRelation ...
theorem canonicalFusedBoundaryPairing_eq_half_correctedMismatch_of_zero ...
```

### 8.6.1 Exact next construction

The failure is not in the canonical carrier or its same-current projections.
It is in the ambient finite equations: hierarchy, physical normal, theta, and
AP/H1 outputs are retained together, but no primitive cross-row equation
couples them strongly enough to restrict the child/source boundary pair.

The next admissible object is therefore a **parameter-independent fused
cross-row incidence operator** `K_cross,n`, derived from authenticated
collared-Hat/AP incidence, with all four properties proved before any zero is
inspected:

1. the canonical fused current satisfies `K_cross,n u = 0` for every
   parameter;
2. `K_cross,n` couples the hierarchy child/source entries to the physical
   normal, theta-transverse, and AP/H1 ports rather than storing them in
   independent fields;
3. its Green identity writes the child/source boundary pairing as a sum of
   nonnegative interior terms plus explicit exterior/cutoff terms; and
4. the scalar anti-diagonal countermodel above cannot inhabit its kernel.

Only after those four finite facts compile should the project resume R2 at
the smaller relation, rerun R3, and then proceed to R5--R6.  Defining
`K_cross,n` by the desired sign, by a Xi-zero test, or by the canonical
boundary coefficient would merely insert the missing theorem and is
disallowed.

### 8.6.2 Verification

The production module and focused audit both compile.  The focused axiom
census for the interface, countermodel, same-current identification, and
combined verdict reports only:

```text
[propext, Classical.choice, Quot.sound]
```

No project axiom, `sorry`, RH premise, or critical-line premise is used.

### 8.6.3 Revised `K_cross,n` execution contract

The finite countermodel in Section 8.6 lives in the unrestricted product
carrier.  It is not a countermodel to the intended physical EEP unless its
boundary pair is also realized by the forced collared-Hat substitution
hierarchy.  The next execution must therefore construct `K_cross,n` as the
graph of the already authenticated Hat/AP incidence maps on the legal
collared carrier, rather than add another generic block row.

Three tactical constraints are mandatory.

#### Gate K1 -- Functorial incidence; no 22-case operator

`J_inc` may not be defined by matching separately on the twenty-two child
occurrences.  Those occurrences remain source data for `S_2`, but the
operator must be generated in closed form from:

1. the signed traversal representation of oriented AP edges;
2. the sixfold orientation character
   `role -> zeta_6 ^ (roleDegree * orientation)`;
3. the source-to-role fibre map; and
4. tensor/functorial pushforward along a collared occurrence.

Schematically,

```text
J_inc(q, k) = incidenceSign(q) * roleCharacter(k) tensor sourceRoleMap.
```

The target theorem is a naturality law, not a table replay:

```text
J_inc (refine occurrence) = roleTransport (J_inc occurrence).
```

The proof must reduce by representation laws, linearity, `map_sum`, and the
existing oriented chain square.  A bounded 22-occurrence computation may be
retained only as a regression audit of the closed-form theorem.

The current `crossRoleSourceInjection` is reusable as the fibre-level
candidate `j_0`.  Gate K1 authenticates its closed-form occurrence
pushforward by composing it with the role-character occurrence lift and
proving the occurrence/role naturality square.  The subsequent fusion with
`partial_2`, `S_1`, `S_2`, the physical phase-5 seam, and the restricted
collared substitution carrier is Gate K2; it must not be silently inferred
from the Gate-K1 fibre theorem.

**K1 implementation checkpoint.** The closed-form occurrence/role square is
compiled in
`NativeCanonicalEulerClosedFormCrossRoleIncidence.lean`.  Its definition is
the composite of the fixed pointwise source morphism with the authenticated
role-character occurrence lift, and its proof reuses the character-quotient
role transport theorem.  No occurrence case split appears.

#### Gate K2 -- Structural commutation

Let `S_2^coll` be the occurrence substitution restricted to the finite legal
collared carrier, and let `T_role` be the induced role/chiral transport.
Prove

```text
J_inc_(n+1) * S_2^coll = T_role * J_inc_n
partial_2 * S_2^coll = S_1 * partial_2.
```

The second line reuses the existing integral AP chain theorem; the first is
the new arithmetic--geometry--topology naturality theorem.  Neither proof may
inspect `sigma`, `tau`, Xi, a zero, or a desired Green sign.

Exporting the already proved integral AP square beside the compiled K1
analytic square does not by itself prove this typed K2 fusion.

**K2 structural-core checkpoint.** The source-aware commutation square on
the complete pre-Fourier 24-face AP carrier is now compiled in
`NativeCanonicalEulerClosedFormCrossRoleStructuralCommutation.lean`. It
defines `S_2` by the existing integral occurrence matrix, defines
`T_role` by multiplying that unchanged coefficient by the unitary quotient
of the forced sixfold face characters, and proves

```text
J_role * S_2 = T_role * J_role.
```

The proof uses only finite-sum linearity and `star(chi) * chi = 1`; no
parameter or compensating scalar enters. Together with the already proved
27-edge/24-face cellular square, this completes the full AP structural core
of K2.

One restriction step remains before the superscript `coll` is justified
literally: construct an invariant physical collared-Hat inclusion from the
algebraic contact carrier into the 24-face AP carrier and restrict the
compiled square along it. The current algebraic contact automaton and
physical phase-5 seam do not yet provide that inclusion as a Lean theorem.
Consequently the structural core is complete, while the physical-collared
K2 corollary remains an explicit acceptance gate rather than a renamed AP
theorem.

#### Gate K3 -- Canonical kernel membership and spectral integrity

Construct the canonical fused current as one legal occurrence current and
prove all hierarchy, physical-normal, theta-source, and AP/H1 ports are
projections of that same current.  Then prove

```text
K_cross,n (canonicalFusedCurrent n sigma tau) = 0
```

for every parameter and finite depth.

The restriction must also be proved lossless for the analytic suffix.  The
required statement is not equality of the entire unrestricted and restricted
spectra: removing ghost states may and should remove irrelevant spectrum.
Instead prove that the inclusion of the canonical legal cyclic subspace is
isometric, intertwines refinement/scale transport, and preserves the
canonical boundary response:

```text
include * S_2^coll = S_2 * include
boundaryRead (include current) = boundaryRead current
mellinRead (include current) = mellinRead current
xiRead (include current) = xiRead current.
```

Consequently the canonical cyclic spectral measure, finite Weyl/DtN
response, and Mellin/Xi inverse-limit completion are unchanged.

#### Gate K4 -- Decidable anti-diagonal exclusion

The statement that the scalar pair `(1,-1)` is absent must be a finite,
decidable acceptance test, not a prose consequence of aperiodicity.

First express the finite collared complex over its exact coefficient ring
(`Z`, `XiCoeff Q`, or the existing exact quadratic coefficient type), before
completion to real/complex Hilbert coefficients.  Define the test by exact
rank/kernel membership, for example:

```text
def antiDiagonalExcluded : Bool :=
  ! linearSystemSolvable (augment K_cross antiDiagonalBoundary)
```

and prove its reflected theorem with `decide`/`native_decide` or an exact
kernel-basis calculation.  Because the hierarchy has a finite collared-state
automaton, the all-depth theorem must come from a proved transition invariant
or finite stabilization theorem.  It may not be implemented as an unbounded
sequence of depth computations.

If this check returns false, execution stops: the aperiodic restriction alone
has not eliminated the ghost state and a genuinely missing coefficient
transport rule remains.

#### Gate K5 -- Positive Green/Schur law on the restricted kernel

Only after K1--K4 pass, form the physical metric and eliminate the interior
variables.  Prove the resulting DtN/Schur response is positive on
`ker K_cross,n` and identify its traces with the existing same-current Fold,
theta, AP/H1, and native-Xi reads.  The finite Stokes identity must expose all
exterior and storage terms and must reuse the already constructed corrected
flux `D`; it may not define a new defect.

#### Gate K6 -- Telescope, complete, reflect

Use the K3 spectral-integrity theorem to transport K5 through the existing
inverse-limit completion.  At a native-Xi zero, close only the independently
identified Xi exterior seam, let the already proved endpoint tails vanish,
deduce forward passivity, apply physical chiral reflection, and invoke the
existing Mathlib RH suffix.

#### Finite matrix form

For a legal collared face current `f_n`, AP edge current `e_n`, physical
normal `nu_n`, theta source `theta_n`, and H1 read `a_n`, the intended rows
are:

```text
f_(n+1) - S_2^coll f_n                    = 0
e_n       - partial_2 f_n                 = 0
e_(n+1)   - S_1 e_n                       = 0
nu_n      - B_phys R_phys e_n             = 0
theta_n   - J_inc R_source e_n            = 0
a_n       - R_H1 e_n                      = 0.
```

Thus the four formerly independent tracks are reads of one legal
collared-Hat current.  The exact physical endpoint block remains
`B_phys = [[1,-1],[-1,1]]`; orientation reversal and metatile substitution
enter through signed permutation/character representations and `S_2^coll`,
not through parameter-dependent coefficients.
