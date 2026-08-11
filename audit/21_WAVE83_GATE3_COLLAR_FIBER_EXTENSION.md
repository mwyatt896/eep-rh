# Wave 83 Gate K3 — retained collar-fibre extension

## Scope

This execution remained entirely inside Gate K3. It attempted to:

1. lift refinement to the retained 15-state collar fibre;
2. prove one-step and multi-depth cross-role intertwining;
3. descend that construction to the existing raw AP substitution;
4. only after descent, rewire `K_cross,n` and transport the canonical
   Mellin, Xi, and Weyl/Dirichlet-to-Neumann responses.

Gate K4 was not entered.

## Compiled retained-fibre construction

The module defines the exact contact relation

```lean
def physicalCollarTransition
    (child parent : PhysicalCollarState) : Prop :=
  physicalCollarPair child ∈
    normalizedContactSuccessors (physicalCollarPair parent)
```

and its literal complex `0/1` incidence matrix. This produces
`physicalCollarContactInflationLinear` on complete analytic profiles indexed
by `Fin 15`.

The role character uses both incident AP faces:

```lean
χ_role(collar) =
  χ_role(leftFace) * star (χ_role(rightFace)).
```

Its norm is one. The parent-to-child role phase is the quotient character,
so no spectral parameter or compensating scalar enters.

Lean proves:

```lean
physicalCollarCrossRoleIncidence_contact_naturality
physicalCollarCrossRoleIncidence_contact_naturality_operator
physicalCollarCrossRoleIncidence_contact_naturality_iterate
```

The final theorem is proved by structural induction and covers every finite
depth without constructing a large refinement frontier.

## Mandatory AP descent test

The retained fibre solves the injectivity problem but exposes a dynamic
problem. States `5` and `13` have the same complete ordered raw AP
face/orientation signature. Their one-step successor-signature ledgers are
different.

Lean proves:

```lean
theorem collarCollision_successorSignatureLedger_ne :
  physicalCollarSuccessorSignatureLedger collarCollisionStateA ≠
    physicalCollarSuccessorSignatureLedger collarCollisionStateB

theorem not_contactTransitionFactorsThroughRawAPSignature :
  ¬ ContactTransitionFactorsThroughRawAPSignature
```

Therefore no deterministic raw-signature transition can recover the exact
contact refinement. The contact automaton is a genuine finite seam/contact
system, but it is not yet a collared lift of the existing raw 24-face `S₂`.

## Consequence for `K_cross,n`

The requested `K_cross,n` rows include the raw AP boundary/H1 track. Rewiring
them requires a single typed operator whose collar refinement and AP
refinement are related by a proved projection/cocycle square. That square
does not exist with the raw signature projection just refuted.

Accordingly this execution does not define a graph operator and then prove
its canonical vector lies in the kernel by construction. Doing so would
detach the AP row from the authenticated contact dynamics. It also does not
identify the independent fixed-source Weyl/DtN response with the fused
theta response merely because both objects already exist elsewhere.

The smallest honest continuation of K3 is:

1. construct a collared AP 2-complex whose generators retain the contact
   state and the oriented AP face/edge data;
2. construct its labelled refinement cocycle from the exact child-contact
   occurrences, including the frame/orientation data discarded by rigid
   normalization;
3. prove its forgetful chain map to the raw AP complex;
4. only then define the fused `K_cross,n` graph and its canonical current;
5. prove Mellin, Xi, and fixed-source Weyl/DtN preservation on that one
   fused cyclic state.

## Verification

- Production module:
  `EEPRH/AnalyticEEP/NativeCanonicalEulerPhysicalCollarFiberExtension.lean`
- Focused audit:
  `EEPRH/Tests/NativeCanonicalEulerPhysicalCollarFiberExtensionAudit.lean`
- Production build: **4,084 jobs**, successful.
- Focused audit build: **4,085 jobs**, successful.
- Umbrella build: **4,586 jobs**, successful.
- Analytic naturality axioms: `propext`, `Classical.choice`, `Quot.sound`.
- Finite descent-obstruction axioms: `propext`, `Quot.sound`.
- No `sorry`, project axiom, Xi-zero premise, admission premise,
  critical-line theorem, or RH theorem occurs.

## Verdict

The internal K3 collar-fibre substitution and its all-depth cross-role square
are complete. The required descent to the authenticated raw AP substitution
is false for the present signature interface. Hence `K_cross,n`, canonical
kernel membership, and analytic response preservation remain open pending a
richer collared AP 2-complex. Gate K4 has not begun.
