# Wave 83 Gate K3 — collared AP two-complex

## Scope

This wave executes only the structural K3 fibre extension requested after
the raw-AP collision audit. It constructs a memory-retaining AP cellular
cover, proves its frame/refinement cocycle, and proves the forgetful
degree-two/degree-one chain-map square. It does **not** rewire `K_cross,n`,
prove canonical kernel membership, identify Mellin/Xi/Weyl responses, or
enter Gate K4.

## Compiled generator types

The production module is:

```text
EEPRH/AnalyticEEP/NativeCanonicalEulerCollaredAPTwoComplex.lean
```

Its two-cell generator retains all three pieces of data lost by the raw AP
signature:

```lean
abbrev CollaredAP2FaceGenerator :=
  (PhysicalCollarState × Fin 6) × Fin 2
```

Here `PhysicalCollarState` is the exact 15-state contact memory, `Fin 6` is
the common frame removed during rigid normalization, and `Fin 2` selects
one of the two incident metatile faces. Lean proves that this carrier has
`15 * 6 * 2 = 180` generators.

The one-cell generator retains the same contact state and common frame,
together with the full 27-generator integral oriented AP edge:

```lean
abbrev CollaredAP2EdgeGenerator :=
  (PhysicalCollarState × Fin 6) × OrientedEdgeGenerator
```

Lean proves that this carrier has `15 * 6 * 27 = 2430` generators.

## Cellular boundary and forgetful chain map

`collaredBoundary2Integral` applies the already authenticated integral AP
boundary inside each retained contact/frame fibre. The forgetful matrices

```lean
forgetCollaredAPEdgeIntegral
forgetCollaredAPFaceIntegral
```

erase the collar tag while retaining the physical global AP edge or face.
Lean proves the exact matrix identity

```lean
forgetCollaredAPEdgeIntegral * collaredBoundary2Integral =
  boundary2Integral * forgetCollaredAPFaceIntegral
```

as `forgetCollaredAP_boundary_chainMap`. The proof is structural: it
collapses the unique contact/frame fibre and unique raw edge/face
coordinates rather than evaluating the full 2,430-by-180 product.

## Refinement frame and cocycle

`PhysicalCollarRefinementFrame child parent frame` states simultaneously:

1. `child` is an exact successor in the 15-state pointed-contact system;
2. after restoring the common frame, each of the two incident child faces
   is a nonzero occurrence in the authenticated integral AP face
   substitution of the corresponding parent face.

The theorem

```lean
physicalCollarTransition_iff_exists_refinementFrame
```

is derived from the actual child slots in `normalizedContactSuccessors`.
The discarded common orientation is recovered from the unnormalized child
pair; no spectral parameter or compensating scalar is introduced.

The global-frame transport is defined by the sixfold group law. Lean proves

```lean
transportCollaredRefinementFrame_comp
```

and simultaneous-rotation invariance of every raw face-substitution
coefficient. Thus `CollaredAP2FaceRefines` and
`collaredSubstitution2Integral` form the finite memory-retaining refinement
relation/matrix, while

```lean
collaredAP2FaceRefines_forget
```

proves that every collared occurrence projects to a genuine nonzero raw AP
occurrence.

This is intentionally a refinement **cover**. It does not claim that the
sum of all collared occurrences equals the raw substitution after forgetting
multiplicity; the earlier state-5/state-13 collision proves that the raw
carrier cannot recover the collar dynamics deterministically.

## Packaged certificate

`CollaredAPTwoComplexCertificate` packages:

- the exact forgetful cellular chain-map square;
- existence of a common AP frame for every exact contact transition; and
- projection of every collared refinement occurrence to authenticated raw
  AP substitution.

The closed theorem `collaredAPTwoComplexCertificate` constructs this
certificate with no project axiom or analytic admission premise.

## Verification

- Production build: **4,085 jobs**, successful.
- Focused audit build: **4,086 jobs**, successful.
- Umbrella `EEPRH` build: **4,587 jobs**, successful.
- Focused audit:
  `EEPRH/Tests/NativeCanonicalEulerCollaredAPTwoComplexAudit.lean`.
- `#print axioms` for the boundary chain map, transition/frame theorem,
  refinement projection, and packaged certificate reports only:
  `propext`, `Classical.choice`, and `Quot.sound`.
- No `sorry`, `axiom`, `admit`, Xi-zero premise, admission predicate,
  critical-line theorem, or RH theorem occurs in the production module.

## Updated Gate K3 status

Completed in this wave:

1. memory-rich 15-state/contact + oriented AP face/edge generator types;
2. exact integral boundary in every retained fibre;
3. exact forgetful cellular chain map to the raw AP complex;
4. child-slot-derived common-frame refinement witness;
5. frame composition cocycle;
6. finite collared face-refinement matrix; and
7. projection of every legal collared occurrence to raw AP substitution.

Still open inside Gate K3, but explicitly outside this wave:

1. rewire the rows of `K_cross,n` to this 180/2430-coordinate cover;
2. construct the canonical fused current on that operator;
3. prove its kernel membership; and
4. prove the isometric Mellin/Xi/Weyl--DtN response-preservation theorem.

Gate K4 has not begun.

