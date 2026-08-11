# Remaining spatial Hat-to-EEP gap

## Result of the completion attempt

The source-to-Fold chain now includes:

- exact Hat coordinates and affine maps over `Q(√3)`;
- exact execution of the official 29-placement H/T/P/F recipe;
- a recursive exact `constructMetatiles` interpreter;
- direct kernel certificates that the recursion succeeds through level two
  and preserves the four boundary arities and substitution inventories;
- a general metric proof of nonsingular spatial recovery;
- a proof that full complement recovery is equivalent to excluding bounded
  singular pairs; and
- a finite-defect-automaton theorem reducing that exclusion to a complete
  finite state catalogue with no nonempty deflation cycle.

The ordinary library and the direct certificate both build without
`sorry`, `admit`, `native_decide`, or a custom axiom.

## Exact final theorem

Let `S` be the complete spatial Hat hull. Lean proves

```text
FullComplementRecovery(S)
↔ NoBoundedSingularPair(S).
```

It also proves:

```text
complete encoding of singular pairs into a finite defect automaton
+ no nonempty cycle in that automaton
→ FullComplementRecovery(S).
```

Thus an unconditional `CompleteEEP` for the full Hat hull cannot be produced
without either proving the published bounded-retiling/singular-pair
conjecture or restricting the carrier to nonsingular factor fibres.

## Missing finite data for the automaton

The current authenticated collar transducer has these exact omissions:

1. Seven external-belt image steps lack
   `B3_NEXT_PARENT_ID_FOR_EXTERNAL_BELT_CARRIER`.
2. Seventeen endpoint occurrences lack a complete cyclic B2 vertex star.
3. Thirty-five member edges end at the published panel cut without their
   opposite-side collar.
4. The 51 published panel rows lack an AP-phase-preserving map into generated
   next-level carriers.

The seven unresolved external-belt transition identifiers are:

```text
6762d278241b44ad363cec09
a06c65a0161fdd0e165a9092
f986f59ba731da1f14f38a96
e2f60c3c3369768ad25aef50
0f92d083066fb274cd51efc2
cfcaa2ad5113db22e5b5a4f4
79bd6897bf129868cece6f6a
```

These omissions prevent a proof that the finite state catalogue is
exhaustive. The existing 2,490-Hat uniqueness certificate rules out
retilings only inside that certified patch; it does not supply this
all-collars completeness theorem.

## Commands checked

```sh
lake build EEPRH
lake env lean EEPRH/Tests/RecursiveAffineTowerCertificate.lean
lake env lean EEPRH/AxiomAudit.lean
```

## Honest completion boundary

The nonsingular recovery mechanism and the logical/finite-automaton
reduction are complete. The full-hull singular-pair exclusion is not
complete; it is the same open geometric problem identified in the Hat/Spectre
QECC paper, now reduced to the explicit collar data above.
