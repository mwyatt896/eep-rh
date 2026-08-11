# Audit 43: augmented affine stationary-H path transport (Gate A4)

## Result

Gate A4 is closed at the authenticated **generator-local transport** level.
The three primitive reverse-side stationary-H paths have exact right-child
slots `[2, 0, 1]` and exact sixfold frames `[5, 3, 1]`.  Their raw legal
occurrences are not equal.  In particular, the old arithmetic-role transport
is diagonal in occurrence support and cannot establish path independence by
itself.

The new module constructs the finite coordinate permutation which sends each
selected legal H-child occurrence to the published stationary-H source
coordinate.  It reindexes the complete CAP coefficient profile as one flat
multi-port object; no scale, return, or affine-source coefficient is changed
or separately renormalized.  After that reindexing, the existing boundary-role
transport and positive CAP promotion give the literal compiled A3 boundary
read for every path.

The exact common-rigid normalization of the primitive pointed pairs also gives
the same oriented left-F seam read for all three paths.  Consequently the
bundled generator-local global read

```text
(oriented common-frame seam, complete positive multi-port boundary profile)
```

is path-independent.

## Deliberate non-identifications

The theorem does not identify the raw occurrences or erase collar memory.
The recurrent contact ledgers are

```text
orientation 5: [{ leftStep := 4, rightStep := 5, edge := X }]
orientation 3: [{ leftStep := 4, rightStep := 5, edge := X }]
orientation 1: [{ leftStep := 4, rightStep := 8, edge := X }].
```

Lean proves that the orientation-5 and orientation-1 ledgers differ.  It also
proves a no-go theorem: a read that changes only the global frame while
retaining every local contact address cannot make all three paths equal.
Thus the successful A4 statement is an explicit occurrence permutation plus
common-frame seam transport, not a bare phase scalar and not a raw-collar
equality.

## Remaining qualification

The primitive pair table still does not provide a completed physical
hull/fractile crosswalk packaging this generator-local permutation as the
rectangular collared refinement map.  Therefore this audit does **not** claim:

- full 180-face / 2,430-edge refinement naturality;
- a bounded continuous transport operator or an operator-norm estimate;
- physical hull/fractile promotion of the local permutation;
- the cross-clock incidence law, its telescope, or RH.

Those obligations begin at Gate A5.  This separation is essential because the
full A/B contact memories remain distinct even though their transported global
seam and multi-port boundary reads agree.

## Files

- `EEPRH/AnalyticEEP/NativeCanonicalEulerXiZeroAugmentedAffinePathTransportA4.lean`
- `EEPRH/Tests/NativeCanonicalEulerXiZeroAugmentedAffinePathTransportA4Audit.lean`

## Verification

The focused production-and-audit build completes in **4,161 jobs**.

All printed load-bearing declarations use subsets of exactly:

```text
propext, Classical.choice, Quot.sound
```

The finite path/contact calculations use kernel-reduced `decide`, not
`native_decide`.  A source scan finds no `sorry`, `admit`, project `axiom`, or
`native_decide` token in either new file.

The complete `EEPRH` umbrella succeeds in **4,635 jobs**.
