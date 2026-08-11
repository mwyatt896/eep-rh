# Xi-zero primitive cross-clock incidence feasibility gate

## Status

The literal horizontal 180-face increment and its 2,430-edge collared
boundary coboundary are compiled.  The first-radius occurrence equation was
then tested against every boundary read which factors through the existing
K6.1 coherent synthesis.

The result is a theorem-level obstruction: **no such coherently factorized
read can satisfy the cross-clock incidence law at radius zero**.

The final oriented telescope and unconditional RH theorem remain open.

## Constructed finite objects

For fixed spectral parameters, analytic radius, and collared depth:

1. `canonicalCrossClockRadiusFaceIncrement` is the difference between the
   radius-`r+1` and radius-`r` canonical 180-face parent profiles;
2. `canonicalCrossClockRadiusEdgeCoboundary` applies the literal rectangular
   collared boundary to that increment;
3. `CrossClockBoundaryRead` is the correctly typed continuous map from the
   complete 2,430-edge coefficient carrier to the common positive occurrence
   Hilbert space;
4. `CrossClockIncidenceAt` states the desired equality between the read edge
   coboundary and the horizontal affine radius cocycle.

## Exact obstruction

Every canonical finite Duhamel defect belongs to the K6.1 coherent range.
The radius-zero K6.4 source also belongs to that range because it is zero.
The radius-one K6.4 stationary-H source does not belong to the range; this is
the previously compiled alternate-H-child separation theorem.

Linearity therefore proves that the first horizontal affine cocycle

```text
(Duhamel(1) - source(1)) - (Duhamel(0) - source(0))
```

is outside the coherent range.  If it were coherent, rearrangement would put
`source(1)` in the coherent range, contradicting its authenticated
non-membership.

Thus a boundary read of the form

```text
K6.1 coherent synthesis ∘ coefficient-level edge analysis
```

cannot satisfy the primitive cross-clock equation.  This includes the
natural architecture obtainable from the current vertical collared lattice.

## Exact next construction

The missing bridge must contain a genuinely affine stationary-H
edge-to-occurrence channel whose image is not confined to the coherent K6.1
range.  It must be derived from the authenticated collared incidence and the
legal H-child phase data, and must prove at least:

1. its radius-zero edge read equals the noncoherent horizontal affine
   cocycle;
2. it is natural under the vertical collared refinement cocycle;
3. every alternate legal H-child phase gives the same oriented global read;
4. its finite boundary terms telescope in the analytic-radius clock.

No such channel exists in the current repository, and it was not introduced
as an assumed certificate field.

## Verification

- Focused production-and-audit build: **4,159 jobs**, successful.
- Full `EEPRH` umbrella build: **4,631 jobs**, successful.
- Axiom audit for the four principal feasibility theorems:
  `propext`, `Classical.choice`, and `Quot.sound` only.
- Source hygiene: no `sorry`, `admit`, or new `axiom` declarations.

## Files

- `EEPRH/AnalyticEEP/NativeCanonicalEulerXiZeroCrossClockIncidence.lean`
- `EEPRH/Tests/NativeCanonicalEulerXiZeroCrossClockIncidenceAudit.lean`
