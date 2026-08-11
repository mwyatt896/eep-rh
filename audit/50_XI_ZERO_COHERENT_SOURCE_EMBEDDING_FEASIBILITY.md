# Audit 50: coherent affine-source embedding feasibility

## Result

The carrier redesign required by the Gate-A10 stop condition now has a
compiled structural foundation.  The old singleton source occurrence is not
modified or silently reinterpreted.  A new, separately named source sequence
uses the actual finite cross-role source profile and passes it through the
existing coherent K6.1 Hat synthesis.

The redesign removes the alternate-H support obstruction at every positive
finite radius while preserving the compiled K4/K5 carrier definitionally.
It does not yet prove the new full-radius source limit.

## Canonical coherent embedding

The map

```text
coherentSourceOccurrenceEmbedding
```

is exactly `k61CoherentPositiveOccurrenceSynthesis`.  Thus one complete
finite source profile is:

1. refined through every legal Hat child by `thetaProfileHatJ 1`;
2. transported by the fixed archimedean-to-boundary role character; and
3. promoted occurrencewise into the positive CAP metric.

No basis, lookup table, free scalar, spectral normalization, or desired
limit vector enters the definition.  The map is injective by the existing
K6.1 theorem.

## Flat independent carrier

`CoherentSourceAugmentedCurrent` is a new wrapper containing:

- the existing `AugmentedAffineEdgeCurrent`; and
- the derived coherent positive occurrence read.

`IsPhysicalCoherentSourceAugmentedCurrent` is a separate proposition forcing
that read to equal the coherent synthesis of the exact stationary-H source
profile already stored in the old augmented current.  No existing K3--K6
record is changed.

Both stored fields elaborate in `Type 0`, so the proposed universe guard was
checked but no `ULift` was necessary.  Adding one would only have weakened
the definitional projection property.  The legacy augmented carrier is the
literal first field of the flat wrapper.

## K4/K5 compatibility

Forgetting the coherent field returns the existing augmented forgetful map
literally.  Lean proves:

```text
coherentSourceForgetK4 canonical = canonical K4 current
faceDrivenCollaredAPK4 (coherentSourceForgetK4 physical) = 0
coherentSourceForgetK5 canonical = canonical K5 kernel state.
```

Hence the 180-face and 2,430-edge equations remain exactly the compiled
equations, rather than merely isomorphic copies.

## Alternate-H support

The finite cross-role source profile is nonzero at every positive analytic
radius.  The coherent Hat synthesis has a strictly positive refinement
weight at the authenticated alternate stationary-H child and a unit-norm
role character.  Therefore the redesigned finite source occurrence has a
nonzero alternate-H coordinate at every positive radius.

The old singleton occurrence has zero at that coordinate.  Lean consequently
proves that the two finite source realizations are genuinely unequal for
every positive radius.  This is the intended carrier redesign, not a rewrite
of the old definition.

## Remaining gate

Removing the support obstruction is necessary but not sufficient for the
A9 endpoint limit.  The next wave must compare the complete finite source
profiles with the completed Duhamel memory in the coefficient Hilbert space.
No convergence, Stokes closure, critical-line result, or RH theorem is
claimed here.

## Verification

- Focused production-and-audit build: successful, **4,168 jobs**.
- Complete `EEPRH` umbrella build: successful, **4,649 jobs**.
- Printed load-bearing declarations use only `propext`, `Classical.choice`,
  and `Quot.sound`.
- No `sorry`, admission, arbitrary coordinate choice, or new carrier axiom is
  introduced.

## Files

- `EEPRH/AnalyticEEP/NativeCanonicalEulerXiZeroCoherentSourceEmbedding.lean`
- `EEPRH/Tests/NativeCanonicalEulerXiZeroCoherentSourceEmbeddingAudit.lean`
- `audit/50_XI_ZERO_COHERENT_SOURCE_EMBEDDING_FEASIBILITY.md`
