# Xi-zero affine source orbit and two-clock audit

## Status

The source-aware affine carrier is compiled.  It repairs the positive-radius
range mismatch without identifying the stationary-H theta source with a
coherent K6.1 occurrence.

This wave does **not** construct the final oriented Stokes telescope or prove
RH.  It isolates the exact additional theorem that such a telescope needs.

## Constructed carrier

`SourceAwareAffineOrbitCurrent sigma tau depth` is a flat three-field record:

1. the complete shallow K4/K5 current;
2. a K6.2 coherent collared orbit for the parameter-dependent Duhamel defect;
3. the independent K6.4 stationary-H affine source occurrence.

The two occurrence tracks are subtracted only after both have entered the
same positive CAP occurrence Hilbert space.  No inverse places the K6.4 source
inside the K6.1 coherent range, which would contradict the compiled
positive-radius non-membership theorem.

## Compiled foundational results

- the depth-zero source read is exactly
  `canonicalK64PositiveThetaSourceOccurrence`;
- forgetting affine data recovers the complete canonical K4 record;
- the forgotten record lies in the exact K4 kernel;
- the induced K5 physical-kernel state equals the existing canonical K5
  state;
- the coherent Duhamel read and the K6.4 affine source are projections of one
  canonical record;
- their source-aware difference has the exact expected normal form.

## Decisive two-clock calculation

The carrier has two independent natural-number indices:

- `depth` is collared AP substitution depth;
- `radius` is analytic theta cutoff radius.

The literal K6.2 vertical transition changes only `depth`.  The affine source
is stationary under that transition, and positive occurrence analysis of the
coherent orbit recovers the same coefficient profile.  Therefore the entire
vertical affine cocycle is exactly zero.

By contrast, the horizontal radius cocycle is

```text
(Duhamel(r+1) - source(r+1)) - (Duhamel(r) - source(r)).
```

It is independent of collared depth but is not identified with the zero
vertical cocycle.

## Exact remaining theorem

The requested oriented boundary telescope needs a primitive **cross-clock
incidence law**.  It must relate the analytic-radius increment above to an
oriented collared-Hat boundary coboundary on an authenticated bi-indexed
carrier.  Existing K6.2 substitution naturality advances only the vertical
depth clock and cannot prove this law by itself.

Accordingly, the following claims remain open and were not introduced as
structure fields or assumptions:

1. the horizontal radius cocycle is an oriented collared boundary
   coboundary;
2. that horizontal coboundary telescopes strongly to zero;
3. the resulting main Stokes gap closes;
4. the asymptotic Stokes closure and unconditional RH theorem follow.

## Files

- `EEPRH/AnalyticEEP/NativeCanonicalEulerXiZeroAffineSourceOrbit.lean`
- `EEPRH/Tests/NativeCanonicalEulerXiZeroAffineSourceOrbitAudit.lean`

