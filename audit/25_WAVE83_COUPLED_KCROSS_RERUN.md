# Wave 83: source-aware K-cross revision and K4 rerun

## Scope

This execution implements the requested hierarchy-to-collared cross row,
proves canonical kernel membership, and reruns Gate K4. Gate K5 was not
opened.

## Authenticated coupling

The available memory-rich cellular map sends collared faces to collared
edges, so in the project's chain grading the authenticated operator is
`partial_2^coll`. The hierarchy coupling is its phase-5 face column:

```text
hierarchyEdgeCoupling(profile)
  = partial_2^coll (phase5Singleton profile).
```

No desired sign, spectral parameter, Xi zero, or critical-line condition is
used to select this column.

The revised cellular graph row is

```text
edgeProfile
  - partial_2^coll(sourceProfile)
  - hierarchyEdgeCoupling(childProfile - parentProfile).
```

The expanded analytic current also carries the profile-level
parent/child/source trace. Its canonical zero-parent gauge is built from the
same fused theta source, and Lean proves both profile stationarity and the
complete coupled canonical kernel identity.

## Exact integral K4 results

The exact matrix adds the phase-5 boundary coefficient to the parent column
and its negative to the child column of every cellular row.

Two Booleans were evaluated:

```text
silentAntiDiagonalExcluded           = true
coupledHierarchyAntiDiagonalExcluded = false
```

The first tests the former vector with hierarchy trace `(0,1,-1)` and every
collared coordinate zero. Since the phase-5 boundary column is nonzero, that
particular vector is no longer in the kernel.

The second is the substantive full-kernel test. Lean constructs the forced
lift

```text
hierarchy trace = (0,1,-1)
source profile  = 0
role profile    = 0
edge profile    = hierarchyEdgeCoupling(1)
```

and proves it belongs to the coupled kernel for every integral
source-to-role block. The edge identity block exactly absorbs the new
coboundary.

## Verification

- production target: 4,111 jobs;
- focused audit target: 4,112 jobs;
- umbrella target: 4,597 jobs;
- silent representative Boolean: `true`;
- complete hierarchy-lift Boolean: `false`.

The reported canonical-kernel, exact exclusion, exact lifted-kernel, Boolean,
and packaged-verdict theorems depend only on `propext`, `Classical.choice`,
and `Quot.sound`.

## Consequence

The proposed coupling is valid and removes the blind zero-profile
representative, but it does not close Gate K4. A graph equation with an
unrestricted output transports the hierarchy ghost into that output instead
of excluding it.

Any further K4 construction must independently constrain or eliminate the
forced internal edge lift while preserving the canonical fused current. It
must not define legality by the desired exclusion or import positivity,
Xi-zero location, or RH-strength selection. Gate K5 remains locked.
