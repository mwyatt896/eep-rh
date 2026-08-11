# Xi-zero main Stokes local-incidence feasibility gate

## Verdict

The requested root/first-step feasibility calculation is now compiled.  It
does **not** expose a missing orientation sign or a finite boundary remainder
that can already be telescoped.  It exposes a carrier mismatch one step
earlier.

There are two independent indices in the present construction:

```text
analytic cutoff radius r       (used by canonicalXiZeroMainStokesGap)
collared AP refinement depth n (used by the 180-face orbit)
```

The theorem
`canonicalXiZeroMainStokesGapAt_root_eq_firstDepth` proves that changing only
the collared depth from `0` to `1` leaves the analytic-radius gap
definitionally unchanged.  Therefore a depth-0/depth-1 comparison cannot by
itself produce the proposed boundary coboundary.

## Exact root/first-positive-radius footprint

The affine source has a genuine bifurcation at the analytic cutoff:

```text
radius 0:  source cutoff = 0 in L²
           K6.4 source occurrence lies in the coherent K6.1 range

radius 1:  source cutoff ≠ 0
           K6.4 source occurrence does not lie in that coherent range
```

The second statement is not a failed search.  Lean proves the general
theorem that every nonzero singleton stationary-H source seed is outside the
coherent range obtained by refining one complete coefficient profile through
all legal Hat children.  At the alternate legal H child, the singleton seed
is zero while every nonzero coherent refinement has a strictly positive
structural child weight.  The actual cross-role source is nonzero at every
positive radius; a fixed parameter-independent CAP-coordinate recovery map
proves this without a Xi-zero premise.

Consequently, the K6.1 collared-to-Duhamel analysis of the source and the
K6.4 source occurrence used in the mixed metric are not the same occurrence
current.  Both live in the same ambient Hilbert type, but only the former is
in the coherent linear Hat range.  A single 180-face coordinate expansion
cannot identify them without adding a new theorem.

## Required repair

The next honest construction is a **source-aware affine orbit**, not an
assertion that the source belongs to the existing linear coherent range.
It must provide, from primitive collared-Hat incidence:

1. a fixed affine source cocycle placing the stationary-H source seed and
   the refined Duhamel occurrence in one depth-indexed carrier;
2. a forgetful theorem back to the already compiled K4/K5 collared AP
   equations;
3. preservation of the cross-role Green pairing and the fixed theta-source
   port;
4. a finite identity showing that the cocycle remainder is an oriented
   collared boundary coboundary;
5. a telescoping/endpoint estimate proving that remainder tends to zero.

Only after (1)--(4) is the proposed local Stokes ledger well typed.  The
existing endpoint Cauchy--Schwarz theorem can then discharge the separate
endpoint polarization term.

## Stop condition

No constructor of
`HasCanonicalXiZeroOrientedAsymptoticStokesClosure`, no critical-line law,
and no RH theorem is introduced here.  Forcing the singleton source into the
linear coherent range would contradict the compiled positive-radius
non-membership theorem.  Replacing the missing affine cocycle by a structure
field would merely rename the unproved incidence law.

## Files

- `EEPRH/AnalyticEEP/NativeCanonicalEulerXiZeroMainStokesLocalIncidenceGate.lean`
- `EEPRH/Tests/NativeCanonicalEulerXiZeroMainStokesLocalIncidenceGateAudit.lean`

The production and focused-audit targets build successfully in **4,156**
and **4,157** jobs.  All nine printed declarations use exactly `propext`,
`Classical.choice`, and `Quot.sound`.  The complete `EEPRH` umbrella succeeds
in **4,627** jobs.
