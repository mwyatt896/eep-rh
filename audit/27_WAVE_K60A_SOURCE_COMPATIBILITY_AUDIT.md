# Wave K6.0A source-compatibility audit

Date: 2026-08-11

## Scope

This audit covers only Wave K6.0A.  It does not define the K6 fused current,
construct the collared-to-Duhamel intertwiner, enter continuous completion,
or invoke the RH suffix.

## Compiled facts

The production module proves:

1. the canonical fused theta source at cutoff radius `n` is independent of
   `(sigma,tau)`;
2. the source remains independent after any number of collared hierarchy
   refinements;
3. the K4 parent/child source defect and its K5 physical-kernel packaging are
   independent of `(sigma,tau)`;
4. the finite Duhamel scale defect is definitionally built from the centered
   theta--Mellin multiplier of the same cutoff;
5. the norm of that multiplier is exactly `hierarchyMultiplier (sigma,tau)`;
   and
6. any single fixed linear map satisfying the old draft `canonicalDefect`
   equation for all parameters forces the Duhamel defects at a fixed depth
   to be equal for all parameters.

The last item is deliberately one-way.  No theorem here asserts that two
Duhamel defects are unequal, so this is not a formal nonexistence proof for
the draft bridge.  It is an exact proof of the compatibility condition any
such bridge would have to satisfy.

## Architectural consequence

The K4/K5 collared source coordinate is a fixed affine theta source.  The
Duhamel target also carries parameter-dependent centered Mellin transport.
Therefore K6.0B must not ask a fixed map of the source coordinate alone to
manufacture the complete Duhamel defect.  The shallow fused current must
retain at least these two typed pieces separately and make the eventual
intertwining equation a theorem of the physical carrier.

## Verification

Production target:

```text
lake build EEPRH.AnalyticEEP.NativeCanonicalEulerCollaredAPDuhamelSourceCompatibilityK60A
Build completed successfully (4141 jobs).
```

Focused audit:

```text
lake build EEPRH.Tests.NativeCanonicalEulerCollaredAPDuhamelSourceCompatibilityK60AAudit
Build completed successfully (4142 jobs).
```

The audit runs `#check` and `#print axioms` on the source-independence,
multiplier-exposure, rigidity, and certificate declarations.  Every printed
axiom set is exactly:

```text
[propext, Classical.choice, Quot.sound]
```

Umbrella integration:

```text
lake build EEPRH
Build completed successfully (4603 jobs).
```

No `sorry`, `admit`, project axiom, Xi-zero premise, critical-line premise,
or `RiemannHypothesis` premise occurs in the production construction.

## Gate status

- K6.0A: complete.
- K6.0B: not entered.
- K6.1--K6.5: not entered by this wave.
