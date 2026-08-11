# Wave K6.0B shallow fused carrier audit

Date: 2026-08-11

## Scope

This bounded wave implements only the shallow fused current and its exact K4
forgetful square.  It does not construct the K6 synthesis operator, prove an
inverse limit, enter K6.0C, or claim RH.

## Production interface

The production module is
`EEPRH/AnalyticEEP/NativeCanonicalEulerCollaredAPDuhamelShallowCarrierK60B.lean`.

`CollaredDuhamelCurrent sigma tau` is a shallow record with these independent
coordinates:

- the finite fused cutoff;
- parent, child, defect, and fixed theta-source collared face profiles;
- the complete role-labelled collared face profile;
- the continuous scale port; and
- the continuous boundary-return port.

None of the individual face coordinates is a nested `Subtype` or `Sigma`.
The physical equations are kept in the separate proposition
`IsPhysicalCollaredDuhamelCurrent`.

## Exact K4 recovery

`collaredDuhamelForgetK4` drops only the additional theta-source and two
continuous-port fields.  The named theorem `forget_K4` proves that applying
this map to the canonical shallow state returns the existing
`canonicalFaceDrivenCollaredAPK4Current` as an equality of full records.

For an arbitrary shallow state satisfying the physical predicate,
`faceDrivenCollaredAPK4_forget_eq_zero` proves all five existing K4 rows:

1. source stationarity;
2. hierarchy balance;
3. collared face refinement;
4. cross-role naturality; and
5. the dependent face-driven cellular boundary row.

The carrier is not truncated.  `collaredDuhamel_face_card` and
`collaredDuhamel_edge_card` prove 180 faces and 2,430 edges by explicit
finite-cardinal simplification, avoiding the native-decision axiom used by
an older convenience theorem.

## Preserved reads

The canonical parent projection reuses the previously authenticated K3/K4
read maps.  The module proves exact preservation of:

- the paired Mellin integral;
- native Xi;
- the source-aware DtN boundary response; and
- the finite fixed-source Weyl denominator.

These are preservation theorems, not a new analytic identification.

## Verification

Focused targets:

- production: 4,142 jobs, success;
- audit: 4,143 jobs, success;
- complete `EEPRH` umbrella: 4,605 jobs, success.

The focused audit checks the carrier, physical predicate, canonical state,
forgetful square, full K4-kernel theorem, dimension theorems, preserved reads,
and aggregate certificate.  Every `#print axioms` result is exactly:

```text
[propext, Classical.choice, Quot.sound]
```

Source scanning finds no `sorry`, `admit`, project `axiom`, Xi-zero premise,
admission premise, or critical-line definition in the production or audit
module.

## Honest boundary

The forgetful map is not called a type equivalence: the shallow carrier has
additional continuous and source coordinates.  What is proved is the exact
statement required for K6.0B—forgetting those coordinates returns the full
K4 current and equations.  Generator-level synthesis feasibility is the
next planned wave, K6.0C, and remains unopened.
