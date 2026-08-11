# Wave 83 Gate K3: collared `K_cross` closure

## Scope

This pass closes Gate K3 only. It does not run the Gate-K4 anti-diagonal
test, prove a positivity theorem, specialize to a Xi zero, prove a
critical-line statement, or prove RH.

## Constructed carrier and operator

The implementation is
`EEPRH/AnalyticEEP/NativeCanonicalEulerCollaredAPKCrossClosure.lean`.
It works on the previously compiled collared AP two-complex:

- 180 collared face generators;
- 2,430 collared edge generators;
- the exact 15-state contact fibre and sixfold common frame;
- the integral collared cellular boundary; and
- the forgetful chain map to the raw AP complex.

The Hilbert-valued source, role, and edge profile spaces are indexed by
these collared generators. The source refinement is the literal collared
face substitution. The role transport multiplies each source coefficient
by the forced quotient character

```text
chi_role(child) * star(chi_role(parent)).
```

No `sigma`, `tau`, Xi value, desired sign, or auxiliary scalar correction
appears in either structural operator.

The graph operator has exactly three rows:

```text
thetaSourceAwareIncidence(canonical tile current)
roleProfile - J_inc(sourceProfile)
edgeProfile - partial_2^coll(sourceProfile).
```

The canonical current carries the already authenticated fused theta cutoff,
the collared source profile obtained by refining the phase-5 singleton, and
the exact graph values of the role and cellular rows.

## Proved theorems

The principal exported results are:

- `canonicalPhase5CollaredAPFace_state`;
- `collaredAPCrossRoleIncidence_substitution_naturality`;
- `collaredAPCrossRoleIncidence_substitution_naturality_iterate`;
- `canonicalCollaredAPSingleton_energy`;
- `collaredAPFusedKCross_canonical_eq_zero`;
- `collaredAPFusedMellinRead_canonical`;
- `collaredAPFusedXiRead_canonical`;
- `collaredAPFusedDtNRead_canonical`;
- `collaredAPFusedPhysicalBoundaryRead_canonical`;
- `collaredAPFusedFiniteWeylRead_canonical`; and
- `collaredAPKCrossK3ClosureCertificate`.

The root insertion is exactly energy-isometric. The closed-form incidence
intertwines collared substitution at every finite depth. The canonical
current lies exactly in the graph kernel. Mellin, Xi, mixed source-aware
DtN, and the physical role-scale boundary are unchanged by passing to the
memory-rich collar fibre. The finite fixed-source Weyl denominator is also
carried through unchanged.

The Weyl statement is deliberately only preservation. This pass does not
identify that independent denominator with the theta counterterm; doing so
would be a separate operator-realization theorem.

## Verification

The verification commands and results were:

```text
lake build EEPRH.AnalyticEEP.NativeCanonicalEulerCollaredAPKCrossClosure
Build completed successfully (4109 jobs).

lake build EEPRH.Tests.NativeCanonicalEulerCollaredAPKCrossClosureAudit
Build completed successfully (4110 jobs).

lake build EEPRH
Build completed successfully (4595 jobs).
```

The focused audit is
`EEPRH/Tests/NativeCanonicalEulerCollaredAPKCrossClosureAudit.lean`.
For the K3 closure certificate and all analytic preservation theorems,
`#print axioms` reports only:

```text
[propext, Classical.choice, Quot.sound]
```

The finite phase-5 seed equality reports only:

```text
[propext, Quot.sound]
```

No project axiom, `sorry`, `admit`, Xi-zero premise, admission predicate,
critical-line law, or RH theorem is used.

## Exact next boundary

Gate K3 is closed. Gate K4 remains unopened. The next independent gate is
the decidable finite anti-diagonal exclusion on the exact collared kernel.
Only after that check succeeds may the project derive the positive
restricted DtN/Green--Schur identity and enter the already formalized
completion/reflection suffix.
