# Wave K6.2 structural commutation: compiled stop condition

Date: 2026-08-11  
Status: **K6.2 entered; honest bicommutation compiled; requested diagonal
intertwiner square disproved for the K6.1 range; K6.3 not opened**

Follow-up status: this obstruction remains a compiled firewall against the
static root-only range.  The approved depth-indexed repair is compiled and
audited in `33_WAVE_K62_DYNAMIC_ORBIT_CLOSURE.md`; it does not remove or
weaken the counterexample recorded here.

## 1. Exact maps audited

The continuous transport is the existing bounded logarithmic theta-profile
translation:

```lean
continuousDuhamelScaleTransport (a : ℝ) :
  ContinuousThetaCAPCoefficientHilbert →L[ℂ]
    ContinuousThetaCAPCoefficientHilbert
```

It is definitionally the continuous-linear form of
`thetaProfileLogShiftEquiv a`.

The collared topological transport is the already compiled literal face
substitution:

```lean
collaredAPTopologicalInflationLinear :
  CollaredAPSourceProfileState →ₗ[ℂ] CollaredAPSourceProfileState
```

It acts on the 180 collared face coordinates with the exact integer
`collaredSubstitution2Integral` coefficients. It does not translate the
continuous coefficient profile stored at a face.

The K6.1 synthesis is the seed insertion:

```lean
collaredDuhamelSynthesis :
  ContinuousThetaCAPCoefficientHilbert →L[ℂ]
    CollaredAPSourceProfileState
```

Its range consists of profiles supported at the authenticated phase-5 parent
face.

## 2. What does commute

The new K6.2 module constructs bounded fibrewise Duhamel transport on all
180 faces and proves, first at one child coordinate and then globally,

```text
T_face(a) (S_col state) = S_col (T_face(a) state).
```

It then proves this identity at every stationary hierarchy depth.  The
source synthesis is also natural for fibre transport:

```text
J_seed (T_Duhamel(a) profile) = T_face(a) (J_seed profile).
```

Combining the two gives the all-depth commuting rectangle

```text
S_col^n (J_seed (T_Duhamel(a) profile))
  = T_face(a) (S_col^n (J_seed profile)).
```

The same theorem is specialized to the fixed affine theta-source profile.
The source remains a non-erased typed port; no homogeneous or zero-source
replacement is made.

Every orientation frame, chiral transition, incident side, and substitution
coefficient remains inside the pre-existing collared face operator. No
adjustable scalar is introduced.

## 3. Why the requested diagonal square fails

The original K6.2 target was

```text
J_seed ∘ T_Duhamel = S_col ∘ J_seed.
```

The authenticated phase-5 child gives a direct counterexample for every
nonzero coefficient profile.

The compiled facts are:

```text
(S_col (J_seed profile)) primaryChild = profile,
(J_seed (T_Duhamel(a) profile)) primaryChild = 0.
```

The first equality uses the exact theorem that the selected child refines
the selected parent with integer coefficient `1`.  The second uses the fact
that K6.1 synthesis is supported only at the parent face, and the child and
parent are distinct.

Therefore:

```lean
not_collaredDuhamelSynthesis_scaleTransport_eq_topologicalInflation
```

proves the requested diagonal square is false for every nonzero profile and
every scale parameter.

## 4. Why the inverse form is not currently well-typed

`collaredToDuhamelIntertwiner` has domain
`PhysicalCollaredDuhamelSpace`, the range of the seed synthesis.  One
substitution of a nonzero seed leaves that range:

```lean
collaredAPTopologicalInflation_seed_not_mem_physicalRange
```

The stronger theorem

```lean
no_collaredAPTopologicalInflation_endomorphism_on_K61_range
```

proves that no endomorphism of the K6.1 physical space can have underlying
map equal to literal collared substitution.  Hence

```text
I (S_col x) = T_Duhamel (I x)
```

cannot presently be stated using the K6.1 `I`: `S_col x` lacks the required
range-membership proof.

This does not invalidate K6.1's bounded seed synthesis or its inverse on the
seed range.  It proves that K6.1's range is not the stationary orbit space
needed by K6.2.

## 5. Smallest honest repair

Before retrying the diagonal intertwiner, construct a graded physical orbit
carrier with one space per depth:

```text
P_n = range (S_col^n ∘ J_seed).
```

Then provide:

1. a bounded, structurally authenticated analysis map on each `P_n` (or a
   shallow graph carrier retaining the unique coefficient profile);
2. the transition `P_n → P_(n+1)` induced by literal collared substitution;
3. a primitive tile/log-scale incidence theorem saying how that transition
   acts on the continuous Duhamel profile; and
4. generator and all-depth squares for those depth-indexed maps.

Item 3 is load-bearing.  The compiled bicommutation theorem only says that
topological substitution and fibre translation are independent commuting
actions.  It does not identify one action with the other.  Defining the
depth-indexed synthesis with compensating inverse shifts solely to force the
square would assume the desired coupling and is therefore forbidden.

## 6. Verification

Production:

- `EEPRH/AnalyticEEP/NativeCanonicalEulerCollaredAPDuhamelCommutationK62.lean`

Focused audit:

- `EEPRH/Tests/NativeCanonicalEulerCollaredAPDuhamelCommutationK62Audit.lean`

Build result:

- production plus audit: **4,147 jobs**, successful;
- complete `EEPRH` umbrella: **4,613 jobs**, successful;
- load-bearing `#print axioms`: exactly
  `propext`, `Classical.choice`, and `Quot.sound`;
- no `sorry`, `axiom`, `admit`, `native_decide`, Xi-zero premise,
  admission premise, critical-line predicate, or RH theorem appears in the
  new production source.

At the point of this audit, Gate K6.2 was not closed: it was stopped at a
compiled finite-support obstruction.  Audit 33 records the subsequently
compiled depth-indexed repair.  K6.3 remains unopened.
