# Wave K6.1 coherent physical-synthesis closure

Date: 2026-08-11

## Verdict

K6.1 is closed on the authenticated coherent physical range.  The earlier
phase-5-only noninjectivity result remains true on the larger unrestricted
occurrence product and is retained as a firewall.  K6.2 has not been opened.

The correction is a domain correction, not a scalar repair.  A canonical
Duhamel state does not assign unrelated profiles to every legal Hat
occurrence.  One complete continuous coefficient profile is propagated
coherently through the profile-faithful Hat isometry.  The same coefficient
is independently inserted at the authenticated collared phase-5 seed and
then propagated by the already verified 180-face collared substitution.

## Factored construction

`k61CoherentPositiveOccurrenceSynthesis` is the composition of three
previously authenticated bounded maps:

1. `thetaProfileHatJ 1`, which produces the complete legal occurrence
   current isometrically;
2. `thetaProfileArithmeticScaleRoleTransport 0 .archimedean .boundary`,
   which supplies the structural role phase; and
3. `positiveThetaProfileOccurrenceCLM 0`, which supplies the positive CAP
   metric.

Lean proves this composition injective.  There is no coordinate lookup,
piecewise case table, adjustable scalar, or parameter in the map.

Lean also proves the direct separation theorem
`k61ConcreteAlternateOccurrenceVector_not_mem_coherentRange`: the concrete
stationary-`H`, slot-one vector from the earlier kernel counterexample does
not belong to the coherent physical range.  Its authenticated slot-zero
coordinate is zero, while a coherent nonzero profile has a nonzero
slot-zero coordinate forced by the positive PF weight and the unitary role
character.  Thus the repair is machine-checked as an exclusion, not merely
described as a change of domain.

`collaredDuhamelSynthesis` is the bounded linear singleton insertion at the
already authenticated phase-5 collared face.  It targets the complete
`CollaredAPSourceProfileState`, whose indices retain all 15 contact states,
six orientation frames, and two incident sides.  Lean proves:

```text
Function.Injective collaredDuhamelSynthesis

sum_face ||collaredDuhamelSynthesis profile face||^2 = ||profile||^2

||collaredDuhamelSynthesis|| <= 1
```

Thus the structural norm constant is exactly `1`, independent of every
spectral parameter.

## Physical range and inverse

`PhysicalCollaredDuhamelSpace` is the linear range of the collared
synthesis.  `collaredDuhamelAnalysis` is the bounded read at the
authenticated seed face, restricted to that range.  The theorem
`collaredDuhamelAnalysis_synthesis` is an exact left-inverse identity.

`collaredToDuhamelIntertwiner` composes this inverse with the coherent
occurrence synthesis.  Its synthesis theorem reconstructs the full legal
occurrence current exactly.

This does not claim a total map from every independently variable
`LegalPatch 2` coordinate to a collared face.  Current authenticated data do
not define such a map, and the phase-5 kernel theorem proves that simply
reading one coordinate is insufficient.  The physical domain is the
coherent range, as required by the K6 plan.

## Three-port preservation

The production module uses flat structures for the three coefficient and
collared ports.  It proves separately that:

- the scale port is coherent synthesis of the translated complete energy
  profile;
- the boundary-return port is coherent synthesis of the scalar-multiplied
  complete energy profile; and
- the affine theta-source profile is inserted into the collared carrier as
  its own third port.

The three canonical K6.0B port fields are then identified exactly with
these three reads.  The source is not collapsed into either homogeneous
transport channel.

## Engineering guardrails

- no monolithic 180-case `match` or nested `if` was introduced;
- all maps are named linear/isometric/continuous-linear factors;
- chiral phases remain in the existing role-transport and collared
  substitution maps, not in a hand-adjusted scalar;
- the fused carrier is a flat coefficient space plus explicit range
  predicate, not a deeply dependent face subtype; and
- the older unrestricted-product counterexample remains imported and
  compiled.

## Compilation and axiom audit

- production target: 4,145/4,145 jobs, success;
- focused audit target: 4,146/4,146 jobs, success;
- complete `EEPRH` umbrella: 4,611/4,611 jobs, success;
- every audited declaration: `propext`, `Classical.choice`, `Quot.sound`;
- no `sorry`, `admit`, project `axiom`, `native_decide`, Xi-zero premise,
  admission premise, critical-line definition, or RH theorem occurs.

Files:

- `EEPRH/AnalyticEEP/NativeCanonicalEulerCollaredAPDuhamelCoherentPhysicalSynthesisK61.lean`;
- `EEPRH/Tests/NativeCanonicalEulerCollaredAPDuhamelCoherentPhysicalSynthesisK61Audit.lean`.
