# Wave K6.1 physical-synthesis stop-condition audit

Date: 2026-08-11

> Follow-up status: this obstruction remains valid for the unrestricted
> occurrence product, but K6.1 has since been closed on the smaller
> authenticated coherent physical range.  See
> `audit/31_WAVE_K61_COHERENT_PHYSICAL_SYNTHESIS_CLOSURE.md`.  Nothing in the
> follow-up invalidates the kernel witness recorded here.

## Verdict

The K6.1 stop condition is triggered. The K6.0C certificate determines a
genuine bounded complex-linear synthesis at one authenticated phase-5
occurrence, but it does **not** determine an injective synthesis on the full
positive continuous occurrence space. Lean now contains a concrete nonzero
kernel vector supported at a second exact legal stationary-`H` occurrence.

Therefore `PhysicalCollaredDuhamelSpace` and its bounded inverse have not
been defined. K6.2 has not been opened. This is not a proof that no future
global synthesis can exist; it proves that the currently authenticated
one-generator data are insufficient and that extending them by arbitrary
coordinates or a chosen Hilbert basis would be unsound.

## The bounded map that current data actually determine

The compiled map `k61Phase5OnlySynthesis` is the composite of three existing
bounded maps:

1. `PiLp.proj` reads the K6.0C stationary-`H`, slot-zero occurrence;
2. `continuousThetaCAPPositiveProjection` recovers the native two-channel
   coefficient profile from its positive four-channel lift; and
3. `ContinuousLinearMap.single` inserts that profile at the authenticated
   phase-5 collared face.

It is a bona fide

```text
PositiveThetaProfileOccurrenceHilbert 0 ->L[Complex]
  CollaredAPSourceProfileState
```

and `norm_k61Phase5OnlySynthesis_le` gives an explicit operator-norm bound
from the norms of those three structural factors. There is no spectral
parameter, hierarchy-depth parameter, Xi-zero premise, or arbitrary scalar
in the map.

## Exact kernel witness

`k61AlternateContinuousOccurrenceAddress` is the same stationary-`H` parent
with typed child slot one. Lean proves both its exact one-step address and
its inequality with the K6.0C slot-zero address.

The vector `k61AlternateOccurrenceVector value` is the `PiLp` singleton at
that legal slot-one occurrence. For a nonzero fibre it is nonzero, while
`k61Phase5OnlySynthesis_alternate_eq_zero` proves its synthesis is zero.

The witness fibre is not an abstract basis vector. It is the existing fused
theta source at fixed radius one, promoted by the already-injective positive
CAP embedding. Lean proves both coefficient and positive lifts nonzero.
Consequently:

```text
not_injective_k61Phase5OnlySynthesis :
  not Function.Injective k61Phase5OnlySynthesis
```

The bundled theorem `k61PhysicalSynthesisObstructionCertificate` records
legality, distinctness, boundedness, and noninjectivity.

## Why this is the required stop

The continuous occurrence index remembers a legal Hat substitution path,
but not the full two-tile collar/contact state, ambient frame, and incident
side stored by `CollaredAP2FaceGenerator`. K6.0C authenticates that extra
data for one occurrence only. The repository does not currently contain a
global relation assigning every physically occupied continuous occurrence
of the scale, return, and source ports to its collared face while commuting
with refinement.

Reading only the one authenticated occurrence loses the other legal
coordinates. Assigning them to faces arbitrarily would be exactly the
forbidden basis/collar choice. Restricting the domain to the one-coordinate
subspace would avoid this kernel but would first require proofs that all
three canonical ports lie in that subspace; the present scale and return
profiles are occurrence-refined currents, so that restriction is not
available by definition.

## Smallest honest repair before resuming K6.1

Add a global collar-aware occurrence crosswalk derived from physical Hat
incidence. It must provide, without spectral parameters:

1. a typed collar-aware continuous occurrence index retaining legal patch,
   contact state, frame, and side;
2. projections to both `hierarchySystem.LegalPatch 2` and
   `CollaredAP2FaceGenerator`;
3. refinement compatibility with the continuous occurrence transport and
   `collaredSubstitution2Integral`;
4. lifts of the canonical scale, boundary-return, and fixed affine source
   ports to that one carrier; and
5. a finite multiplicity/measure theorem giving a positive,
   parameter-independent norm constant.

After those five facts compile, K6.1 can define synthesis by summing the
authenticated fibres over the crosswalk, prove injectivity on its physical
range, normalize the structural constant, and construct the bounded inverse.

## Compilation and axiom audit

- production target: 4,144/4,144 jobs, success;
- focused audit target: 4,145/4,145 jobs, success;
- full `EEPRH` umbrella target: 4,609/4,609 jobs, success;
- audited axiom envelope: `propext`, `Classical.choice`, `Quot.sound` only;
- no `sorry`, `admit`, project `axiom`, `native_decide`, Xi-zero premise,
  admission premise, critical-line definition, or RH theorem occurs.

Files:

- `EEPRH/AnalyticEEP/NativeCanonicalEulerCollaredAPDuhamelPhysicalSynthesisK61Obstruction.lean`;
- `EEPRH/Tests/NativeCanonicalEulerCollaredAPDuhamelPhysicalSynthesisK61ObstructionAudit.lean`.
