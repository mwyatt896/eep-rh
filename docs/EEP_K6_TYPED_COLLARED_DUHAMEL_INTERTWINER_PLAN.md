# Gate K6: typed collared-to-Duhamel intertwiner plan

Status: execution plan, not a proved theorem  
Last updated: 2026-08-11

## 1. Current verified checkpoint

Gate K4 and the finite part of Gate K5 are compiled.

- The physical AP carrier has 180 collared faces and 2,430 collared edges.
- Child edge data is the dependent boundary pushforward of collared face
  substitution; it is not a free edge variable.
- The anti-diagonal ghost is excluded by the exact face-refinement and
  cellular rows.
- The finite two-ended Green--Stokes form satisfies

  ```text
  rootTrace - returnTrace
    = 2 * collaredAPFaceGramEnergy(parentProfile - childProfile)
    >= 0.
  ```

- On the K4 kernel, the stored source profile is exactly the parent/child
  defect.
- The exact K5 target builds in 4,140 jobs. The complete `EEPRH` umbrella
  target builds in 4,601 jobs. The focused axiom audit reports only
  `propext`, `Classical.choice`, and `Quot.sound`.

K6 must identify that verified collared energy with the independently
constructed positive Duhamel energy and then transport it through the
existing analytic completion. It may not assume that identification.

## 2. The compatibility issue that must be fixed first

The present K4 canonical collared hierarchy is seeded by
`fusedThetaSourceProfile`. That object reduces to
`thetaKernelSourceCutoffProfile cutoff.radius`; it is the fixed affine theta
source and is independent of the spectral parameter at a fixed cutoff
radius.

The Duhamel target
`canonicalFusedThetaDuhamelFinitePositiveScaleDefect sigma tau n` is
different. It contains the centered theta--Mellin multiplier and therefore
depends on `(sigma,tau)`.

Consequently, the current draft target

```text
one fixed map (canonical fixed-source collared defect)
  = parameter-dependent Duhamel scale defect
```

must not be attacked directly. A fixed linear operator cannot in general
send the same input to different parameter-dependent outputs.

The affine source and the Duhamel transport defect must be retained as
different typed ports of one source-aware current.

## 3. Correct architectural direction: synthesis first

The safest construction direction is not an arbitrary isometric map from
the entire 180-face product space into the occurrence Hilbert space.

Instead:

1. construct a parameter-independent physical synthesis map from the
   Duhamel occurrence carrier into the collared Hat/AP carrier;
2. prove that synthesis is injective, metric-faithful, and refinement
   natural;
3. define the physical collared Duhamel space as its authenticated range;
4. obtain the desired analysis/intertwiner map as the inverse on that
   physical range.

Schematically,

```text
positive Duhamel occurrence current
              |
              | J_coll  (explicit physical synthesis)
              v
physical collared Duhamel subspace of the 180-face carrier
              |
              | I = inverse of J_coll on its range
              v
positive Duhamel occurrence current.
```

This prevents two errors:

- demanding an unjustified isometry on nonphysical 180-face states; and
- choosing an arbitrary Hilbert basis that has no Hat-hull meaning.

## 4. Lean representation guardrails

### 4.1 Shallow data, separate physical laws

Use a shallow, nondependent record for data. Do not nest `Subtype`, `Sigma`,
or cutoff-indexed structures inside every face coordinate.

Suggested shape:

```lean
structure CollaredDuhamelCurrent where
  parentProfile : CollaredAPSourceProfileState
  childProfile : CollaredAPSourceProfileState
  defectProfile : CollaredAPSourceProfileState
  thetaSourcePort : CollaredAPSourceProfileState
  roleProfile : EEPPortRole -> CollaredAPRoleProfileState
```

The parameter-independent carrier spaces should remain ordinary fixed
types. Canonical vectors may depend on `(sigma,tau,n)`.

Put the coupling equations in a separate predicate:

```lean
structure IsPhysicalCollaredDuhamelCurrent
    (current : CollaredDuhamelCurrent) : Prop where
  hierarchy : current.defectProfile =
    current.parentProfile - current.childProfile
  refinement : ...
  sourcePort : ...
  roleNaturality : ...
```

Once closure under addition and scalar multiplication is proved, package
the physical states as a `Submodule`. This gives a clean domain for the
restricted continuous linear intertwiner without forcing the elaborator to
unfold a deeply dependent carrier.

Flat data alone is not sufficient: the separate physical predicate or
submodule is load-bearing and prevents the fields from becoming independent
silos again.

### 4.2 Complex-linear bounded maps

The final operator should be a continuous complex-linear map,

```lean
PhysicalCollaredDuhamelSpace ->L[Complex]
  PositiveThetaProfileOccurrenceHilbert 0
```

unless a genuinely real-linear physical symmetry requires otherwise. Do
not leave the final theorem as an unbounded `LinearMap` merely to avoid a
boundedness proof.

Promote finite collared matrix operations to continuous linear maps by an
explicit finite operator-norm bound. Reuse the existing continuous positive
occurrence promotion rather than rebuilding measurability or integration.

### 4.3 No arbitrary basis

Do not use `Classical.choice` to select a Hilbert basis and manufacture an
abstract isometry. The synthesis must be built from:

- the authenticated collared face/contact state;
- the AP orientation and chirality frame;
- the closed-form cross-role incidence map;
- the physical occurrence address/refinement data; and
- the existing positive theta-profile occurrence embedding.

Classical foundations already accepted by Mathlib are allowed, but they may
not replace the missing geometric construction.

## 5. Norm normalization guardrail

The reviewer correctly notes that discrete counting and continuous profile
normalizations may differ. An arbitrary free scaling constant is not
acceptable, however.

The intermediate theorem may have the form

```text
||J_coll u||^2 = c_coll * ||u||^2,
```

only if Lean also proves:

1. `c_coll` is computed from authenticated incidence/measure data;
2. `0 < c_coll`;
3. `c_coll` is independent of `(sigma,tau)`, Xi zeros, and hierarchy depth;
4. the same constant occurs in the root trace, return trace, and bulk
   energy; and
5. the final map is normalized explicitly, or every downstream formula
   carries the factor visibly.

Preferred endpoint:

```text
||I u||^2 = collaredAPFaceGramEnergy u.
```

Use `LinearIsometry` or `LinearIsometryEquiv` after proving the norm theorem;
do not demand that two unrelated `InnerProductSpace` instances be
definitionally equal.

## 6. Convergence guardrail

Strong convergence remains the primary route. The project already contains
strong convergence of the finite Duhamel scale-defect and endpoint-collar
profiles. K6 should reuse those theorems through the bounded intertwiner.

The preferred chain is

```text
finite Duhamel defect converges strongly
  -> bounded synthesis/intertwiner preserves convergence
  -> norms and two-ended energies converge
  -> the endpoint collar tends to zero at a native Xi zero.
```

Weak convergence is only a controlled fallback. It is not automatically
enough to identify the limiting energy. If used, K6 must additionally prove:

- weak convergence of the canonical current;
- the required lower-semicontinuity inequality with the correct direction;
- convergence of the root and return trace functionals; and
- that the resulting inequality, rather than equality, is sufficient for
  the critical-line suffix.

No plan step may silently replace a required energy equality by weak lower
semicontinuity.

## 7. K6 execution waves

### K6.0A -- source-compatibility audit -- COMPLETE

Prove in Lean the exact fixed-source facts used by the diagnosis:

- the canonical collared theta source at radius `n` is independent of
  `(sigma,tau)`;
- the Duhamel defect contains the centered Mellin multiplier; and
- the current draft `canonicalDefect` goal is not to be used as a
  construction premise.

This wave is diagnostic and must compile before modifying the carrier.

Execution result (2026-08-11):

- `canonicalFusedThetaSourceProfileNat_parameter_independent` proves that
  the radius-`n` fused theta source is independent of `(sigma,tau)`;
- `canonicalCollaredAPSourceProfileNat_parameter_independent` transports
  that fact through every collared hierarchy depth;
- the K4 source defect and K5 physical-kernel source defect inherit the same
  independence;
- `canonicalDuhamelDefect_uses_centeredMellinMultiplier` exposes the
  centered Mellin multiplier in the continuous target, and
  `norm_canonicalDuhamelCenteredMellinMultiplier` identifies its norm with
  the parameter-indexed hierarchy multiplier; and
- `fixedMapCanonicalDefect_forces_parameter_independence` proves that any
  one fixed linear map satisfying the old draft `canonicalDefect` equation
  for every parameter would force every same-depth Duhamel defect to be
  equal across all parameters.

The final item is a necessary implication, not a nonexistence theorem: this
wave does not prove two Duhamel defects unequal.  It does prove that the old
field cannot be treated as a harmless construction premise.  K6.0B must
retain the fixed theta source and the parameter-dependent transport as
separate typed components of one shallow fused current.

### K6.0B -- shallow fused current -- COMPLETE

Define the flat source-aware collared current and the separate
`IsPhysicalCollaredDuhamelCurrent` predicate.

Required projections:

- topology/AP projection;
- scale and boundary-return projections;
- fixed affine theta-source projection;
- Mellin, Xi, and Weyl/DtN reads;
- K4 parent carrier projection.

Prove that the new data definition itself contains no Xi-zero or
critical-line premise.

Execution result (2026-08-11):

- `CollaredDuhamelCurrent sigma tau` is a shallow record whose face
  coordinates are ordinary functions on the collared generator type.  It
  contains no nested subtype or sigma coordinate;
- its flat fields retain the complete parent, child, defect, theta-source,
  and cross-role face profiles together with the continuous scale and
  boundary-return ports;
- `IsPhysicalCollaredDuhamelCurrent` is a separate proposition expressing
  the hierarchy difference, AP refinement, fixed affine theta source,
  cross-role naturality, and the two parameter-dependent Duhamel channels;
- `forget_K4` proves equality with the complete existing K4 current record,
  while `faceDrivenCollaredAPK4_forget_eq_zero` proves that every physical
  shallow state satisfies all five K4 rows, including the dependent
  cellular row;
- the recovered generator types have exactly 180 faces and 2,430 edges,
  proved by kernel-reduced cardinal arithmetic rather than a native-decision
  axiom; and
- the canonical parent projection preserves the existing Mellin, native-Xi,
  source-aware DtN, and finite fixed-source Weyl reads exactly.

The forgetful map is intentionally a projection, not an asserted
equivalence of types: the two continuous ports and retained theta-source
coordinate contain additional data.  The proved statement is the needed
one—dropping those fields returns the exact K4 current and equations.

Focused compilation succeeds in 4,143 jobs, and the complete `EEPRH`
umbrella succeeds in 4,605 jobs.  Every audited theorem depends only on
`propext`, `Classical.choice`, and `Quot.sound`.  No Xi-zero, admission,
critical-line, or RH premise is used.

### K6.0C -- generator-level feasibility gate -- COMPLETE

Before defining a global operator, construct the synthesis on one
authenticated collared generator and prove:

- the selected occurrence address is legal;
- chirality and orientation signs agree;
- the affine source port is retained;
- the generator norm is nonzero; and
- refinement lands in the required child occurrence(s).

If this cannot be proved without a new collar/occurrence choice, stop and
record the exact missing finite certificate. Do not manufacture a global
map with an arbitrary basis.

Execution result (2026-08-11):

- the primary generator is the already authenticated phase-5 collared face
  `(state 0, frame 0, positive side)`, not a newly selected collar;
- its selected recurrent child is the exact state-3, frame-5, positive-side
  occurrence, and `primaryK60CChildFace_refines` proves the complete
  collared refinement relation;
- `collaredSubstitution2Integral_primaryK60CChild_parent` proves that the
  coefficient is exactly `1`, while
  `primaryK60CChildFace_raw_refinement` proves that refinement remains
  nonzero after forgetting collar memory;
- `physicalCollarRoleTransitionPhase_eq_sideTransitions` derives the
  two-ended role phase as the left AP transition times the conjugate of the
  right AP transition, retaining orientation and chirality without an
  adjustable scalar;
- `primaryK60CContinuousOccurrenceAddress_legal` identifies the continuous
  address with the published stationary-`H`, slot-zero legal occurrence;
- `primaryK60CGeneratorSynthesis` is the existing canonical singleton
  insertion, and its occurrence read and exact counting-energy identity are
  proved directly; and
- the canonical K6.0B current retains the affine theta-source profile at
  this face, with strictly positive norm at every positive natural cutoff.

The bundled `K60CGeneratorFeasibilityCertificate` contains all five required
checks. This is deliberately a one-generator certificate: it neither
constructs nor assumes the global K6.1 synthesis. Focused production and
audit builds succeed in 4,143 and 4,144 jobs respectively. Every audited
declaration depends only on `propext`, `Classical.choice`, and `Quot.sound`.
The complete `EEPRH` umbrella, including both new imports, succeeds in
4,607 jobs.

### K6.1 -- physical synthesis and range

Execution status (2026-08-11): **CLOSED ON THE AUTHENTICATED COHERENT
PHYSICAL RANGE.**

K6.0C authenticates exactly one continuous occurrence-to-collared-face
pair.  The bounded map determined by that data has now been constructed as
`k61Phase5OnlySynthesis`: read the selected positive occurrence, apply the
existing split positive projection, and insert the result at the selected
phase-5 collared face.  Lean proves an explicit operator-norm bound.

It also proves that this map is not injective on the unrestricted occurrence
product.  A nonzero positive profile supported at the distinct legal stationary-`H`,
slot-one occurrence lies in its kernel.  The witness fibre is the existing
nonzero radius-one fused theta source under the canonical positive
embedding, not an arbitrary basis vector.

The audit of the source definitions then identified the decisive domain
correction.  The canonical Duhamel current is not an arbitrary product of
independently variable legal occurrences.  It is the coherent isometric
range of one complete coefficient profile under `thetaProfileHatJ 1`, with
fixed role transport and the positive CAP embedding.  Its collared
realization is likewise generated from the authenticated phase-5 seed in
the complete 180-face carrier and thereafter by the already compiled
collared substitution.  A total assignment from every arbitrary
`LegalPatch 2` coordinate to a collared face is neither available from the
physical data nor required for this canonical range; inventing one would be
the forbidden basis/collar choice.

`NativeCanonicalEulerCollaredAPDuhamelCoherentPhysicalSynthesisK61` now
implements the corrected construction entirely from factored maps:

- `k61CoherentPositiveOccurrenceSynthesis` composes `thetaProfileHatJ 1`,
  the fixed arithmetic-to-boundary role transport, and the positive CAP
  embedding; Lean proves it injective and proves directly that the former
  stationary-`H`, slot-one kernel vector is outside its coherent range;
- `collaredDuhamelSynthesis` inserts the same complete coefficient profile
  at the authenticated collared seed; it is bounded, injective, and has the
  exact parameter-independent counting-energy constant `1`;
- `PhysicalCollaredDuhamelSpace` is its linear range, and
  `collaredDuhamelAnalysis` is the bounded inverse obtained by the
  authenticated seed read;
- `collaredToDuhamelIntertwiner` reconstructs the complete coherent
  occurrence current from that physical range; and
- the scale, boundary-return, and fixed affine theta-source ports are
  retained as three explicit fields.  The canonical K6.0B current's three
  ports are proved equal to these synthesized reads without a Xi-zero,
  critical-line, admission, or adjustable-scalar premise.

This construction avoids a monolithic 180-case match.  Contact memory,
sixfold frames, incident sides, and chiral signs remain in the existing
collared face type and its compiled substitution/role maps.  The new map
only identifies the common analytic coefficient carried by those
structural maps.

The obstruction theorem remains in the project as an adversarial firewall:
it still rules out re-expanding the physical domain to the unrestricted
occurrence product.  The corrected production and focused-audit targets
build in 4,145 and 4,146 jobs; the complete umbrella builds in 4,611 jobs.
All audited declarations use only `propext`, `Classical.choice`, and
`Quot.sound`.  See audits 30 and 31.

Compiled target on the coherent physical range:

Constructed:

```lean
collaredDuhamelSynthesis :
  ContinuousThetaCAPCoefficientHilbert ->L[Complex]
    CollaredAPSourceProfileState
```

with `k61CoherentPositiveOccurrenceSynthesis` providing the independent
occurrence realization of the same coefficient profile.

Proved:

- complex linearity;
- boundedness;
- injectivity on the authenticated physical carrier;
- the derived norm formula;
- explicit preservation of scale, return, and source ports.

`PhysicalCollaredDuhamelSpace` is defined as the range, and the inverse
analysis map is constructed on that space.

### K6.2 -- structural commutation

Execution status (2026-08-11): **DEPTH-INDEXED ORBIT ARCHITECTURE
COMPILED; DYNAMIC SQUARE CLOSED; K6.3 OPENED AND AUDITED.**

Do not introduce an unspecified `D_cont` derivative. Select the actual
bounded continuous theta/Duhamel transport already present in the project.

Prove the generator square first, extend linearly, and then prove the
all-depth square:

```text
J_coll o T_Duhamel = S2_col o J_coll
```

equivalently on the physical range,

```text
I o S2_col = T_Duhamel o I.
```

Prove a second commuting square for the fixed affine theta-source port.
Orientation signs and chiral transitions must be structural; no scalar may
be introduced to absorb them.

Execution result:

- the actual bounded theta/Duhamel log-scale translation has been lifted
  fibrewise over all 180 collared faces;
- its generator, global, and all-depth commutation with the literal collared
  AP substitution is compiled;
- the K6.1 seed synthesis commutes with fibre translation, and the fixed
  affine theta-source port satisfies the resulting all-depth commuting
  rectangle without erasure or scalar correction;
- the stronger diagonal square in the original target is formally false for
  the current K6.1 synthesis: the literal substitution has value `profile`
  at the authenticated phase-5 child while the transported seed synthesis
  has value `0` there for every nonzero profile; and
- literal collared substitution does not preserve
  `PhysicalCollaredDuhamelSpace`, so the inverse-form square is not currently
  well-typed.

The root-only failure remains a compiled adversarial firewall.  Its
approved repair is now implemented in
`NativeCanonicalEulerCollaredAPDuhamelOrbitK62`:

- `collaredOrbitSynthesis n = S_col^n o J_seed` is the literal collared
  orbit; no compensating inverse shift is inserted into synthesis;
- `CollaredOrbitSpace n` is its range inside the same fixed 180-face parent
  carrier for every `n`, avoiding heterogeneous casts;
- an exact recurrent phase-5 descendant column is authenticated by the
  existing 15-state contact and sixfold-frame data, and its positive path
  multiplicity proves all-depth injectivity without an arbitrary basis;
- `collaredOrbitAnalysis n` reads that physical coordinate and divides by
  its proved positive natural multiplicity, with operator norm at most `1`
  uniformly in `n`;
- `collaredOrbitTransition n : P_n ->L P_(n+1)` is the restriction of the
  literal 180-face substitution; and
- `collaredOrbitDuhamelIntertwiner n` places the uniquely recovered profile
  at the accumulated native Hat scale
  `n * physicalHierarchyLogStep`, where the pre-existing step is
  `log etaReal`.

`collaredOrbitDuhamelIntertwiningSquare` proves the typed dynamic square
from `P_n` to `P_(n+1)` against the actual bounded Duhamel translation.  The
scale, boundary-return, and affine theta-source profiles travel as one
three-port record.  The fixed source has an exact dynamic square and exact
norm preservation; it is not falsely asserted to be pointwise invariant
under a nonzero log translation.

The exact-depth spaces `P_n` are also not falsely asserted to be nested.
The separate cumulative
`CollaredOrbitFiltration n = sup { P_k | k <= n }` is proved monotone in the
same fixed parent carrier.  The uniform norm theorem applies to the
authenticated analysis/intertwiner; no unsupported claim that the raw
branching substitution is contractive is used.

See the historical obstruction in
`audit/32_WAVE_K62_STRUCTURAL_COMMUTATION_STOP_CONDITION.md` and the
compiled repair in `audit/33_WAVE_K62_DYNAMIC_ORBIT_CLOSURE.md`.

The repaired production and focused-audit targets build in 4,147 and 4,148
jobs.  All fifteen load-bearing declarations use exactly `propext`,
`Classical.choice`, and `Quot.sound`; the new source contains no `sorry`,
project axiom, `admit`, `native_decide`, Xi-zero, admission, critical-line,
or RH premise.  The complete `EEPRH` umbrella succeeds in 4,615 jobs.

### K6.3 -- same-current finite energy theorem

Execution status (2026-08-11): **FUSED-PORT SAME-CURRENT ENERGY COMPILED;
DIRECT OLD-K5 ENERGY IDENTIFICATION REJECTED BY A FORMAL STOP CONDITION;
THE RESULTING MIXED-METRIC REPAIR IS NOW CLOSED IN K6.4.**

Construct the canonical fused collared Duhamel current before inspecting a
Xi zero. Prove:

```text
I (parentProfile - childProfile)
  = canonicalFusedThetaDuhamelFinitePositiveScaleDefect sigma tau n.
```

Then derive, rather than assume,

```text
canonical collared K5 energy
  = canonical fused Duhamel physical energy
  >= 0.
```

Also prove equality of root traces, return traces, Mellin reads, Xi reads,
and Weyl/DtN boundary responses on the same current.

Execution result:

- `canonicalK63CoefficientDefect` retains the complete parameter-dependent
  scale-minus-return coefficient profile;
- its coherent positive synthesis is definitionally identified with
  `canonicalFusedThetaDuhamelFinitePositiveScaleDefect`;
- `canonicalK63CollaredDefect` places that same profile in every exact K6.2
  orbit, and `collaredOrbitPositiveDuhamelAnalysis` recovers it exactly;
- the recovered energy is unconditionally nonnegative and exactly equals
  `canonicalFusedThetaDuhamelFinitePhysicalEnergy` at every finite radius and
  collared depth;
- root, return, Mellin, Xi, DtN, and finite Weyl reads are projected from one
  `canonicalCollaredDuhamelCurrent` record; and
- `k63SameCurrentPortEnergyCertificate` bundles this valid same-current
  checkpoint.

The requested direct equality with the older K5
`canonicalFaceDrivenPhysicalKernelStokesEnergy` is not valid as a mere
carrier rewrite.  Lean now proves that the old K5 energy is independent of
`(sigma,tau)` at fixed radius and collared depth, because it measures the
fixed affine theta-source orbit in the ordinary coefficient Gram metric.
The compiled Duhamel energy measures the parameter-dependent
scale-minus-return port in the positive chiral CAP metric.  The theorem
`fixedSourceK5EnergyAgreement_forces_parameter_independence` proves that a
universal direct identification would force parameter-rigidity of the
Duhamel energy.

Therefore a bounded repair wave precedes K6.4: derive a mixed-metric physical
incidence law on the complete three-port carrier.  It must retain scale,
return, and source together and derive the positive chiral CAP pairing from
primitive collared Hat/AP incidence.  It must not identify the fixed source
alone with the Duhamel defect or insert a parameter-dependent normalization.

See `audit/34_WAVE_K63_SAME_CURRENT_ENERGY_STOP_CONDITION.md`.  The production
and focused-audit targets build in 4,148 and 4,149 jobs.  All sixteen audited
declarations use exactly `propext`, `Classical.choice`, and `Quot.sound`; the
new sources contain no `sorry`, project axiom, `admit`, `native_decide`,
Xi-zero, admission, critical-line, or RH premise.  The complete `EEPRH`
umbrella succeeds in 4,617 jobs.

### K6.4 -- continuous completion

Execution status (2026-08-11): **COMPILED ON THE POSITIVE CHIRAL FUSED
CARRIER; HANDOFF TO K6.5 AUDITED.**

Reuse the existing strong Duhamel convergence and endpoint-collar decay.
Transport them through the compiled bounded maps. Prove explicitly:

- convergence of the physical collared current;
- convergence of its two-ended energy;
- persistence of the affine source port;
- disappearance only of the proved endpoint collar at a native Xi zero.

Do not construct a second abstract completion if the existing L2/PiLp
completion already supplies the required limit.

Execution result:

- the required pre-completion mixed-metric incidence law is now explicit:
  source-aware physical energy equals the K6.3 Duhamel port energy plus the
  retained affine-source norm minus the authenticated source/normal Green
  correlation;
- that correlation is exactly the concrete cross-role CAP Green integral;
- the mixed operator is fixed and the source occurrence is formally
  parameter-independent at fixed cutoff radius;
- the K6.2 recovered current on radius/depth diagonal `(n,n)` is exactly the
  finite positive Duhamel defect and converges strongly at every native-Xi
  zero to the existing completed Duhamel interior occurrence;
- the recovered two-ended energy converges to twice the completed norm
  square and is nonnegative;
- only the exposed endpoint collar is proved to vanish; and
- the affine source persists projectively on every fixed positive
  logarithmic window as a constant nonzero second coordinate of the
  completed fused current.

The last formulation is deliberate.  Source-window radius and Duhamel
completion depth are different clocks; no strong convergence of a
nonconstant translated source is asserted.  See
`audit/35_WAVE_K64_CONTINUOUS_COMPLETION.md`.

The production and focused-audit targets build in 4,149 and 4,150 jobs; the
complete `EEPRH` umbrella succeeds in 4,619 jobs.  All thirteen printed
load-bearing declarations use exactly `propext`, `Classical.choice`, and
`Quot.sound`.

### K6.5 -- terminal boundary audit and critical-line suffix

K6.5 has now been opened and its terminal suffix is compiled.  The audit
found that the originally proposed first step has two inequivalent readings.

The **bare completed-bulk reading** identifies the scalar physical
Fold/return boundary directly with
`canonicalK64CompletedPhysicalEnergy`.  Lean proves that this is exactly
equivalent to the older `HasCanonicalXiZeroDuhamelPhysicalStokesClosure`.
The compiled mixed-trace firewall proves that closure impossible in the
presence of any native Xi zero: it erases the affine theta source and forces
the nonzero theta mode to vanish.  Therefore this shortcut is rejected, not
used to manufacture a terminal theorem.

The honest remaining statement is
`HasK65SourceAwareMixedMetricBoundaryCompletion`.  It asks the complete
finite K6.4 mixed metric--Duhamel defect, affine-source norm, and
source/normal correlation together--to converge to the scalar physical
Fold/return boundary at every native Xi zero.  From that single typed
statement Lean now proves, without any further project premise:

1. nonnegativity of the actual physical boundary;
2. nonnegativity of the corrected coloured Green pairing;
3. the forward hierarchy inequality;
4. the reverse inequality through exact native reflection;
5. `NativeXiCriticalLineLaw`; and
6. Mathlib's `RiemannHypothesis` through native/classical Xi agreement.

The resulting theorem is
`eep_riemannHypothesis_of_k65`.  It remains conditional because no
constructor of `HasK65SourceAwareMixedMetricBoundaryCompletion` has been
derived from primitive collared-Hat incidence.  There is therefore still no
premise-free theorem `eep_riemannHypothesis : RiemannHypothesis`.

See `audit/36_WAVE_K65_TERMINAL_BOUNDARY_OBSTRUCTION.md`.

Verification: the K6.5 production and focused-audit targets succeed in
4,150 and 4,151 jobs, and the complete `EEPRH` umbrella succeeds in 4,621
jobs.  Every printed load-bearing declaration uses only `propext`,
`Classical.choice`, and `Quot.sound`.

## 8. Mandatory adversarial checks

Every K6 implementation must answer all of the following.

1. **Parameter independence:** Is the operator fixed before `(sigma,tau)`
   and before any zero is inspected?
2. **Source retention:** Does the fixed affine theta source remain a typed
   port through every map and limit?
3. **No scalar collapse:** Are all 180 collared face coordinates, contact
   memory, role labels, chirality, and continuous profiles retained on the
   physical domain?
4. **Physical-domain restriction:** Is the domain derived from incidence
   and refinement rather than from the desired sign or zero set?
5. **Metric provenance:** Is every normalization constant derived and
   visibly propagated?
6. **Commutation:** Is refinement naturality proved on generators and at all
   depths?
7. **Same-current provenance:** Do the finite Stokes energy and Duhamel
   energy read the same constructed current rather than two records sharing
   a parameter?
8. **Limit strength:** Does the convergence theorem prove the equality or
   inequality actually used downstream?
9. **No hidden admission:** Is there no graph-admission, critical-line,
   endpoint-closure, or RH-strength premise in K6.0--K6.4?
10. **Topology scope:** Does the theorem claim only the authenticated
    stationary Hat-hierarchy cylinder unless a full translation-hull
    promotion is separately proved?

## 9. Compilation protocol

Execute one bounded subwave at a time.

For every new production module:

1. compile the exact module target;
2. compile a focused audit importing only the necessary dependencies;
3. run `#check` on all public interfaces;
4. run `#print axioms` on every load-bearing theorem;
5. search the new source for `sorry`, `axiom`, `admit`, Xi-zero premises,
   critical-line predicates, and terminal RH predicates;
6. record exact job counts and theorem types in the completion ledger; and
7. run the umbrella build only after the focused target is green.

If elaboration becomes slow, first reduce unfolding with named helper
lemmas, explicit namespaces, shallow records, and generator-level proofs.
Do not weaken the mathematical statement merely to make elaboration finish.

## 10. Stop conditions

Pause and issue an exact obstruction report if any of these occurs:

- no authenticated face-to-occurrence generator map exists;
- the physical synthesis has a nontrivial kernel;
- the derived norm constant depends on the spectral parameter or depth;
- the Duhamel return is not the image of collared refinement;
- the fixed theta source cannot be transported as a separate port;
- only an arbitrary basis can produce the requested isometry;
- only weak convergence is available and its inequality has the wrong
  direction; or
- the canonical same-current identity requires a Xi-zero premise.

Such a result would identify the next genuine mathematical certificate. It
must not be hidden inside a structure field or renamed as an admission
assumption.

## 11. Definition of K6 completion

Gate K6 is complete only when Lean contains an explicit constructor for the
source-aware physical synthesis/intertwiner and proves, without Xi-zero or
critical-line premises:

```text
finite collared two-ended Stokes energy
  = finite fused Duhamel physical energy
  >= 0,
```

together with refinement commutation, preservation of the affine theta
source, and the required strong completion theorem.

Until then, K5 is a verified finite positivity theorem and K6 remains an
open typed identification/completion gate; the project is not yet an
unconditional Lean proof of RH.

## 12. K6.5 radius-coherent residual checkpoint

The finite cancellation-before-limit comparison has now been implemented in
`NativeCanonicalEulerCollaredAPK65BoundaryResidual.lean`.

At every native-Xi zero and radius, the K6.5 residual is exactly

```text
(finite completed-profile Fold flux - scalar QECC Fold/return pairing)
  - correctly oriented finite seam residual.
```

The raw earlier residual differs by the once-injected source energy, so it
must not be used without the orientation correction.  The scalar QECC
source balance has also been applied and exposes the retained root-source
term explicitly.

This checkpoint sharpens the remaining plan into two independent waves:

1. prove decay of the authenticated oriented seam residual; and
2. either construct an authenticated isometric crosswalk identifying the
   completed profile boundary with the scalar carrier boundary, or revise
   the terminal theorem to use the already sufficient profile-flux RH
   suffix.

The current scalar K6.5 target is stronger than the profile-flux route: it
requires exact agreement of two carrier norms in addition to seam-tail
decay.  No such norm crosswalk is presently compiled, so no constructor of
the K6.5 completion predicate is claimed.

## 13. Oriented-seam endpoint reduction checkpoint

The profile-flux route has now been tested against the existing Duhamel
endpoint partition in
`NativeCanonicalEulerXiZeroOrientedSeamEndpointReduction.lean`.

The exact finite identity is

```text
R_n
  = (profileFlux_n - 2 ||interior_n - affineSource_n||^2)
      - 2 ||endpoint_n||^2
      - 4 Re <interior_n - affineSource_n, endpoint_n>.
```

This confirms that Cauchy--Schwarz is appropriate for the last two endpoint
terms, but it also exposes the main non-endpoint Stokes comparison.  A
uniform bound on `||interior_n - affineSource_n||` is required even for the
endpoint squeeze, because K6.4 retains the nonconstant affine source only
projectively on fixed windows.  After that squeeze, one must still prove

```text
profileFlux_n - 2 ||interior_n - affineSource_n||^2 -> 0.
```

Accordingly, the next construction wave must derive this main equality (or
an independently vanishing representation of its residual) from primitive
collared-Hat incidence.  Orientation characters may participate in that
derivation as structural coordinate permutations, but their existence does
not by itself cancel the mixed inner-product term or the main gap.
