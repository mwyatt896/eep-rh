# Phase 3 — assumption, circularity, and constructor ledger

## Verdict

The cumulative repository is a **conditional reduction**, not an unconditional Lean proof of `RiemannHypothesis`.

No theorem in the full 531-file formal assignment constructs any of the 43 terminal premises from independently weaker facts.  Later modules do construct substantial new objects—among them a source-addressed conditional-Fold completion boundary, a finite conditional-Green bridge, a Fold/CAP Hermitian Fredholm realization, a fixed self-adjoint source colligation with finite/infinite Weyl calculus, and an unconditional theta/Mellin relative response equal to `eepXi`.  None of those constructors supplies the exact weighted energy identification, centered entire determinant approximation, positive graph admission, fixed-source theta/Weyl identity, or universal zero-location law required by a terminal theorem.

After composing every later constructor and every equivalence/alias found in source, the shortest remaining premise is still

```lean
NativeRiemannReduction.NativeXiCriticalLineLaw
```

whose definition is exactly

```text
∀ σ τ : ℝ, nativeXiEEP σ τ = 0 → σ = 1/2.
```

The unconditional global equality of the constructed native Xi function with `EEPRH.Hat.eepXi` makes this premise transparent; it does not prove it.

## Exhaustive search boundary

The constructor audit used four mutually checking inventories:

1. `FORMAL_FILE_LEDGER.tsv` accounts for all and only the 531 rows assigned to the formal reviewer in `MASTER_FILE_LEDGER.tsv`: 365 analytic modules and 166 focused tests, totaling 121,305 lines.
2. `FORMAL_DECLARATION_LEDGER.tsv` contains a conservative 920-row declaration superset for admission, completion, closure, passivity, realization, selection, correlation, positive-lift, graph, endpoint, theta-realization, energy, determinant, Xi-zero, centeredness, and RH families.
3. `FORMAL_TERMINAL_PREMISE_CLOSURE.tsv` expands the immediate premise or structure fields of every one of the 43 terminal RH theorems and records its constructor/alias chain.  All 43 rows have `closed_constructor_found = no`.
4. `FORMAL_CRITICAL_EQUIVALENCE_CLOSURE.tsv` follows 55 named predicates, structures, quantified expressions, aliases, and positive constructors through all exact source occurrences.  Of its four closed rows, three are mechanics-only structures and one is the important closed-but-vacuous compressed-selection false friend; all 51 load-bearing or potentially load-bearing rows have no closed constructor.

The cumulative pass did not rely on route status prose.  It searched declaration conclusions and bodies across all 531 files for:

- all exact terminal premise names and every field type of a terminal structure;
- every conclusion mentioning `NativeXiCriticalLineLaw` (36 exact-name occurrences in 21 files);
- every declared `*_iff_criticalLine` theorem (25 theorem declarations);
- every native/eepXi zero-location conclusion, even when the law was written out rather than named;
- every positive direction of an admission/completion/closure/passivity/selection/energy/realization equivalence;
- every `Nonempty` producer upstream of `Classical.choice`; and
- all `example` declarations in focused tests, including the only test example concluding RH, which still takes `HasDiscreteGlobalEulerModeRealization` as an explicit premise.

The file ledger includes all 117 artifacts dated August 7–8 UTC (67 analytic modules and 50 tests).  The six late source files that mention `RiemannHypothesis` each contain one of the already-censused conditional terminals: polarized closure/factorization, role-scale closure, finite endpoint observability, theta-weighted endpoint admission, or fixed-source theta realization.  No source file is newer than the completed formal file ledger.

This closes both ways a cumulative bypass could have appeared:

- a later theorem returning an older premise must contain that premise (or its namespace-resolved alias) in its declaration type; and
- a later theorem returning a differently named but sufficient law must appear among the complete RH conclusions, critical-line conclusions, zero-location conclusions, or implication/equivalence chains.

Neither search produced a premise-free path.

## Core equivalence component

The following propositions form one connected RH-strength component.  Arrows marked `↔` are proved equivalences; arrows marked `→` are one-way terminal-strength implications.  None of the nodes has a closed constructor.

```text
NativeXiCriticalLineLaw
  ↔ NativeXiZeroModePassivity
  ↔ NativeXiMellinModeSelection
  ↔ NativeXiMellinScalarReservoirWitness
  ↔ NativeXiMellinThinTailAdmission
  ↔ CurrentDerivedMellinSelection
  ↔ EEPForwardAdmission
  ↔ CurrentDerivedScalarDetailLedger
  ↔ EveryZeroHasForwardAdmissibleCompletion
  ↔ EveryClosedEulerHasWeightedCompletion
  ↔ PaperDirectCAPToAdmission
  ↔ PaperIntrinsicLosslessLedger
  ↔ ∃ extractor, PaperIntrinsicCAPDetailLedger extractor
  ↔ FixedPositiveEulerMellinPassivity
  ↔ EveryClosedEulerHasPairedPositiveFibre
  ↔ NativeZeroPrimitiveArithmeticRouting
  ↔ EveryClosedEulerInCompleteEEP
  ↔ universal GeneratedForwardCompletion
  ↔ universal tile-first forward admission
  ↔ EveryNativeXiZeroHasNonnegativeCAPMellinScaleFlux
  ↔ EveryNativeXiZeroHasCAPMellinPositiveSquare
  ↔ EveryNativeXiZeroHasCompletedSameCurrentPositiveGreenIdentity
  ↔ universal Nonempty ThetaMellinCAPCertificate
  ↔ NativeXiArithmeticCAPScatteringAdmission
  ↔ NativeXiPrimitiveCrossCarrierAdmission
  ↔ EveryNativeXiZeroHasSourceAwareMarkedEndpointAdmission
  ↔ EveryNativeXiZeroHasThetaWeightedEndpointAdmission
  ↔ EveryNativeXiZeroHasAuthenticatedRoleScaleClosure
  ↔ EveryNativeXiZeroHasFinitePrimitiveEndpointXiObservability
  ↔ NativeXiMellinThinTailAdmission / PaperCAPMellinAdmission

EveryNativeXiZeroHasTwoSidedCompletedPolarizedCAPClosure
  → NativeXiCriticalLineLaw

EveryNativeXiZeroHasTwoSidedPrimitiveRefinementGreenFactorization
  ↔ EveryNativeXiZeroHasTwoSidedCompletedPolarizedCAPClosure
  → NativeXiCriticalLineLaw

HasPositiveLiftsForAllNativeXiZeros
  → NativeXiCriticalLineLaw

HasCanonicalPositiveAdmissionsForAllNativeXiZeros
  → HasPositiveLiftsForAllNativeXiZeros

HasCanonicalThetaCoreGraphApproximations
  → HasCanonicalEulerCompletedApproximations
  → HasCanonicalPositiveAdmissionsForAllNativeXiZeros

EveryNativeXiZeroHasCanonicalEulerFaithfulAdmission
  → NativeXiCriticalLineLaw

HasDiscreteGlobalEulerModeRealization
  → NativeXiCriticalLineLaw

FixedSourceThetaCountertermRealization
  → strict-right eepXi zero-freeness
  → global eepXi critical-line law
  → RiemannHypothesis
```

The exact theorem sites, occurrence counts, positive constructors, and their inputs are in `FORMAL_CRITICAL_EQUIVALENCE_CLOSURE.tsv`.

## Protocol questions, answered by predicate family

| family | defined using Xi zeros or centeredness? | equivalent to critical line? | closed constructor? | constructor prerequisite | hidden as a structure field? | choice/nonemptiness status |
|---|---|---|---|---|---|---|
| native passivity/selection/reservoir | yes, universally over native Xi zeros | yes | no | critical law, selection, or the same nonnegative deficit | no | no choice needed |
| current/paper admission and lossless ledgers | yes, through current outer-boundary zeros | yes | no | native selection, scalar reservoir, or critical law | `CAPCellEnergyDecomposition` can produce a detail ledger only after the whole decomposition is supplied | no independent nonempty fibre |
| weighted completion | yes | yes, through `EEPForwardAdmission` | no | pointwise `σ ≤ 1/2` | weighted orbit bound is a field of the completion | `Nonempty` is the unproved universal premise |
| positive fibres/lifts | yes | paired fibre is iff critical; positive lift implies critical | no | centeredness or graph admission | graph membership and nonzero state are fields | `Classical.choice` is used only after supplied `Nonempty` |
| graph/core/completed approximation | yes | implies critical through graph admission | no | generator-residual convergence | graph residual is a field | each choice consumes supplied approximation `Nonempty` |
| endpoint/role-scale/theta-weighted admission | yes | yes | no | `‖phase‖ = 1`, equivalently centeredness for canonical phase | no | closed canonical carrier proves nonzero only, not admission |
| positive CAP/Green/energy match | usually yes at the universal boundary | universal forms are iff selection or imply a half-plane inequality | no | nonnegative weighted defect or exact cross-carrier energy equality | `CAPCellEnergyDecomposition` and several Green packages carry the equality as data | diagnostic square roots do not prove sign |
| determinant/spectral realization | target is eepXi itself rather than an Xi-zero antecedent | inhabited centered approximation implies RH | no terminal constructor | global locally uniform centered determinant convergence | convergence and finite identification are fields | no choice bypass |
| fixed-source theta realization | no zero in the definition; it is a universal function identity | it implies strict-right zero-free and then RH | no | one fixed source/anchor realizing the theta counterterm for all strict-right parameters | no | fixed source must be exhibited before the parameter |
| legacy Euler/Hat/joint realization | quantified over nontrivial zeta zeros | existence is iff RH or directly implies RH | no | realization/bridge/detector data | expanding-mode exclusion is a realization field | one-state realization constructor consumes RH |

## Closed later constructors that do not close an RH premise

Several declaration names look close to terminal gates.  Their exact types prevent them from being used as cumulative discharge.

### Conditional Fold completion

```lean
theorem nativeConditionalFoldCompletionBoundary :
  ConditionalFoldCompletionBoundary
```

is closed.  Its fields prove finite conditional-Fold flatness and the impossibility of an unrestricted same-carrier probability-`L²` self-Fold bound.  It has no Euler–Mellin weighted energy identification, passivity, zero-location, or determinant field.

### Finite conditional-Green bridge

```lean
theorem nativeFiniteConditionalGreenEulerMellinBridge
    (cutoff : ℕ) (point : SpectralPoint) :
  FiniteConditionalGreenEulerMellinBridge cutoff point
```

is closed for every cutoff and point.  Its fields are exactly:

- the derived normalization equality;
- nonnegativity of conditional Green energy; and
- source-hierarchy coherence.

The load-bearing equality is deliberately outside the structure:

```lean
HasFiniteConditionalGreenEulerMellinIdentification cutoff point state :=
  20 * sourceConditionalGreenEnergy cutoff point +
      conditionalPFNormalizationSeam cutoff point =
    sourceFacingDetailRadicand cutoff point state
```

Theorems producing the Green ledger, closed-boundary passivity, and the left-half-plane consequence all take `hidentify` explicitly.  The project proves

```text
HasFiniteConditionalGreenEulerMellinIdentification
  ↔ RoleSeparatedSourceOccurrenceEnergyMatch.
```

Thus the later bridge normalizes the earlier gate; it does not construct it.

### Hermitian/Fredholm Fold realization

```lean
theorem foldCAPHermitianFredholmRealization :
  FoldCAPHermitianFredholmRealization
```

is closed.  It contains finite Hermitian generators, finite determinant/Fold equality, summability, zeta heat trace, completed heat response equal to `eepXi` for `Re(s) > 1`, and pointwise convergence there.  `EEPSpectralApproximation`, by contrast, requires a centered entire Hermitian determinant family with locally uniform convergence on the whole complex plane.  The direct raw-Fold candidate is not merely absent: `not_nonempty_directFoldCAPCenteredSpectralApproximation` proves that every multiplicatively normalized finite response still vanishes at zero while `eepXi 0 = 1/2`.

### Global theta/Mellin equality

Wave 79 genuinely strengthens the analytic boundary:

```lean
theorem uncenteredNativeThetaReadout_eq_eepXi (s : ℂ) :
  uncenteredNativeThetaReadout s = EEPRH.Hat.eepXi s

theorem nativeThetaCAPRelativeResponse_eq_eepXi
    (hs : 1 / 2 < s.re) :
  nativeThetaCAPRelativeResponse s = EEPRH.Hat.eepXi s
```

Both are unconditional.  The second equality divides the defined theta counterterm by the independently nonzero prime `det₂`.  It is a scalar analytic factorization, not a proof that this counterterm is the Weyl response of an independently fixed self-adjoint source colligation.  It therefore does not inhabit `FixedSourceThetaCountertermRealization` and does not locate zeros.

### Fixed source-aware self-adjoint colligation

Wave 80 closes the infinite prime-log operator, source domain, bounded self-adjoint perturbation, fixed source colligation, finite/infinite Weyl denominator, Herglotz sign, and finite-packet convergence.  The remaining predicate has the decisive quantifier order

```text
∃ source, ∃ anchor, ∀ s with 1/2 < Re(s),
  fixedWeylDenominator source anchor (centeredAlpha s)
    = nativeThetaCAPCounterterm s.
```

Its exact name appears only in `NativeEulerAPFixedSourceThetaRealizationBoundary.lean`; its four occurrences are the definition and three conditional consequences.  No theorem concludes the predicate.

### Closed compressed selection

`NativeXiMarkedCompressedForwardSelection` does have a closed constructor, but the repository proves it equivalent to `True`.  The marked halfspace compression discards the escaped boundary channel, making its observed output identically zero.  The full boundary-inclusive inequality remains equivalent to the left-half-plane condition.  This closed predicate is not an alias of `NativeXiMellinModeSelection` and is used by no RH terminal.

### Closed structural admission

`intrinsicAdmissibleEulerCAPCurrent` and the geometry-derived CAP/hierarchy rules are also closed.  Their “admissible” content is legal generation/refinement, not the parameter-weighted forward norm inequality named `EEPForwardAdmission`.  `geometryRules_coexist_with_strictForwardExpansion` explicitly proves that the closed geometric rules can coexist with strict forward expansion.

## Waves 73–80 cumulative reconciliation

The historical route claims below are taken from the Wave 73–80 sections of `EEP_NATIVE_COMPLETION_LEDGER.md` (beginning at its “Wave 73” heading).  That ledger is used as a route index, not as the authority for current status: where an older row says an analytic identity was not yet derived, later Lean source controls.  In particular, the current Wave-79 source proves the formerly open normalized theta/Mellin=`eepXi` identity and the relative-response=`eepXi` identity unconditionally; this audit counts both as closed.

| wave | strongest closed result | exact remaining gate | cross-run outcome |
|---:|---|---|---|
| 73 | source-addressed conditional Fold, covariance memory, positive finite Green law, and two-carrier completion boundary | Euler–Mellin flux identification with completed Green form | later Wave 74 names but does not prove it |
| 74 | Hermitian Green carrier, normalization factor/seam, source hierarchy, and closed finite bridge | `HasFiniteConditionalGreenEulerMellinIdentification` | proved equivalent to earlier role-separated energy match; every passivity theorem takes it |
| 75 | common typed Euler/Hat/Mellin source and exact residual | canonical residual vanishing | residual zero iff the same finite identification; zero+nonzero generic identity forces centeredness |
| 76 | profile-valued occurrence carrier and exact source routing/coarsening | `CanonicalThetaCoarsenedMellinIntertwining` | on a nonzero parent, desired scaled coarsening iff centered; off-center version refuted |
| 77 | fixed full-profile logarithmic translation and exact finite Mellin covariance | positive occurrence-detail Green term | proposed detail is identically zero; exact nonzero eigen-transport forces centeredness |
| 78 | authenticated arithmetic-scale incidence, isometric positive reservoir, and canonical routing | `CanonicalFiniteEulerMellinCorrelationIdentified` plus visible seam closure | correlation identity is equivalent to the signed defect law; no constructor; completed alias is just completed boundary zero |
| 79 | reversible AP/Weil suspension, fixed prime-log determinant, global theta/Mellin=`eepXi`, scalar relative response=`eepXi` | independent self-adjoint operator realizing the same counterterm | scalar function equality is closed; spectral realization is not |
| 80 | fixed self-adjoint source colligation and complete Weyl/Herglotz calculus | `FixedSourceThetaCountertermRealization` | exact-name census finds definition plus conditional consequences only |

The post-ledger cumulative composition therefore terminates at one of three equivalent kinds of statement: an exact weighted energy/correlation identity, a graph/Weyl realization identity, or zero-location itself.  No wave supplies one from the closed incidence/operator constructions.

### Exact theorem-type reconciliation

The distinction between closed mechanics, classifications, and old-gate constructors can be read directly from these current theorem types.

Unconditional mechanics/analytic identities:

```lean
nativeConditionalFoldCompletionBoundary :
  ConditionalFoldCompletionBoundary

nativeFiniteConditionalGreenEulerMellinBridge
    (cutoff : ℕ) (point : SpectralPoint) :
  FiniteConditionalGreenEulerMellinBridge cutoff point

foldCAPHermitianFredholmRealization :
  FoldCAPHermitianFredholmRealization

uncenteredNativeThetaReadout_eq_eepXi (s : ℂ) :
  uncenteredNativeThetaReadout s = EEPRH.Hat.eepXi s

nativeThetaCAPRelativeResponse_eq_eepXi
    {s : ℂ}
    (hs : (1 : ℝ) / 2 < s.re) :
  nativeThetaCAPRelativeResponse s = EEPRH.Hat.eepXi s
```

Equivalences/classifications, not constructors:

```lean
finiteIdentification_iff_roleSeparatedEnergyMatch
    (cutoff : ℕ) (point : SpectralPoint)
    (state : SpectralHatHilbert) :
  HasFiniteConditionalGreenEulerMellinIdentification cutoff point state ↔
    RoleSeparatedSourceOccurrenceEnergyMatch cutoff point state

finiteResidual_eq_zero_iff_identification
    (cutoff : ℕ) (point : SpectralPoint)
    (state : SpectralHatHilbert) :
  finiteConditionalGreenEulerMellinResidual cutoff point state = 0 ↔
    HasFiniteConditionalGreenEulerMellinIdentification cutoff point state

canonicalThetaCoarsenedMellinIntertwining_iff_centered
    (radius : ℝ) (point : SpectralPoint)
    {parent : ThetaProfileParentHilbert 0}
    (hparent : parent ≠ 0) :
  CanonicalThetaCoarsenedMellinIntertwining radius point parent ↔
    point.1 = (1 / 2 : ℝ)

canonicalFiniteEulerMellinCorrelationIdentified_iff_boundary_zero
    (depth : ℕ) (role : EEPPortRole)
    (radius a : ℝ) (alpha : ℂ) :
  CanonicalFiniteEulerMellinCorrelationIdentified depth radius a alpha ↔
    canonicalFiniteEulerPolarizedCAPBoundary
      depth role radius a alpha = 0

primitiveEulerCAPScaleSeamClosureLaw_iff_criticalLine :
  PrimitiveEulerCAPScaleSeamClosureLaw ↔
    FiniteEulerClosedBoundaryCriticalLine
```

The all-source positive-conclusion search finds no declaration of any of the following forms:

```lean
HasFiniteConditionalGreenEulerMellinIdentification ...
CanonicalThetaCoarsenedMellinIntertwining ...
CanonicalFiniteEulerMellinCorrelationIdentified ...
CompletedCanonicalEulerMellinCorrelationIdentified ...
ThetaNormalizedCAPMellinIntertwining
ThetaCAPPrimitiveReservoirIntertwining ...
ThetaCAPTailGluingLaw
FixedSourceThetaCountertermRealization
```

without first taking that same predicate, an equivalent equality/centeredness law, or a stronger terminal premise.  This is the exact sense in which later waves discharge the mechanics but not the old load-bearing predicate.

## Correlation, closure, and tail predicates

The late finite/canonical names were checked individually rather than inferred from their route labels:

- `CanonicalThetaCoarsenedMellinIntertwining` occurs only in its definition, its iff-centered classification, and an off-center negation theorem.  There is no constructor.
- `CanonicalFiniteEulerMellinCorrelationIdentified` is an exact correlation equality.  It is equivalent to the signed Mellin defect law and, through the polarized projection, to a finite boundary-zero statement.  None of those names is constructed.
- `CompletedCanonicalEulerMellinCorrelationIdentified` is definitionally the completed polarized boundary being zero.  It occurs only at its definition and a `#check`; no theorem consumes or constructs it.
- `EveryNativeXiZeroHasTwoSidedCompletedPolarizedCAPClosure` requires the completed boundary to vanish for both `a = 1` and `a = -1`; it implies critical-line centeredness.  The primitive refinement factorization is equivalent to this closure because the ordinary refinement increment is proved zero.
- `ThetaNormalizedCAPMellinIntertwining` is a universal equality between parameter-weighted transfer and the raw next CAP component at every native Xi zero.  It has one definition and one consequence, and no constructor.
- `ThetaCAPPrimitiveReservoirIntertwining` has no constructor.  `ThetaCAPTailGluingLaw` stores that intertwining and a one-annulus Green law as structure fields; no structure inhabitant is declared.  Closedness plus the intertwining forces centeredness under the stated nonzero collar condition.
- `PrimitiveEulerCAPScaleSeamClosureLaw` is equivalent to `FiniteEulerClosedBoundaryCriticalLine`, whose definition already writes `sigma = 1/2` at every native Xi zero.

## Structure-field audit

The terminal structure arguments do not manufacture their own load-bearing fields:

- `EEPSpectralApproximation` stores finite Hermitian approximants, zero-free normalizers, and locally uniform convergence to `eepXi`.
- `ChiralHatXiSelfAdjointCompletion` stores the entire determinant convergence needed to produce an `EEPSpectralApproximation`.
- `CenteredThetaCAPPencil` stores the Xi-zero mode equation, visible nonzero condition, and symmetric centered pencil.
- `FullScaleEulerThetaHilbertCompletion` stores positive completions, injective maps, gauge intertwining, Xi-zero mode/nonzero data, and symmetry; its conversion merely repackages those fields.
- `CAPCellEnergyDecomposition` stores the all-current positive energy decomposition and boundary-remainder vanishing rule; its canonical extractor is conditional on the supplied structure.
- `ThetaMellinCAPCertificate` stores a nonnegative residual/lossless ledger.  Pointwise nonemptiness is iff the left-half-plane inequality.
- the legacy `EulerEEPRealization`, `HatEulerEEPData`, `JointEulerRealization`, `ExpandingModeDetector`, and `EulerModeBridge` store the zero-mode exclusion/bridge data that imply the critical-line hypothesis.

No instance synthesizes any of these propositions.  The 43 terminal theorem types have no implicit typeclass premises; the only implicit mathematical parameters are the displayed legacy carriers/scale.

## `Classical.choice` and nonemptiness

There are four direct `Classical.choice` sites in the 531-file assignment that touch the audited route:

1. choosing a `PositiveThetaSpectralLift` from `hlifts sigma tau hzero`;
2. choosing a `ForwardAdmissibleCompletion` from `hfibres sigma tau hzero`;
3. choosing a core graph approximation from `happrox sigma tau hzero`; and
4. choosing a completed graph approximation from `happrox sigma tau hzero`.

In every case the `Nonempty` proof is an explicit function argument.  The corresponding universal nonemptiness predicate is unresolved or equivalent to centeredness.  Choice never proves it.

`NativeCanonicalChoiceLift` also uses `Classical.choose` to obtain a preimage from an independently proved surjective Hilbert-space equivalence; that use constructs ordinary carrier data and does not produce admission or RH.

## Admissions and trust boundary

The source-wide comment-stripped scan finds no project `axiom`, `opaque`, `sorry`, or `admit`.  There are no unsafe declarations.  Twenty-four `native_decide` sites occur in geometry/frontier modules outside the shortest RH dependency closure; none constructs a terminal premise and none was executed during this audit.

Standard `#print axioms` results expose logical foundations such as `propext`, `Classical.choice`, and `Quot.sound`, but explicit proposition-valued arguments do not appear in that list.  Consequently, a clean axiom print does not turn any conditional terminal into a closed theorem.

## Phase-3 conclusion

Every terminal premise is either:

- exactly the native/classical Xi zero-location law;
- proved equivalent to it;
- a stronger graph, energy, determinant, or realization package with no inhabitant; or
- a legacy structure whose existence is itself equivalent to or consumes RH.

Later modules discharge many earlier *structural* and *analytic* tasks, including the formerly open centered theta/Mellin=`eepXi` identity.  Exhaustive cumulative composition still does not discharge the first mathematical zero-location gate.  The formal status is therefore a valid conditional reduction with no closed proof of `RiemannHypothesis` in the supplied snapshot.
