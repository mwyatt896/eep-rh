# Phase 1 — terminal `RiemannHypothesis` theorem census

## Finding

No source declaration has exact closed type `RiemannHypothesis`.  Every project theorem whose conclusion is Mathlib's `RiemannHypothesis` has at least one explicit mathematical premise, a structure argument carrying such a premise, or (for equivalence/constructor declarations) RH itself as an input.  The census below records all 43 source theorem conclusions, including the legacy bridge routes, with exact types and axiom evidence.

Compilation and standard logical axiom output do not discharge an explicit proposition-valued argument.  In particular, `P ↔ RiemannHypothesis` is classified as an equivalence, not as construction of `P`.

## Exhaustive source census

The comment-stripped source census found **43 theorem declarations whose outer conclusion is `RiemannHypothesis`**.  It also found two RH equivalences, one constructor taking RH as input, and one obstruction taking `¬ RH`; those are recorded after the table and are not terminal proofs.  `autoImplicit` is disabled package-wide, so the binders shown below are the complete explicit/implicit theorem interfaces.  Except where a longer namespace is written, `N.` abbreviates `EEPRH.HatHull.AnalyticEEP.Native…` only in the route column; theorem names in the first column are fully qualified.

| # | fully qualified theorem | exact type / immediate premise | closed? | premise status | route family |
|---:|---|---|---|---|---|
| 1 | `EEPRH.Hat.riemannHypothesis_of_eepSpectralApproximation` | `(A : EEPSpectralApproximation) : RiemannHypothesis` | no | no inhabitant constructed | finite Hermitian spectral approximation |
| 2 | `EEPRH.HatHull.AnalyticEEP.NativeAnalyticEEPBoundaryFirewall.riemannHypothesis_of_currentDerivedMellinSelection` | `(hselection : CurrentDerivedMellinSelection) : RiemannHypothesis` | no | proved equivalent to native Mellin selection / critical-line law | analytic firewall |
| 3 | `EEPRH.HatHull.AnalyticEEP.NativeAnalyticEEPBoundaryFirewall.riemannHypothesis_of_eepForwardAdmission` | `(hadmission : EEPForwardAdmission) : RiemannHypothesis` | no | proved equivalent to `NativeXiCriticalLineLaw` | analytic firewall |
| 4 | `EEPRH.HatHull.AnalyticEEP.NativeCanonicalChoiceLift.riemannHypothesis_of_choice_on_admitted_completions` | `(hfibres : EveryZeroHasForwardAdmissibleCompletion) : RiemannHypothesis` | no | nonempty fibres are equivalent to admission; choice does not prove them | choice-lift packaging |
| 5 | `EEPRH.HatHull.AnalyticEEP.NativeCanonicalEulerPolarizedCAPRefinementGreenAudit.riemannHypothesis_of_twoSidedPrimitiveRefinementGreenFactorization` | `(hfactor : EveryNativeXiZeroHasTwoSidedPrimitiveRefinementGreenFactorization) : RiemannHypothesis` | no | equivalent to two-sided closure, hence critical-line law | polarized refinement Green |
| 6 | `EEPRH.HatHull.AnalyticEEP.NativeCanonicalEulerPolarizedCAPXiBoundary.riemannHypothesis_of_twoSidedCompletedPolarizedCAPClosure` | `(hclosure : EveryNativeXiZeroHasTwoSidedCompletedPolarizedCAPClosure) : RiemannHypothesis` | no | unresolved universal Xi-zero closure | polarized CAP Xi boundary |
| 7 | `EEPRH.HatHull.AnalyticEEP.NativeCenteredThetaGaugePencil.CenteredThetaCAPPencil.riemannHypothesis` | `(pencil : CenteredThetaCAPPencil) : RiemannHypothesis` | no | structure contains the centered Xi-zero spectral obligations as fields | centered theta/CAP pencil |
| 8 | `EEPRH.HatHull.AnalyticEEP.NativeClosedEulerRestrictedPositiveFibre.riemannHypothesis_of_everyClosedEulerHasPairedPositiveFibre` | `(hfibre : EveryClosedEulerHasPairedPositiveFibre) : RiemannHypothesis` | no | proved equivalent to `NativeXiCriticalLineLaw` | restricted positive fibre |
| 9 | `EEPRH.HatHull.AnalyticEEP.NativeContinuousThetaXiZeroCanonicalCarrier.riemannHypothesis_of_canonicalPositiveAdmissions` | `(hadmission : HasCanonicalPositiveAdmissionsForAllNativeXiZeros) : RiemannHypothesis` | no | universal canonical graph admission unresolved | continuous-theta canonical carrier |
| 10 | `EEPRH.HatHull.AnalyticEEP.NativeContinuousThetaXiZeroPositiveLift.riemannHypothesis_of_positiveThetaSpectralLifts` | `(hlifts : HasPositiveLiftsForAllNativeXiZeros) : RiemannHypothesis` | no | universal Xi-zero positive lift unresolved | continuous-theta positive lift |
| 11 | `EEPRH.HatHull.AnalyticEEP.NativeEulerAPFixedSourceThetaRealizationBoundary.riemannHypothesis_of_fixedSourceThetaCountertermRealization` | `(hrealization : FixedSourceThetaCountertermRealization) : RiemannHypothesis` | no | fixed, parameter-independent source realization not constructed | fixed-source Weyl/theta |
| 12 | `EEPRH.HatHull.AnalyticEEP.NativeEulerCAPClosingRoute.riemannHypothesis_of_paperDirectCAPToAdmission` | `(hadmission : PaperDirectCAPToAdmission) : RiemannHypothesis` | no | proved equivalent to `EEPForwardAdmission` and critical-line law | paper direct CAP route |
| 13 | `EEPRH.HatHull.AnalyticEEP.NativeEulerCAPClosingRoute.riemannHypothesis_of_eulerCAPCellEnergyDecomposition` | `(decomposition : CAPCellEnergyDecomposition) : RiemannHypothesis` | no | decomposition contains/produces unproved lossless detail ledger | paper legacy energy route |
| 14 | `EEPRH.HatHull.AnalyticEEP.NativeEulerCAPEndpointXiObservabilityExecution.riemannHypothesis_of_finitePrimitiveEndpointXiObservability` | `(hobs : EveryNativeXiZeroHasFinitePrimitiveEndpointXiObservability) : RiemannHypothesis` | no | proved equivalent through role-scale closure to critical-line law | endpoint observability |
| 15 | `EEPRH.HatHull.AnalyticEEP.NativeEulerCAPPrimitivePositiveFactorizationBoundary.riemannHypothesis_of_everyPositiveSquare` | `(hpositive : EveryNativeXiZeroHasCAPMellinPositiveSquare) : RiemannHypothesis` | no | proved equivalent to native Mellin selection / critical-line law | primitive positive square |
| 16 | `EEPRH.HatHull.AnalyticEEP.NativeEulerCAPRoleScaleProgramBoundary.riemannHypothesis_of_authenticatedRoleScaleClosure` | `(hclosure : EveryNativeXiZeroHasAuthenticatedRoleScaleClosure) : RiemannHypothesis` | no | proved equivalent to endpoint admission / critical-line law | role-scale closure |
| 17 | `EEPRH.HatHull.AnalyticEEP.NativeEulerCAPSameCurrentPositiveGreen.riemannHypothesis_of_everyCompletedSameCurrentPositiveGreen` | `(hgreen : EveryNativeXiZeroHasCompletedSameCurrentPositiveGreenIdentity) : RiemannHypothesis` | no | completed Euler–Green identity unresolved; implies selection | same-current Green |
| 18 | `EEPRH.HatHull.AnalyticEEP.NativeEulerMellinArithmeticCAPScattering.riemannHypothesis_of_nativeXiArithmeticCAPScatteringAdmission` | `(hadmission : NativeXiArithmeticCAPScatteringAdmission) : RiemannHypothesis` | no | proved equivalent to critical-line law | arithmetic CAP scattering |
| 19 | `EEPRH.HatHull.AnalyticEEP.NativeEulerMellinCrossCarrierFactorization.riemannHypothesis_of_nativeXiPrimitiveCrossCarrierAdmission` | `(hadmission : NativeXiPrimitiveCrossCarrierAdmission) : RiemannHypothesis` | no | proved equivalent to critical-line law | cross-carrier factorization |
| 20 | `EEPRH.HatHull.AnalyticEEP.NativeFaithfulHatCylinderEulerAdmissionBoundary.riemannHypothesis_of_canonicalEulerFaithfulAdmission` | `(hadmission : EveryNativeXiZeroHasCanonicalEulerFaithfulAdmission) : RiemannHypothesis` | no | universal canonical Euler admission unresolved | faithful Hat cylinder |
| 21 | `EEPRH.HatHull.AnalyticEEP.NativeFaithfulHatThetaCompletedGraphLimit.riemannHypothesis_of_canonicalEulerCompletedApproximations` | `(happrox : HasCanonicalEulerCompletedApproximations) : RiemannHypothesis` | no | convergence/graph approximations unresolved | completed graph limit |
| 22 | `EEPRH.HatHull.AnalyticEEP.NativeFixedPositivePrimitiveEulerCAPCarrier.riemannHypothesis_of_fixedPositiveEulerMellinPassivity` | `(hpassive : FixedPositiveEulerMellinPassivity) : RiemannHypothesis` | no | definitionally changes to `NativeXiMellinModeSelection` | fixed positive carrier |
| 23 | `EEPRH.HatHull.AnalyticEEP.NativeFullScaleEulerThetaPencil.FullScaleEulerThetaHilbertCompletion.riemannHypothesis` | `(completion : FullScaleEulerThetaHilbertCompletion) : RiemannHypothesis` | no | structure maps to centered pencil; no inhabitant | full-scale theta pencil |
| 24 | `EEPRH.HatHull.AnalyticEEP.NativeGeneratedCompleteEEP.riemannHypothesis_of_everyClosedEulerInCompleteEEP` | `(hcomplete : EveryClosedEulerInCompleteEEP) : RiemannHypothesis` | no | proved equivalent to `NativeXiCriticalLineLaw` | generated complete EEP |
| 25 | `EEPRH.HatHull.AnalyticEEP.NativeGlobalEulerModeBoundary.riemannHypothesis_of_discreteGlobalEulerModes` | `(hrealize : HasDiscreteGlobalEulerModeRealization) : RiemannHypothesis` | no | global mode realization not constructed | discrete global modes |
| 26 | `EEPRH.HatHull.AnalyticEEP.NativeHatXiSelfAdjointCompletion.riemannHypothesis_of_chiralHatXiSelfAdjointCompletion` | `(completion : ChiralHatXiSelfAdjointCompletion) : RiemannHypothesis` | no | spectral approximation/convergence structure uninhabited | chiral Hat determinant |
| 27 | `EEPRH.HatHull.AnalyticEEP.NativeIntrinsicEulerCenteredPencil.riemannHypothesis_of_intrinsicEulerCenteredPencil` | `(generator : IntrinsicEulerScaleGenerator) (hequation : HasIntrinsicEulerPencilEquation generator) (hsymmetric : HasIntrinsicEulerPencilSymmetry generator) : RiemannHypothesis` | no | equation and symmetry are the unresolved parameter-shaped mode obligations | intrinsic centered pencil |
| 28 | `EEPRH.HatHull.AnalyticEEP.NativeIntrinsicWeightedCompletion.riemannHypothesis_of_everyClosedEulerHasWeightedCompletion` | `(hcompletion : EveryClosedEulerHasWeightedCompletion) : RiemannHypothesis` | no | proved equivalent to `EEPForwardAdmission` | intrinsic weighted completion |
| 29 | `EEPRH.HatHull.AnalyticEEP.NativePaperCAPMellinLedger.riemannHypothesis_of_paperIntrinsicLosslessLedger` | `(hledger : PaperIntrinsicLosslessLedger) : RiemannHypothesis` | no | proved equivalent to source-level selection | paper lossless ledger |
| 30 | `EEPRH.HatHull.AnalyticEEP.NativePaperCAPMellinLedger.riemannHypothesis_of_paperIntrinsicCAPDetailLedger` | `(extractor : IntrinsicCAPDetailExtractor) (hdetail : PaperIntrinsicCAPDetailLedger extractor) : RiemannHypothesis` | no | equation (3.15) ledger not constructed | paper detail extractor |
| 31 | `EEPRH.HatHull.AnalyticEEP.NativePrimitiveIncidenceEulerAdmission.riemannHypothesis_of_nativeZeroPrimitiveArithmeticRouting` | `(hrouting : NativeZeroPrimitiveArithmeticRouting) : RiemannHypothesis` | no | alias of universal positive-fibre/critical-line obligation | primitive arithmetic routing |
| 32 | `EEPRH.HatHull.AnalyticEEP.NativeProfileFaithfulHatThetaCoreGraphApproximation.riemannHypothesis_of_canonicalThetaCoreGraphApproximations` | `(happrox : HasCanonicalThetaCoreGraphApproximations) : RiemannHypothesis` | no | core-graph convergence unresolved | profile-faithful graph |
| 33 | `EEPRH.HatHull.AnalyticEEP.NativeProfileFaithfulHatThetaSourceAwareEndpointAdmission.riemannHypothesis_of_sourceAwareMarkedEndpointAdmission` | `(hadmission : EveryNativeXiZeroHasSourceAwareMarkedEndpointAdmission) : RiemannHypothesis` | no | proved equivalent to critical-line law | source-aware endpoint |
| 34 | `EEPRH.HatHull.AnalyticEEP.NativeRiemannReduction.riemannHypothesis_of_nativeXiCriticalLine` | `(hcritical : NativeXiCriticalLineLaw) : RiemannHypothesis` | no | premise is exactly native Xi-zero centeredness | shortest native reduction |
| 35 | `EEPRH.HatHull.AnalyticEEP.NativeRiemannReduction.riemannHypothesis_of_nativeXiZeroModePassivity` | `(hpassive : NativeXiZeroModePassivity) : RiemannHypothesis` | no | proved equivalent to `NativeXiCriticalLineLaw` | zero-mode passivity |
| 36 | `EEPRH.HatHull.AnalyticEEP.NativeRiemannReduction.riemannHypothesis_of_nativeXiMellinModeSelection` | `(hselection : NativeXiMellinModeSelection) : RiemannHypothesis` | no | proved equivalent to critical-line law | Mellin selection |
| 37 | `EEPRH.HatHull.AnalyticEEP.NativeRiemannReduction.riemannHypothesis_of_nativeXiMellinScalarReservoirWitness` | `(hwitness : NativeXiMellinScalarReservoirWitness) : RiemannHypothesis` | no | proved equivalent to critical-line law via selection | scalar reservoir energy |
| 38 | `EEPRH.HatHull.AnalyticEEP.NativeThetaMellinCAPCertificate.riemannHypothesis_of_universal_thetaMellinCAPCertificate` | `(hcert : ∀ sigma tau : ℝ, nativeXiEEP sigma tau = 0 → Nonempty (ThetaMellinCAPCertificate sigma tau)) : RiemannHypothesis` | no | certificate nonemptiness is proved iff `sigma ≤ 1/2`; universal form is equivalent to critical-line law | theta–Mellin CAP certificate |
| 39 | `EEPRH.HatHull.AnalyticEEP.NativeThetaWeightedHatCAPCanonicalSystemBoundary.riemannHypothesis_of_thetaWeightedEndpointAdmission` | `(hadmission : EveryNativeXiZeroHasThetaWeightedEndpointAdmission) : RiemannHypothesis` | no | proved equivalent to critical-line law | theta-weighted endpoint |
| 40 | `EEPRH.Hat.riemannHypothesis_of_eepXi_critical` | `(hcritical : ∀ s : ℂ, eepXi s = 0 → s.re = (1 / 2 : ℝ)) : RiemannHypothesis` | no | exact completed-Xi zero-location premise | classical/native Xi bridge |
| 41 | `EEPRH.riemannHypothesis_of_joint_eep` | `{X : JointPatchTower} (Z : JointEulerRealization X IsNontrivialRiemannZero) (D : ExpandingModeDetector X) (B : EulerModeBridge X IsNontrivialRiemannZero Z D) (hreflect : HasCriticalReflection IsNontrivialRiemannZero) : RiemannHypothesis` | no | bridge and detector are explicit mathematical premises | legacy joint tower |
| 42 | `EEPRH.riemannHypothesis_of_eep` | `{S : GlobalEEPSystem} (E : EulerEEPRealization S IsNontrivialRiemannZero) : RiemannHypothesis` | no | realization has expanding-mode exclusion field; no concrete inhabitant | abstract realization |
| 43 | `EEPRH.riemannHypothesis_of_hat_eep` | `{S : GlobalEEPSystem} {η : ℝ} (hη : 1 < η) (D : HatEulerEEPData S IsNontrivialRiemannZero η) : RiemannHypothesis` | no | Hat data packages the unresolved realization obligation | legacy Hat realization |

No terminal theorem has an implicit typeclass argument.  The only implicit mathematical parameters are the displayed `{S}`, `{X}`, and `{η}` binders in the three legacy routes; their structure arguments remain explicit and load-bearing.

## `#print axioms` evidence

`FORMAL_TERMINAL_AXIOM_RESULTS.tsv` has one row for each of the 43 candidates.  Every row has the same reconstructed result:

```text
depends on axioms: [propext, Classical.choice, Quot.sound]
```

Evidence is distinguished rather than silently conflated:

- 23 candidates have a direct cached `#print axioms` message in the current compiler trace artifacts;
- the other 20 were reconciled from their current source proof body and `.ilean` declaration-reference closure to the directly printed base terminals, checking every added dependency for a local axiom or native-decision edge; and
- no terminal route reaches `Lean.ofReduceBool`, a project axiom, or any axiom beyond the displayed three.

Importantly, axiom output says nothing about whether an explicit proposition argument is inhabited.

For fresh replay, `FORMAL_TERMINAL_AXIOM_CENSUS.lean` contains exactly 43 explicit commands and imports only the 36 terminal-owner modules.  Its SHA-256 is

```text
593bb8c920b972fa97859b7451bcd9233ed810549d5e3b47792b17181e791843
```

The same census is partitioned deterministically as `FORMAL_TERMINAL_AXIOM_CENSUS_P01.lean` through `P08.lean`; the per-row partition is recorded in the results TSV.  The replay command is:

```text
lake env lean audit/FORMAL_TERMINAL_AXIOM_CENSUS_P01.lean
```

with `P01` replaced successively by `P02` through `P08`.  A fresh aggregate and `P08` replay were attempted during this audit, but a stale Lean import process was already occupying the same dependency stack; both attempts were stopped before any declaration output rather than waiting on or duplicating that job.  The source/`.ilean` reconciliation above is the evidence used for the 20 rows without a current direct trace.  No million-state or frontier module is imported by the driver.

Source-wide scans found no actual local `axiom`, `opaque`, `sorry`, or `admit` declaration.  Geometry modules outside the terminal closure do use `native_decide`; those facts have a separate `Lean.ofReduceBool` trust boundary and are not dependencies of the shortest native terminal reduction.

## RH mentions that are not terminal proofs

- `EEPRH.riemannHypothesis_iff : RiemannHypothesis ↔ CriticalLineHypothesis IsNontrivialRiemannZero` is an equivalence.
- `EEPRH.exists_eulerEEPRealization_iff_riemannHypothesis : (∃ S, Nonempty (EulerEEPRealization S IsNontrivialRiemannZero)) ↔ RiemannHypothesis` is an equivalence whose reverse direction calls `oneStateEulerRealization_of_rh`.
- `EEPRH.oneStateEulerRealization_of_rh (hRH : RiemannHypothesis) : EulerEEPRealization …` consumes RH; it does not construct RH or an independent realization.
- `NativeHatXiSelfAdjointCompletion.not_nonempty_chiralHatXiSelfAdjointCompletion_of_not_RH` consumes `¬ RiemannHypothesis` to refute a completion; it is an obstruction, not a terminal theorem.

## Phase-1 verdict

The terminal census is **conditional only**.  There is no declaration definitionally equivalent to `theorem eep_riemannHypothesis : RiemannHypothesis := by …`, no closed alias of one, and no hidden project instance carrying the required proposition.
