import EEPRH.AnalyticEEP.NativeCanonicalEulerFusedHodgeDuhamelPhysicalMixedTrace
import EEPRH.AnalyticEEP.NativeCanonicalEulerFusedHodgeDuhamelPhysicalStokesReduction
import EEPRH.AnalyticEEP.NativeThetaProfileScaleGreenAudit

/-!
# Firewall for the Duhamel mixed-trace comparison

The fixed physical incidence operator on the zero-free Duhamel current is a
two-ended positive Dirichlet form.  The corrected Fold/return quantity is a
one-ended signed Green flux.  This file records the exact distinction before
any attempt is made to identify the two completed quantities.

In particular, the proposed mixed-trace closure would force the completed
Duhamel memory to vanish at every native Xi zero.  Since that memory is the
full logarithmic translation defect of the nonzero canonical theta profile,
the closure would impose an exact state-level translation eigenrelation.  The
result is not a consequence of the finite incidence identity proved in the
preceding file.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCanonicalEulerFusedHodgeDuhamelMixedTraceFirewall

open Filter MeasureTheory Topology
open NativeCanonicalEulerFusedHodgeDuhamelPhysicalMixedTrace
open NativeCanonicalEulerFusedHodgeDuhamelPhysicalStokesReduction
open NativeCanonicalEulerFusedHodgeDuhamelPositiveStokesTarget
open NativeCanonicalEulerFusedHodgePhysicalRoleScaleMellinConnection
open NativeCanonicalEulerFusedHodgeRoleTransport
open NativeCanonicalEulerQECCPhysicalRoleScaleStokesBoundary
open NativeCanonicalEulerThetaDuhamelEndpointCompletion
open NativeCanonicalEulerThetaDuhamelEndpointCollars
open NativeCanonicalEulerThetaDuhamelFiniteCutoff
open NativeCanonicalEulerThetaDuhamelScaleMemory
open NativeCenteredThetaGaugePencil
open NativeCompletedXiEEP
open NativeContinuousThetaCAPHilbertCarrier
open NativeContinuousThetaGraphDomain
open NativeContinuousThetaXiZeroCanonicalCarrier
open NativeContinuousThetaXiZeroL2Mode
open NativeCriticalStripDependency
open NativeEulerMellinCrossCarrierFactorization
open NativeFiniteThetaMellinTranslationCovariance
open NativeFullScaleEulerThetaPencil
open NativeHedenmalmThetaGaugeCandidate
open NativeProfileFaithfulHatThetaSynthesis
open NativeProfileFaithfulHatThetaCutoffCompletion
open NativeThetaProfileLogShift
open NativeThetaProfileScaleGreenAudit

noncomputable section

/-! ## The closed theta mode really decays at the upper end -/

/-- At a centered Xi zero, the explicit continuous theta mode tends to zero
at the positive logarithmic end.  This is a direct consequence of the proved
exponential tail bound. -/
theorem centeredThetaMode_tendsto_atTop_of_centeredXi
    (alpha : ℂ) (hzero : centeredXiEEP alpha = 0) :
    Tendsto (centeredThetaMode alpha) atTop (nhds 0) := by
  have hnorm :
      Tendsto (fun x : ℝ => ‖centeredThetaMode alpha x‖)
        atTop (nhds 0) := by
    apply squeeze_zero'
    · exact Eventually.of_forall fun x => norm_nonneg _
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      exact norm_centeredThetaMode_le_of_nonneg_of_centeredXi
        alpha hzero hx
    · have hrate : 0 < closedThetaTailRate alpha :=
      closedThetaTailRate_pos alpha
      have hlinear :
        Tendsto (fun x : ℝ => closedThetaTailRate alpha * x)
          atTop atTop :=
        (tendsto_const_mul_atTop_of_pos hrate).2 Filter.tendsto_id
      have hexp :
        Tendsto
          (fun x : ℝ => Real.exp (-(closedThetaTailRate alpha * x)))
          atTop (nhds 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero.comp hlinear
      convert hexp.mul_const (positiveThetaTailMass alpha) using 1 <;>
        simp only [neg_mul, zero_mul]
  apply NormedAddGroup.tendsto_nhds_zero.mpr
  intro ε hε
  have heventually := (Metric.tendsto_nhds.mp hnorm) ε hε
  filter_upwards [heventually] with x hx
  simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hx

/-! ## What the proposed closure actually forces -/

/-- The proposed completed mixed-trace closure forces the completed positive
Duhamel occurrence to vanish at every native Xi zero.  This theorem uses only
the already proved reduction and its critical-line consequence; it does not
assume RH separately. -/
theorem positiveCompletedDuhamelOccurrence_eq_zero_of_closure
    (hclosure : HasCanonicalXiZeroDuhamelPhysicalStokesClosure)
    {sigma tau : ℝ}
    (hzero : nativeXiEEP sigma tau = 0) :
    canonicalFusedThetaDuhamelPositiveCompletedInteriorOccurrence hzero = 0 := by
  have hcritical : sigma = (1 / 2 : ℝ) :=
    nativeXiCriticalLine_of_duhamelPhysicalStokesClosure hclosure
      sigma tau hzero
  have hm : hierarchyMultiplier (sigma, tau) = 1 := by
    exact (hierarchyMultiplier_eq_one_iff_centered (sigma, tau)).2 hcritical
  have hpairingZero :
      carrierPhysicalRoleScaleIncidenceGreenPairing
          (NativeCanonicalEulerTileCarrier.canonicalCarrier sigma tau) = 0 := by
    rw [carrierPhysicalRoleScaleIncidenceGreenPairing_eq_mismatch_of_nativeXiEEP_eq_zero
        (NativeCanonicalEulerTileCarrier.canonicalCarrier sigma tau) hzero,
      NativeCanonicalEulerCorrectedBoundaryScaleFlux.correctedBoundaryScaleFluxMismatch_of_nativeXiEEP_eq_zero
        (NativeCanonicalEulerTileCarrier.canonicalCarrier sigma tau) hzero,
      hm]
    ring
  have hbulkZero :
      canonicalFusedThetaDuhamelPositiveCompletedBulkEnergy hzero = 0 := by
    rw [← carrierPhysicalRoleScaleIncidenceGreenPairing_eq_completedBulk
      hclosure hzero]
    exact hpairingZero
  unfold canonicalFusedThetaDuhamelPositiveCompletedBulkEnergy at hbulkZero
  have hnormSq :
      ‖canonicalFusedThetaDuhamelPositiveCompletedInteriorOccurrence hzero‖ ^ 2 = 0 := by
    nlinarith
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnormSq)

/-- Faithfulness of the occurrence-wise positive CAP promotion. -/
theorem positiveThetaProfileOccurrence_injective (depth : ℕ) :
    Function.Injective
      (NativeCanonicalEulerFusedHodgePositiveCrossRoleOccurrenceGreen.positiveThetaProfileOccurrence
        depth) := by
  intro left right heq
  apply PiLp.ext
  intro occurrence
  apply continuousThetaCAPPositiveEmbedding_injective
  have hpoint := congrArg (fun state => state occurrence) heq
  simpa [NativeCanonicalEulerFusedHodgePositiveCrossRoleOccurrenceGreen.positiveThetaProfileOccurrence]
    using hpoint

/-- Vanishing of the promoted completed Duhamel occurrence forces vanishing
of the underlying complete coefficient-profile memory.  Every map in this
chain is faithful: positive CAP promotion, role transport, and Hat insertion. -/
theorem completedThetaDuhamelMemoryProfile_eq_zero_of_positiveOccurrence_eq_zero
    {sigma tau : ℝ}
    (hzero : nativeXiEEP sigma tau = 0)
    (hoccurrence :
      canonicalFusedThetaDuhamelPositiveCompletedInteriorOccurrence hzero = 0) :
    completedThetaDuhamelMemoryProfile
        (centeredSpectralParameter sigma tau)
        physicalHierarchyLogStep
        (centeredXiEEP_eq_zero_of_nativeXiEEP_eq_zero hzero) = 0 := by
  have htransport :
      canonicalFusedThetaDuhamelCompletedInteriorOccurrence hzero = 0 := by
    apply positiveThetaProfileOccurrence_injective 0
    simpa [canonicalFusedThetaDuhamelPositiveCompletedInteriorOccurrence,
      NativeCanonicalEulerFusedHodgePositiveCrossRoleOccurrenceGreen.positiveThetaProfileOccurrence_zero]
      using hoccurrence
  unfold canonicalFusedThetaDuhamelCompletedInteriorOccurrence at htransport
  have hhat :
      thetaProfileHatJ 1
          (completedThetaDuhamelMemoryProfile
            (centeredSpectralParameter sigma tau)
            physicalHierarchyLogStep
            (centeredXiEEP_eq_zero_of_nativeXiEEP_eq_zero hzero)) = 0 := by
    apply (thetaProfileArithmeticScaleRoleTransport 0 .archimedean .boundary).injective
    simpa using htransport
  apply (thetaProfileHatJ 1).injective
  simpa using hhat

/-- Consequently the proposed mixed-trace closure forces the full canonical
theta coefficient profile to satisfy an exact logarithmic-translation
eigenrelation at every native Xi zero. -/
theorem canonicalThetaProfile_exactScaleEigenmode_of_closure
    (hclosure : HasCanonicalXiZeroDuhamelPhysicalStokesClosure)
    {sigma tau : ℝ}
    (hzero : nativeXiEEP sigma tau = 0) :
    thetaProfileLogShift physicalHierarchyLogStep
        (canonicalThetaCoefficientProfile
          (centeredSpectralParameter sigma tau)
          (centeredXiEEP_eq_zero_of_nativeXiEEP_eq_zero hzero)) =
      centeredThetaLogMellinMultiplier
          (centeredSpectralParameter sigma tau)
          physicalHierarchyLogStep •
        canonicalThetaCoefficientProfile
          (centeredSpectralParameter sigma tau)
          (centeredXiEEP_eq_zero_of_nativeXiEEP_eq_zero hzero) := by
  have hmemory :=
    completedThetaDuhamelMemoryProfile_eq_zero_of_positiveOccurrence_eq_zero
      hzero
      (positiveCompletedDuhamelOccurrence_eq_zero_of_closure hclosure hzero)
  rw [completedThetaDuhamelMemoryProfile_eq_scaleDefect] at hmemory
  exact sub_eq_zero.mp hmemory

/-! ## The two-term closure is stronger than the desired Green law -/

/-- Vanishing of the completed Duhamel memory upgrades to a pointwise
vanishing theorem.  Continuity is essential: it turns the `L²` equality
back into an equality of the explicit theta/CAP current at every scale. -/
theorem thetaDuhamelEnergyFiber_eq_zero_of_completedMemory_eq_zero
    (alpha : ℂ) (a : ℝ) (hzero : centeredXiEEP alpha = 0)
    (hmemory : completedThetaDuhamelMemoryProfile alpha a hzero = 0) :
    thetaDuhamelEnergyFiber alpha a = 0 := by
  have hrepresentative :
      completedThetaDuhamelMemoryProfile alpha a hzero =ᵐ[volume]
        thetaDuhamelEnergyFiber alpha a :=
    (memLp_two_thetaDuhamelEnergyFiber alpha a hzero).coeFn_toLp
  have haeZero :
      thetaDuhamelEnergyFiber alpha a =ᵐ[(volume : Measure ℝ)] 0 := by
    rw [hmemory] at hrepresentative
    exact hrepresentative.symm.trans (Lp.coeFn_zero _ _ _)
  exact
    (Continuous.ae_eq_iff_eq (volume : Measure ℝ)
      (continuous_thetaDuhamelEnergyFiber alpha a)
      continuous_const).mp haeZero

/-- The proposed closure therefore forces the *explicit pointwise* theta
mode to obey a homogeneous scale eigen-equation.  This is stronger than the
affine Duhamel equation actually proved from the theta source. -/
theorem centeredThetaMode_pointwiseScaleEigen_of_closure
    (hclosure : HasCanonicalXiZeroDuhamelPhysicalStokesClosure)
    {sigma tau : ℝ}
    (hzero : nativeXiEEP sigma tau = 0) (x : ℝ) :
    centeredThetaMode (centeredSpectralParameter sigma tau)
        (x - physicalHierarchyLogStep) =
      centeredThetaLogMellinMultiplier
          (centeredSpectralParameter sigma tau)
          physicalHierarchyLogStep *
        centeredThetaMode (centeredSpectralParameter sigma tau) x := by
  let alpha := centeredSpectralParameter sigma tau
  let hcentered : centeredXiEEP alpha = 0 :=
    centeredXiEEP_eq_zero_of_nativeXiEEP_eq_zero hzero
  have hmemory :
      completedThetaDuhamelMemoryProfile alpha physicalHierarchyLogStep
          hcentered = 0 :=
    completedThetaDuhamelMemoryProfile_eq_zero_of_positiveOccurrence_eq_zero
      hzero
      (positiveCompletedDuhamelOccurrence_eq_zero_of_closure hclosure hzero)
  have hpointwise := congrFun
    (thetaDuhamelEnergyFiber_eq_zero_of_completedMemory_eq_zero
      alpha physicalHierarchyLogStep hcentered hmemory) x
  rw [thetaDuhamelEnergyFiber_eq_canonicalClosedDefect
      alpha physicalHierarchyLogStep x hcentered] at hpointwise
  have hprojected := congrArg closedThetaEnergyCoefficientProjection hpointwise
  simpa [canonicalClosedThetaCoefficientFunction, sub_eq_zero] using hprojected

/-- At every native Xi zero, the norm of the explicit lower theta mode would
be periodic with the nonzero physical logarithmic Hat step. -/
theorem norm_centeredThetaMode_periodic_of_closure
    (hclosure : HasCanonicalXiZeroDuhamelPhysicalStokesClosure)
    {sigma tau : ℝ}
    (hzero : nativeXiEEP sigma tau = 0) :
    Function.Periodic
      (fun x : ℝ =>
        ‖centeredThetaMode (centeredSpectralParameter sigma tau) x‖)
      physicalHierarchyLogStep := by
  have hcritical : sigma = (1 / 2 : ℝ) :=
    nativeXiCriticalLine_of_duhamelPhysicalStokesClosure hclosure
      sigma tau hzero
  have hmultiplierNorm :
      ‖centeredThetaLogMellinMultiplier
          (centeredSpectralParameter sigma tau)
          physicalHierarchyLogStep‖ = 1 := by
    rw [norm_centeredThetaLogMellinMultiplier_physicalHierarchyLogStep,
      hierarchyMultiplier_eq_one_iff_centered]
    exact hcritical
  intro x
  have heigen :=
    centeredThetaMode_pointwiseScaleEigen_of_closure hclosure hzero
      (x + physicalHierarchyLogStep)
  have hargument :
      x + physicalHierarchyLogStep - physicalHierarchyLogStep = x := by ring
  rw [hargument] at heigen
  have hnorm := congrArg norm heigen
  rw [norm_mul, hmultiplierNorm, one_mul] at hnorm
  exact hnorm.symm

/-- A continuous theta mode which is periodic along a positive Hat step and
tends to zero at the upper scale end must vanish identically. -/
theorem centeredThetaMode_eq_zero_of_periodic_of_tendsto
    (alpha : ℂ) (a : ℝ) (ha : 0 < a)
    (hperiodic : Function.Periodic
      (fun x : ℝ => ‖centeredThetaMode alpha x‖) a)
    (htail : Tendsto (centeredThetaMode alpha) atTop (nhds 0)) :
    centeredThetaMode alpha = 0 := by
  funext x
  have hscale :
      Tendsto (fun n : ℕ => x + (n : ℝ) * a) atTop atTop :=
    tendsto_atTop_add_const_left atTop x
      (tendsto_natCast_atTop_atTop.atTop_mul_const ha)
  have hnormTail :
      Tendsto
        (fun n : ℕ => ‖centeredThetaMode alpha (x + (n : ℝ) * a)‖)
        atTop (nhds 0) := by
    simpa [Function.comp_def] using htail.norm.comp hscale
  have hconstant :
      (fun n : ℕ => ‖centeredThetaMode alpha (x + (n : ℝ) * a)‖) =
        fun _ => ‖centeredThetaMode alpha x‖ := by
    funext n
    simpa [Nat.cast_mul] using (hperiodic.nat_mul n x)
  rw [hconstant] at hnormTail
  have hzeroNorm : ‖centeredThetaMode alpha x‖ = 0 :=
    tendsto_nhds_unique tendsto_const_nhds hnormTail
  exact norm_eq_zero.mp hzeroNorm

/-- The proposed two-term mixed-trace closure cannot hold at any actual
native Xi zero.  It would erase the affine theta source, produce a nonzero
`L²` translation eigenmode, and simultaneously force that explicit mode to
vanish by periodicity and tail decay. -/
theorem not_duhamelPhysicalStokesClosure_of_nativeXiZero
    {sigma tau : ℝ} (hzero : nativeXiEEP sigma tau = 0) :
    ¬ HasCanonicalXiZeroDuhamelPhysicalStokesClosure := by
  intro hclosure
  let alpha := centeredSpectralParameter sigma tau
  have hcentered : centeredXiEEP alpha = 0 :=
    centeredXiEEP_eq_zero_of_nativeXiEEP_eq_zero hzero
  have hperiodic :=
    norm_centeredThetaMode_periodic_of_closure hclosure hzero
  have htail := centeredThetaMode_tendsto_atTop_of_centeredXi alpha hcentered
  have hzeroMode := centeredThetaMode_eq_zero_of_periodic_of_tendsto
    alpha physicalHierarchyLogStep physicalHierarchyLogStep_pos
    hperiodic htail
  exact centeredThetaMode_ne_zero alpha hzeroMode

end

end NativeCanonicalEulerFusedHodgeDuhamelMixedTraceFirewall
end AnalyticEEP
end HatHull
end EEPRH
