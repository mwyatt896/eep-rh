import EEPRH.AnalyticEEP.NativeCanonicalEulerQECCPhysicalCorrectedThetaRouter
import EEPRH.AnalyticEEP.NativeCanonicalEulerQECCPhysicalThetaDominanceBoundary

/-!
# The fixed source-aware theta block on the corrected physical carrier

The corrected tile-native Fold current has three inseparable traces on its
first physical hierarchy collar:

* the parent collar value;
* the transported child value; and
* the retained theta-source seam.

This file constructs the parameter-independent incidence row

`child + source - parent`

and proves that the canonical carrier lies in its kernel.  It then performs
the finite Schur/Green acceptance calculation requested by Waves P4--P5.
The outcome is decisive: the positive Gram energy of this conservation row
vanishes on the canonical stationary current, whereas the required boundary
response is the generally nonzero mixed child/source pairing.  Thus the
conservation block is valid and source-aware, but it is not the missing
positive Dirichlet-to-Neumann block.

No Xi zero, admission predicate, critical-line statement, or RH premise is
used in the construction or in this separation theorem.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCanonicalEulerQECCPhysicalThetaSourceAwareBlock

open scoped RealInnerProductSpace
open NativeCanonicalEulerCorrectedBoundaryScaleFlux
open NativeCanonicalEulerQECCPhysicalCorrectedThetaFirewall
open NativeCanonicalEulerQECCPhysicalCorrectedThetaRouter
open NativeCanonicalEulerQECCPhysicalHierarchyGreenStokes
open NativeCanonicalEulerQECCPhysicalThetaDominanceBoundary
open NativeCanonicalEulerQECCPhysicalThetaSourceBalance
open NativeCanonicalEulerSameCurrentFoldGreen
open NativeCanonicalEulerTileCarrier
open NativeCompletedXiEEP
open NativeCriticalStripDependency
open NativeEulerCAPAugmentedSignedGreen
open NativeEulerMellinCrossCarrierFactorization
open NativeRiemannReduction
open NativeSpectralHatCoupling

noncomputable section

/-! ## A fixed three-port incidence row -/

/-- The three roles of the first corrected theta hierarchy cell. -/
inductive ThetaSourceAwarePort
  | parent
  | child
  | source
  deriving DecidableEq

/-- A Hilbert-valued current on the fixed parent/child/source block. -/
abbrev ThetaSourceAwareCurrent (H : Type*) :=
  ThetaSourceAwarePort → H

/-- The fixed incidence row `child + source - parent`.  Its definition has
no spectral parameter and no arithmetic boundary value. -/
def thetaSourceAwareIncidence
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    ThetaSourceAwareCurrent H →ₗ[ℝ] H where
  toFun := fun current =>
    current .child + current .source - current .parent
  map_add' := by
    intro left right
    simp
    abel
  map_smul' := by
    intro scalar current
    simp [smul_sub]

/-- Positive Gram energy of the fixed source-aware incidence row. -/
def thetaSourceAwareGramEnergy
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (current : ThetaSourceAwareCurrent H) : ℝ :=
  ‖thetaSourceAwareIncidence current‖ ^ 2

theorem thetaSourceAwareGramEnergy_nonnegative
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (current : ThetaSourceAwareCurrent H) :
    0 ≤ thetaSourceAwareGramEnergy current := by
  exact sq_nonneg _

/-! ## The canonical current and exact stationarity -/

/-- The three traces extracted from one and the same corrected carrier. -/
def carrierThetaSourceAwareCurrent
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) :
    ThetaSourceAwareCurrent SpectralHatHilbert
  | .parent => carrierCorrectedThetaCollarMode carrier 0
  | .child => carrierCorrectedThetaCollarMode carrier 1
  | .source => carrierCorrectedThetaCollarSeamMode carrier 0

@[simp]
theorem carrierThetaSourceAwareCurrent_parent
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) :
    carrierThetaSourceAwareCurrent carrier .parent =
      carrierCorrectedThetaCollarMode carrier 0 :=
  rfl

@[simp]
theorem carrierThetaSourceAwareCurrent_child
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) :
    carrierThetaSourceAwareCurrent carrier .child =
      carrierCorrectedThetaCollarMode carrier 1 :=
  rfl

@[simp]
theorem carrierThetaSourceAwareCurrent_source
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) :
    carrierThetaSourceAwareCurrent carrier .source =
      carrierCorrectedThetaCollarSeamMode carrier 0 :=
  rfl

/-- The retained source is exactly the parent-to-child inward difference. -/
theorem carrierThetaSourceAwareCurrent_source_eq_parent_sub_child
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) :
    carrierThetaSourceAwareCurrent carrier .source =
      carrierThetaSourceAwareCurrent carrier .parent -
        carrierThetaSourceAwareCurrent carrier .child := by
  rw [carrierThetaSourceAwareCurrent_source,
    carrierCorrectedThetaCollarSeamMode_eq_physicalInwardDifferential,
    carrierThetaSourceAwareCurrent_parent,
    carrierThetaSourceAwareCurrent_child,
    carrierCorrectedThetaCollarMode_eq_physicalHierarchyPotential,
    carrierCorrectedThetaCollarMode_eq_physicalHierarchyPotential]
  rfl

/-- The canonical corrected current satisfies the fixed source-aware
stationarity equation at the finite-cell level. -/
theorem thetaSourceAwareIncidence_carrier_eq_zero
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) :
    thetaSourceAwareIncidence
        (carrierThetaSourceAwareCurrent carrier) = 0 := by
  change
    carrierThetaSourceAwareCurrent carrier .child +
        carrierThetaSourceAwareCurrent carrier .source -
        carrierThetaSourceAwareCurrent carrier .parent = 0
  rw [carrierThetaSourceAwareCurrent_source_eq_parent_sub_child]
  abel

/-- Consequently the positive Gram energy of the conservation residual is
zero on every canonical corrected current. -/
theorem thetaSourceAwareGramEnergy_carrier_eq_zero
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) :
    thetaSourceAwareGramEnergy
        (carrierThetaSourceAwareCurrent carrier) = 0 := by
  rw [thetaSourceAwareGramEnergy,
    thetaSourceAwareIncidence_carrier_eq_zero]
  norm_num

/-! ## The actual Schur/Green boundary response -/

/-- Mixed child/source boundary response of a three-port current. -/
def thetaSourceAwareBoundaryResponse
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (current : ThetaSourceAwareCurrent H) : ℝ :=
  2 * inner ℝ (current .child) (current .source)

/-- On the canonical current the mixed response is exactly the already
constructed Fold scale flux. -/
theorem thetaSourceAwareBoundaryResponse_carrier_eq_scaleFlux
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) :
    thetaSourceAwareBoundaryResponse
        (carrierThetaSourceAwareCurrent carrier) =
      signedGreenFlux (carrierFoldScaleCollarBoundaryPort carrier) := by
  unfold thetaSourceAwareBoundaryResponse
  rw [carrierThetaSourceAwareCurrent_child,
    carrierThetaSourceAwareCurrent_source,
    carrierCorrectedThetaCollarMode_eq_physicalHierarchyPotential,
    carrierCorrectedThetaCollarSeamMode_eq_physicalInwardDifferential]
  have hterminal :=
    carrierPhysicalHierarchy_terminalGreen_eq_scaleFlux_half carrier
  linarith

/-- The canonical source-aware stationarity row has zero Gram response.
Therefore identifying its Gram energy with the desired boundary response is
equivalent to forcing the Fold scale flux itself to vanish. -/
theorem sourceAwareGram_eq_boundaryResponse_iff_scaleFlux_eq_zero
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) :
    thetaSourceAwareGramEnergy
        (carrierThetaSourceAwareCurrent carrier) =
          thetaSourceAwareBoundaryResponse
            (carrierThetaSourceAwareCurrent carrier) ↔
      signedGreenFlux (carrierFoldScaleCollarBoundaryPort carrier) = 0 := by
  rw [thetaSourceAwareGramEnergy_carrier_eq_zero,
    thetaSourceAwareBoundaryResponse_carrier_eq_scaleFlux]
  constructor <;> intro h
  · exact h.symm
  · exact h.symm

/-- At a native-Xi zero, the source-aware mixed response is exactly the full
corrected same-current mismatch, because the return port closes. -/
theorem thetaSourceAwareBoundaryResponse_carrier_eq_correctedMismatch_of_zero
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau)
    (hzero : nativeXiEEP sigma tau = 0) :
    thetaSourceAwareBoundaryResponse
        (carrierThetaSourceAwareCurrent carrier) =
      correctedBoundaryScaleFluxMismatch carrier := by
  rw [thetaSourceAwareBoundaryResponse_carrier_eq_scaleFlux]
  unfold correctedBoundaryScaleFluxMismatch
  rw [signedGreenFlux_carrierBoundaryReturnPort_eq_zero_of_nativeXiEEP_eq_zero
    carrier hzero]
  ring

/-- The source-aware conservation row is thus too rigid to be the desired
positive response: at a zero, equating its Gram energy with the corrected
boundary would force the corrected mismatch to vanish, not merely to be
nonnegative. -/
theorem sourceAwareGram_eq_correctedMismatch_iff_mismatch_eq_zero
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) :
    thetaSourceAwareGramEnergy
        (carrierThetaSourceAwareCurrent carrier) =
          correctedBoundaryScaleFluxMismatch carrier ↔
      correctedBoundaryScaleFluxMismatch carrier = 0 := by
  rw [thetaSourceAwareGramEnergy_carrier_eq_zero]
  constructor <;> intro h
  · exact h.symm
  · exact h.symm

/-! ## The exact non-circular DtN interface left by the calculation -/

/-- Positivity of a linear boundary response on the physical Hilbert
carrier.  This is a property of the operator itself, not of a selected
spectral parameter. -/
def IsPositiveThetaBoundaryResponse
    (response : SpectralHatHilbert →ₗ[ℝ] SpectralHatHilbert) : Prop :=
  ∀ value : SpectralHatHilbert,
    0 ≤ inner ℝ value (response value)

/-- The fixed response realizes the Fold-derived source normal on one
canonical carrier. -/
def RealizesCarrierThetaNormal
    (response : SpectralHatHilbert →ₗ[ℝ] SpectralHatHilbert)
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) : Prop :=
  response (carrierThetaSourceAwareCurrent carrier .child) =
    carrierThetaSourceAwareCurrent carrier .source

/-- A positive response realizing the canonical normal makes the mixed
boundary response nonnegative. -/
theorem thetaSourceAwareBoundaryResponse_nonnegative_of_positive_realization
    (response : SpectralHatHilbert →ₗ[ℝ] SpectralHatHilbert)
    (hpositive : IsPositiveThetaBoundaryResponse response)
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau)
    (hrealizes : RealizesCarrierThetaNormal response carrier) :
    0 ≤ thetaSourceAwareBoundaryResponse
      (carrierThetaSourceAwareCurrent carrier) := by
  unfold thetaSourceAwareBoundaryResponse RealizesCarrierThetaNormal at *
  rw [← hrealizes]
  exact mul_nonneg (by norm_num) (hpositive _)

/-- At a native-Xi zero, the same operator theorem discharges the exact
physical theta-source dominance gate. -/
theorem hasPhysicalThetaSourceDominance_of_positive_realization
    (response : SpectralHatHilbert →ₗ[ℝ] SpectralHatHilbert)
    (hpositive : IsPositiveThetaBoundaryResponse response)
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau)
    (hzero : nativeXiEEP sigma tau = 0)
    (hrealizes : RealizesCarrierThetaNormal response carrier) :
    HasPhysicalThetaSourceDominance carrier := by
  apply
    (hasPhysicalThetaSourceDominance_iff_correctedMismatch_nonnegative
      carrier).mpr
  rw [← thetaSourceAwareBoundaryResponse_carrier_eq_correctedMismatch_of_zero
    carrier hzero]
  exact thetaSourceAwareBoundaryResponse_nonnegative_of_positive_realization
    response hpositive carrier hrealizes

/-- Correct quantifier order for the still-missing global construction: one
fixed positive response must realize every canonical Xi-zero normal. -/
def HasFixedPositiveThetaDtNRealization : Prop :=
  ∃ response : SpectralHatHilbert →ₗ[ℝ] SpectralHatHilbert,
    IsPositiveThetaBoundaryResponse response ∧
      ∀ sigma tau : ℝ,
        nativeXiEEP sigma tau = 0 →
          RealizesCarrierThetaNormal response
            (canonicalCarrier sigma tau)

/-- On the center line the Fold-derived source normal vanishes.  This is a
useful converse audit: it shows that the zero response realizes the
canonical normal once critical-line centering has already been proved. -/
theorem carrierThetaSourceAwareCurrent_source_eq_zero_of_multiplier_eq_one
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau)
    (hmultiplier : hierarchyMultiplier (sigma, tau) = 1) :
    carrierThetaSourceAwareCurrent carrier .source = 0 := by
  rw [carrierThetaSourceAwareCurrent_source_eq_parent_sub_child,
    carrierThetaSourceAwareCurrent_parent,
    carrierThetaSourceAwareCurrent_child,
    carrierCorrectedThetaCollarMode_eq_physicalHierarchyPotential,
    carrierCorrectedThetaCollarMode_eq_physicalHierarchyPotential]
  simp [carrierPhysicalHierarchyPotential, carrierHierarchyMultiplier_eq,
    hmultiplier]

/-- The native critical-line law supplies a fixed positive realization: the
zero response.  This direction is not a proof of the critical line; it is the
reverse implication needed to classify the exact strength of the proposed
Dirichlet-to-Neumann interface. -/
theorem fixedPositiveThetaDtNRealization_of_nativeXiCriticalLineLaw
    (hcritical : NativeXiCriticalLineLaw) :
    HasFixedPositiveThetaDtNRealization := by
  refine ⟨0, ?_, ?_⟩
  · intro value
    simp [IsPositiveThetaBoundaryResponse]
  · intro sigma tau hzero
    unfold RealizesCarrierThetaNormal
    rw [LinearMap.zero_apply]
    symm
    apply carrierThetaSourceAwareCurrent_source_eq_zero_of_multiplier_eq_one
    exact (hierarchyMultiplier_eq_one_iff_centered (sigma, tau)).2
      (hcritical sigma tau hzero)

/-- Conversely, a fixed positive response realizing every canonical Xi-zero
normal supplies the already isolated physical theta-source dominance and
therefore the native critical-line law. -/
theorem nativeXiCriticalLineLaw_of_fixedPositiveThetaDtNRealization
    (hrealization : HasFixedPositiveThetaDtNRealization) :
    NativeXiCriticalLineLaw := by
  apply
    (everyPhysicalThetaSourceDominance_iff_nativeXiCriticalLineLaw).mp
  rcases hrealization with ⟨response, hpositive, hrealizes⟩
  intro sigma tau hzero
  exact hasPhysicalThetaSourceDominance_of_positive_realization
    response hpositive (canonicalCarrier sigma tau) hzero
      (hrealizes sigma tau hzero)

/-- Exact firewall for the proposed fixed positive normal-trace
realization.  Constructing it from weaker primitive data would prove the
native critical-line law; merely packaging it as operator data does not
remove that obligation. -/
theorem fixedPositiveThetaDtNRealization_iff_nativeXiCriticalLineLaw :
    HasFixedPositiveThetaDtNRealization ↔ NativeXiCriticalLineLaw := by
  exact ⟨nativeXiCriticalLineLaw_of_fixedPositiveThetaDtNRealization,
    fixedPositiveThetaDtNRealization_of_nativeXiCriticalLineLaw⟩

/-- The fixed positive DtN realization is sufficient for the already
compiled unconditional-RH suffix.  This theorem does not construct that
realization. -/
theorem riemannHypothesis_of_fixedPositiveThetaDtNRealization
    (hrealization : HasFixedPositiveThetaDtNRealization) :
    RiemannHypothesis := by
  rcases hrealization with ⟨response, hpositive, hrealizes⟩
  apply riemannHypothesis_of_everyPhysicalThetaSourceDominance
  intro sigma tau hzero
  exact hasPhysicalThetaSourceDominance_of_positive_realization
    response hpositive (canonicalCarrier sigma tau) hzero
      (hrealizes sigma tau hzero)

end

end NativeCanonicalEulerQECCPhysicalThetaSourceAwareBlock
end AnalyticEEP
end HatHull
end EEPRH
