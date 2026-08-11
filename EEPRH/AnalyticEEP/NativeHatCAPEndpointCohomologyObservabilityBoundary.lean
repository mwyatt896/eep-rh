import EEPRH.AnalyticEEP.NativeHatCAPFullVectorDefectDecayBoundary
import EEPRH.AnalyticEEP.NativeHatFrequencyCohomologyBridge
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Endpoint cohomology observability: the finite dimension boundary

The proposed endpoint-observability route asks the published rank-four Hat
`H¹` carrier, together with the scalar exterior Xi seam, to control the full
six-port Hat/CAP compatibility defect.  This file performs that finite audit
without a Xi zero, endpoint-admission, centeredness, or RH premise.

There are six independent complex endpoint ports (`parent`, `gamma`,
`coarse`, `detail`, `ordering`, and `boundary`) but only five complex
cohomological observations (four `H¹` coordinates and one scalar seam).
Consequently every complex-linear readout into exactly those observations has
a nontrivial kernel.  In particular it cannot obey a positive lower frame
bound on the whole six-port carrier.

The file also audits the *currently constructed* cohomology observation.  Its
rank-four component depends on the native Hat frequency while its scalar
component reads only the exterior boundary port.  The already-constructed
unit detail eddy is invisible to this combined observation.

This does not rule out observability on a smaller, independently proved
canonical Euler residual subspace.  It proves that such a restriction is
load-bearing: it cannot be omitted or replaced by a whole-carrier frame
claim.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeHatCAPEndpointCohomologyObservabilityBoundary

open NativeHatCAPFullVectorDefectDecayBoundary
open NativeHatFrequencyCohomologyBridge
open NativeHatFrequencyModule

noncomputable section

/-! ## Dimension audit -/

/-- Four complex Hat-cohomology coordinates together with the scalar exterior
seam. -/
abbrev HatCAPEndpointCohomologyObservation :=
  Hat.H1 ℂ × ℂ

@[simp]
theorem card_hatCAPDefectPort :
    Fintype.card HatCAPDefectPort = 6 := by
  decide

/-- The complete endpoint defect has six independent complex coordinates. -/
theorem finrank_hatCAPFullVectorDefect :
    Module.finrank ℂ HatCAPFullVectorDefect = 6 := by
  simp [HatCAPFullVectorDefect, card_hatCAPDefectPort]

/-- Rank-four Hat cohomology plus one scalar seam has five complex
coordinates. -/
theorem finrank_hatCAPEndpointCohomologyObservation :
    Module.finrank ℂ HatCAPEndpointCohomologyObservation = 5 := by
  simp [HatCAPEndpointCohomologyObservation, Hat.H1]

/-- Every complex-linear map from the complete six-port defect into the
rank-four cohomology plus scalar seam has a nontrivial kernel. -/
theorem endpointCohomologyObservation_ker_ne_bot
    (observation :
      HatCAPFullVectorDefect →ₗ[ℂ]
        HatCAPEndpointCohomologyObservation) :
    LinearMap.ker observation ≠ ⊥ := by
  apply LinearMap.ker_ne_bot_of_finrank_lt
  rw [finrank_hatCAPEndpointCohomologyObservation,
    finrank_hatCAPFullVectorDefect]
  norm_num

/-- Hence no such five-coordinate linear observation separates the entire
six-port carrier. -/
theorem endpointCohomologyObservation_not_injective
    (observation :
      HatCAPFullVectorDefect →ₗ[ℂ]
        HatCAPEndpointCohomologyObservation) :
    ¬ Function.Injective observation := by
  intro hinjective
  exact endpointCohomologyObservation_ker_ne_bot observation
    (LinearMap.ker_eq_bot.mpr hinjective)

/-- A positive whole-carrier lower frame bound for one proposed observation. -/
def HasPositiveWholeCarrierFrameBound
    (observation :
      HatCAPFullVectorDefect →ₗ[ℂ]
        HatCAPEndpointCohomologyObservation) : Prop :=
  ∃ lower : ℝ,
    0 < lower ∧
      ∀ defect : HatCAPFullVectorDefect,
        lower * ‖defect‖ ^ 2 ≤ ‖observation defect‖ ^ 2

/-- The dimension obstruction forbids a positive frame bound on the complete
six-port carrier. -/
theorem no_positiveWholeCarrierFrameBound
    (observation :
      HatCAPFullVectorDefect →ₗ[ℂ]
        HatCAPEndpointCohomologyObservation) :
    ¬ HasPositiveWholeCarrierFrameBound observation := by
  rintro ⟨lower, hlower, hbound⟩
  have hker := endpointCohomologyObservation_ker_ne_bot observation
  obtain ⟨defect, hdefectMem, hdefect⟩ :=
    (Submodule.ne_bot_iff (LinearMap.ker observation)).mp hker
  have hobservation : observation defect = 0 := hdefectMem
  have hnorm : 0 < ‖defect‖ := norm_pos_iff.mpr hdefect
  have hpositive : 0 < lower * ‖defect‖ ^ 2 :=
    mul_pos hlower (sq_pos_of_pos hnorm)
  have hle := hbound defect
  rw [hobservation, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] at hle
  exact (not_le_of_gt hpositive) hle

/-! ## The only surviving finite-dimensional restriction -/

/-- An observation separates one proposed canonical residual sector when its
restriction to that sector is injective. -/
def SeparatesEndpointSector
    (observation :
      HatCAPFullVectorDefect →ₗ[ℂ]
        HatCAPEndpointCohomologyObservation)
    (sector : Submodule ℂ HatCAPFullVectorDefect) : Prop :=
  Function.Injective (observation.domRestrict sector)

/-- Any sector separated by four Hat-cohomology coordinates plus the scalar
seam must have complex dimension at most five.  Thus a surviving endpoint
argument must first prove that the canonical Euler residuals lie in a proper
sector of the six-port carrier. -/
theorem finrank_endpointSector_le_five_of_separated
    (observation :
      HatCAPFullVectorDefect →ₗ[ℂ]
        HatCAPEndpointCohomologyObservation)
    (sector : Submodule ℂ HatCAPFullVectorDefect)
    (hseparates : SeparatesEndpointSector observation sector) :
    Module.finrank ℂ sector ≤ 5 := by
  have hle :=
    (observation.domRestrict sector).finrank_le_finrank_of_injective
      hseparates
  simpa [finrank_hatCAPEndpointCohomologyObservation] using hle

/-- The full six-port sector fails that necessary dimensional test. -/
theorem top_endpointSector_not_separated
    (observation :
      HatCAPFullVectorDefect →ₗ[ℂ]
        HatCAPEndpointCohomologyObservation) :
    ¬ SeparatesEndpointSector observation ⊤ := by
  intro hseparates
  have hle := finrank_endpointSector_le_five_of_separated
    observation ⊤ hseparates
  have htop :
      Module.finrank ℂ (⊤ : Submodule ℂ HatCAPFullVectorDefect) = 6 := by
    rw [finrank_top, finrank_hatCAPFullVectorDefect]
  rw [htop] at hle
  omega

/-! ## Audit of the presently constructed observation -/

/-- Cast the integral native Hat frequency class into complex cohomology. -/
def complexCohomologyFrequency
    (frequency : HatFrequency) : Hat.H1 ℂ :=
  fun index => (cohomologyFrequency frequency index : ℂ)

/-- The cohomology-plus-boundary observation currently supplied by the
formal project.  Cohomology records the native Hat frequency; the scalar
coordinate records the exterior defect port. -/
def currentEndpointCohomologyObservation
    (frequency : HatFrequency)
    (defect : HatCAPFullVectorDefect) :
    HatCAPEndpointCohomologyObservation :=
  (complexCohomologyFrequency frequency,
    scalarBoundaryReadout defect)

/-- The hidden detail eddy and the zero defect have exactly the same current
cohomology-plus-boundary observation. -/
theorem currentEndpointCohomologyObservation_hiddenDetail_eq_zero
    (frequency : HatFrequency) :
    currentEndpointCohomologyObservation frequency hiddenDetailDefect =
      currentEndpointCohomologyObservation frequency 0 := by
  apply Prod.ext
  · rfl
  · rfl

/-- Thus the currently constructed observation is not injective even after
retaining all four Hat cohomology coordinates. -/
theorem currentEndpointCohomologyObservation_not_injective
    (frequency : HatFrequency) :
    ¬ Function.Injective
      (currentEndpointCohomologyObservation frequency) := by
  intro hinjective
  have hzero : hiddenDetailDefect = 0 :=
    hinjective
      (currentEndpointCohomologyObservation_hiddenDetail_eq_zero frequency)
  exact hiddenDetailDefect_ne_zero hzero

/-- Exact outcome of the approved endpoint-cohomology audit.  Whole-carrier
observability is impossible with only rank-four cohomology and one scalar
seam, and the presently constructed observation has the explicit detail
eddy in its kernel. -/
theorem endpointCohomologyObservability_boundary
    (observation :
      HatCAPFullVectorDefect →ₗ[ℂ]
        HatCAPEndpointCohomologyObservation)
    (frequency : HatFrequency) :
    LinearMap.ker observation ≠ ⊥ ∧
      ¬ HasPositiveWholeCarrierFrameBound observation ∧
      ¬ Function.Injective
        (currentEndpointCohomologyObservation frequency) :=
  ⟨endpointCohomologyObservation_ker_ne_bot observation,
    no_positiveWholeCarrierFrameBound observation,
    currentEndpointCohomologyObservation_not_injective frequency⟩

end

end NativeHatCAPEndpointCohomologyObservabilityBoundary
end AnalyticEEP
end HatHull
end EEPRH
