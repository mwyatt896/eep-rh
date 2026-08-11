import EEPRH.AnalyticEEP.NativeCanonicalEulerThetaDuhamelScaleMemory
import EEPRH.AnalyticEEP.NativeCanonicalEulerFusedHodgePositiveProfileGreenIdentification
import EEPRH.AnalyticEEP.NativeCanonicalEulerFusedHodgePhysicalRoleScaleMellinConnection

/-!
# The finite theta scale defect is interior memory plus two endpoint collars

The uncut bilateral theta current satisfies an exact affine Duhamel law.
This file intersects that law with one symmetric logarithmic cutoff.  The
result is an unconditional, full-fibre partition of the finite scale defect:

* where both endpoints are inside the cutoff, the defect is exactly the
  accumulated Duhamel source memory;
* where only the translated endpoint is inside, one upper endpoint collar is
  exposed;
* where only the root endpoint is inside, one lower endpoint collar is
  exposed.

Both chiral channels and all continuous CAP energy roles remain present.  No
Xi zero, admission, passivity, critical-line statement, or RH premise is
used.  The theorem is the finite analytic input required before the collars
are lifted through the role-coloured Hat occurrence Stokes census.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCanonicalEulerThetaDuhamelEndpointCollars

open Set
open NativeCanonicalEulerFullHodgeThetaProfileBridge
open NativeCanonicalEulerFusedHodgePositiveProfileGreenIdentification
open NativeCanonicalEulerThetaDuhamelScaleMemory
open NativeCanonicalEulerFusedHodgePhysicalRoleScaleMellinConnection
open NativeContinuousThetaXiZeroCanonicalCarrier
open NativeFiniteThetaMellinTranslationCovariance
open NativeProfileFaithfulHatThetaFiniteIntertwining

noncomputable section

/-! ## The three regions of a translated cutoff -/

/-- Points for which both the root and translated endpoints lie in the same
symmetric cutoff. -/
def thetaDuhamelInteriorSet (radius a : ℝ) : Set ℝ :=
  {x | x ∈ Icc (-radius) radius ∧ x - a ∈ Icc (-radius) radius}

/-- Points for which the translated endpoint is inside but the root endpoint
is outside.  For a positive scale step this is the upper exposed collar. -/
def thetaDuhamelShiftedEndpointSet (radius a : ℝ) : Set ℝ :=
  {x | x - a ∈ Icc (-radius) radius ∧ x ∉ Icc (-radius) radius}

/-- Points for which the root endpoint is inside but the translated endpoint
is outside.  For a positive scale step this is the lower exposed collar. -/
def thetaDuhamelRootEndpointSet (radius a : ℝ) : Set ℝ :=
  {x | x ∈ Icc (-radius) radius ∧ x - a ∉ Icc (-radius) radius}

theorem measurableSet_thetaDuhamelInteriorSet (radius a : ℝ) :
    MeasurableSet (thetaDuhamelInteriorSet radius a) := by
  exact measurableSet_Icc.inter
    (measurableSet_Icc.preimage (measurable_id.sub measurable_const))

theorem measurableSet_thetaDuhamelShiftedEndpointSet (radius a : ℝ) :
    MeasurableSet (thetaDuhamelShiftedEndpointSet radius a) := by
  exact
    (measurableSet_Icc.preimage (measurable_id.sub measurable_const)).inter
      measurableSet_Icc.compl

theorem measurableSet_thetaDuhamelRootEndpointSet (radius a : ℝ) :
    MeasurableSet (thetaDuhamelRootEndpointSet radius a) := by
  exact measurableSet_Icc.inter
    (measurableSet_Icc.preimage (measurable_id.sub measurable_const)).compl

/-! ## Full coefficient-fibre memory and collars -/

/-- The closed two-channel CAP energy fibre carrying the accumulated source
memory across one scale interval. -/
def thetaDuhamelEnergyFiber
    (alpha : ℂ) (a x : ℝ) :
    NativeContinuousThetaCAPHilbertCarrier.ContinuousThetaCAPCoefficientFiber :=
  closedThetaEnergyCoefficientFiber
    (centeredThetaDuhamelScaleMemory alpha a x)

/-- Interior Duhamel memory, restricted to points for which both scale
endpoints remain inside the finite cutoff. -/
def finiteThetaDuhamelInteriorFunction
    (radius : ℝ) (alpha : ℂ) (a : ℝ) :
    ℝ → NativeContinuousThetaCAPHilbertCarrier.ContinuousThetaCAPCoefficientFiber :=
  (thetaDuhamelInteriorSet radius a).indicator
    (thetaDuhamelEnergyFiber alpha a)

/-- The two exposed cutoff collars.  The first summand is the translated-only
upper collar; the second, with the physical Mellin orientation, is the
root-only lower collar. -/
def finiteThetaDuhamelEndpointCollarFunction
    (radius : ℝ) (alpha : ℂ) (a : ℝ) :
    ℝ → NativeContinuousThetaCAPHilbertCarrier.ContinuousThetaCAPCoefficientFiber :=
  (thetaDuhamelShiftedEndpointSet radius a).indicator
      (fun x => bilateralThetaEnergyFunction alpha (x - a)) -
    (thetaDuhamelRootEndpointSet radius a).indicator
      (fun x => centeredThetaLogMellinMultiplier alpha a •
        bilateralThetaEnergyFunction alpha x)

/-! ## Exact finite partition -/

/-- The finite cutoff scale defect is exactly the interior accumulated
source memory plus the two exposed endpoint collars. -/
theorem finiteThetaScaleDefect_eq_duhamelInterior_add_endpointCollars
    (radius : ℝ) (alpha : ℂ) (a x : ℝ) :
    finiteThetaEnergyFunction radius alpha (x - a) -
        centeredThetaLogMellinMultiplier alpha a •
          finiteThetaEnergyFunction radius alpha x =
      finiteThetaDuhamelInteriorFunction radius alpha a x +
        finiteThetaDuhamelEndpointCollarFunction radius alpha a x := by
  by_cases hx : x ∈ Icc (-radius) radius <;>
    by_cases hxa : x - a ∈ Icc (-radius) radius
  · have hinterior : x ∈ thetaDuhamelInteriorSet radius a := ⟨hx, hxa⟩
    have hshift : x ∉ thetaDuhamelShiftedEndpointSet radius a :=
      fun h => h.2 hx
    have hroot : x ∉ thetaDuhamelRootEndpointSet radius a :=
      fun h => h.2 hxa
    simp only [finiteThetaEnergyFunction, indicator_of_mem hx,
      indicator_of_mem hxa, finiteThetaDuhamelInteriorFunction,
      indicator_of_mem hinterior, finiteThetaDuhamelEndpointCollarFunction,
      indicator_of_notMem hshift, indicator_of_notMem hroot,
      Pi.sub_apply, zero_sub, sub_zero, add_zero]
    simpa [thetaDuhamelEnergyFiber, bilateralThetaEnergyFunction] using
      (bilateralThetaEnergy_shift_sub_multiplier_eq_duhamel alpha a x)
  · have hinterior : x ∉ thetaDuhamelInteriorSet radius a :=
      fun h => hxa h.2
    have hshift : x ∉ thetaDuhamelShiftedEndpointSet radius a :=
      fun h => hxa h.1
    have hroot : x ∈ thetaDuhamelRootEndpointSet radius a := ⟨hx, hxa⟩
    simp [finiteThetaEnergyFunction, finiteThetaDuhamelInteriorFunction,
      finiteThetaDuhamelEndpointCollarFunction, hx, hxa, hinterior,
      hshift, hroot, bilateralThetaEnergyFunction]
  · have hinterior : x ∉ thetaDuhamelInteriorSet radius a :=
      fun h => hx h.1
    have hshift : x ∈ thetaDuhamelShiftedEndpointSet radius a := ⟨hxa, hx⟩
    have hroot : x ∉ thetaDuhamelRootEndpointSet radius a :=
      fun h => hx h.1
    simp [finiteThetaEnergyFunction, finiteThetaDuhamelInteriorFunction,
      finiteThetaDuhamelEndpointCollarFunction, hx, hxa, hinterior,
      hshift, hroot, bilateralThetaEnergyFunction]
  · have hinterior : x ∉ thetaDuhamelInteriorSet radius a :=
      fun h => hx h.1
    have hshift : x ∉ thetaDuhamelShiftedEndpointSet radius a :=
      fun h => hxa h.1
    have hroot : x ∉ thetaDuhamelRootEndpointSet radius a :=
      fun h => hx h.1
    simp [finiteThetaEnergyFunction, finiteThetaDuhamelInteriorFunction,
      finiteThetaDuhamelEndpointCollarFunction, hx, hxa, hinterior,
      hshift, hroot]

/-- Same theorem on the corrected fused cutoff and its canonical centered
spectral parameter. -/
theorem fusedThetaScaleDefectFunction_eq_duhamelInterior_add_endpointCollars
    {sigma tau : ℝ}
    (cutoff : NativeCanonicalEulerFusedHodgeCarrier.FusedHodgeThetaCutoff
      sigma tau)
    (a x : ℝ) :
    fusedThetaScaleDefectFunction cutoff a
        (centeredThetaLogMellinMultiplier
          (cutoffCenteredParameter cutoff.toThetaCutoff) a) x =
      finiteThetaDuhamelInteriorFunction cutoff.radius
          (cutoffCenteredParameter cutoff.toThetaCutoff) a x +
        finiteThetaDuhamelEndpointCollarFunction cutoff.radius
          (cutoffCenteredParameter cutoff.toThetaCutoff) a x := by
  exact finiteThetaScaleDefect_eq_duhamelInterior_add_endpointCollars
    cutoff.radius (cutoffCenteredParameter cutoff.toThetaCutoff) a x

/-- No endpoint collar remains at a point where both endpoints lie inside. -/
theorem finiteThetaDuhamelEndpointCollarFunction_eq_zero_of_interior
    {radius a x : ℝ} {alpha : ℂ}
    (hx : x ∈ thetaDuhamelInteriorSet radius a) :
    finiteThetaDuhamelEndpointCollarFunction radius alpha a x = 0 := by
  rcases hx with ⟨hx, hxa⟩
  have hshift : x ∉ thetaDuhamelShiftedEndpointSet radius a :=
    fun h => h.2 hx
  have hroot : x ∉ thetaDuhamelRootEndpointSet radius a :=
    fun h => h.2 hxa
  simp [finiteThetaDuhamelEndpointCollarFunction, hshift, hroot]

/-- Away from the two exposed endpoint sets the endpoint term is zero. -/
theorem finiteThetaDuhamelEndpointCollarFunction_eq_zero_of_not_endpoint
    {radius a x : ℝ} {alpha : ℂ}
    (hshift : x ∉ thetaDuhamelShiftedEndpointSet radius a)
    (hroot : x ∉ thetaDuhamelRootEndpointSet radius a) :
    finiteThetaDuhamelEndpointCollarFunction radius alpha a x = 0 := by
  simp [finiteThetaDuhamelEndpointCollarFunction, hshift, hroot]

/-! ## Identification with the two physical collars for a positive step -/

theorem thetaDuhamelShiftedEndpointSet_eq_upperCollar
    {radius a : ℝ} (ha : 0 ≤ a) (haRadius : a ≤ 2 * radius) :
    thetaDuhamelShiftedEndpointSet radius a = Ioc radius (radius + a) := by
  ext x
  constructor
  · rintro ⟨hxa, hx⟩
    change -radius ≤ x - a ∧ x - a ≤ radius at hxa
    have hxLower : -radius ≤ x := by linarith
    have hxUpper : ¬x ≤ radius := by
      intro hle
      exact hx ⟨hxLower, hle⟩
    change radius < x ∧ x ≤ radius + a
    exact ⟨lt_of_not_ge hxUpper, by linarith⟩
  · rintro ⟨hxLower, hxUpper⟩
    constructor
    · change -radius ≤ x - a ∧ x - a ≤ radius
      constructor <;> linarith
    · intro hx
      exact (not_lt_of_ge hx.2) hxLower

theorem thetaDuhamelRootEndpointSet_eq_lowerCollar
    {radius a : ℝ} (ha : 0 ≤ a) (haRadius : a ≤ 2 * radius) :
    thetaDuhamelRootEndpointSet radius a = Ico (-radius) (-radius + a) := by
  ext x
  constructor
  · rintro ⟨hx, hxa⟩
    change -radius ≤ x ∧ x ≤ radius at hx
    have hshiftUpper : x - a ≤ radius := by linarith
    have hshiftLower : ¬-radius ≤ x - a := by
      intro hle
      exact hxa ⟨hle, hshiftUpper⟩
    change -radius ≤ x ∧ x < -radius + a
    exact ⟨hx.1, by linarith⟩
  · rintro ⟨hxLower, hxUpper⟩
    constructor
    · change -radius ≤ x ∧ x ≤ radius
      constructor <;> linarith
    · intro hxa
      exact (not_lt_of_ge hxa.1) (by linarith)

/-- For a positive step short enough to overlap the cutoff, the abstract
endpoint partition is literally the lower and upper geometric collar pair. -/
theorem finiteThetaDuhamelEndpointCollarFunction_eq_physicalCollars
    {radius a : ℝ} (alpha : ℂ)
    (ha : 0 ≤ a) (haRadius : a ≤ 2 * radius) :
    finiteThetaDuhamelEndpointCollarFunction radius alpha a =
      (Ioc radius (radius + a)).indicator
          (fun x => bilateralThetaEnergyFunction alpha (x - a)) -
        (Ico (-radius) (-radius + a)).indicator
          (fun x => centeredThetaLogMellinMultiplier alpha a •
            bilateralThetaEnergyFunction alpha x) := by
  rw [← thetaDuhamelShiftedEndpointSet_eq_upperCollar ha haRadius,
    ← thetaDuhamelRootEndpointSet_eq_lowerCollar ha haRadius]
  rfl

/-- The native Hat logarithmic scale step has the required positive
orientation. -/
theorem physicalHierarchyLogStep_nonnegative :
    0 ≤ physicalHierarchyLogStep :=
  le_of_lt physicalHierarchyLogStep_pos

end

end NativeCanonicalEulerThetaDuhamelEndpointCollars
end AnalyticEEP
end HatHull
end EEPRH
