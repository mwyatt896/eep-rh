import EEPRH.HatHull.CAPWindowFiniteCoding
import EEPRH.HatHull.CAPWindowVolumeEquations

/-!
# Exact volume of finite CAP window cylinders

Every edge-affine map contracts planar Lebesgue measure by the same factor
`‖η₋‖₊²`.  This module lifts that one-edge theorem through an arbitrary typed
finite CAP word.
-/

namespace EEPRH
namespace HatHull
namespace CAPWindowFiniteWordVolume

open Set
open MeasureTheory
open CAPCutAndProjectDensity
open CAPInternalWindowIFS
open CAPWindowFiniteCoding
open CAPWindowVolumeEquations

noncomputable section

/-- A successor word cylinder is the head-edge image of its tail cylinder. -/
theorem windowWordCylinder_cons
    {depth : ℕ}
    {initial next terminal : CAPWindowClass}
    (edge : CAPWindowEdge)
    (target_eq : edgeTarget edge = initial)
    (source_eq : edgeSource edge = next)
    (tail : CAPWindowFiniteWord depth next terminal) :
    windowWordCylinder
        (.cons edge target_eq source_eq tail) =
      edgeAffine edge '' windowWordCylinder tail := by
  ext point
  constructor
  · rintro ⟨sourcePoint, sourceMembership, rfl⟩
    exact
      ⟨windowWordAffine tail sourcePoint,
        ⟨sourcePoint, sourceMembership, rfl⟩, rfl⟩
  · rintro
      ⟨middlePoint,
        ⟨sourcePoint, sourceMembership, rfl⟩,
        rfl⟩
    exact ⟨sourcePoint, sourceMembership, rfl⟩

/--
Exact planar volume of a typed finite cylinder.

The formula remains valid if the terminal component has zero measure.
-/
theorem volume_windowWordCylinder
    {depth : ℕ}
    {initial terminal : CAPWindowClass}
    (word : CAPWindowFiniteWord depth initial terminal) :
    volume (windowWordCylinder word) =
      (‖AnalyticEEP.NativeHatFrequencyModule.etaConjReal‖₊ ^
          (2 : ℕ)) ^ depth *
        volume
          (capInternalWindows terminal :
            Set CAPProjectionPlane) := by
  induction word with
  | nil component =>
      simp [windowWordCylinder, windowWordAffine]
  | @cons depth initial next terminal edge
      target_eq source_eq tail inductionHypothesis =>
      rw [windowWordCylinder_cons,
        volume_edgeAffine_image,
        inductionHypothesis, pow_succ']
      ring

end

end CAPWindowFiniteWordVolume
end HatHull
end EEPRH
