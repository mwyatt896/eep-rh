import EEPRH.AnalyticEEP.NativeContinuousThetaCAPHilbertCarrier
import Mathlib.MeasureTheory.Group.Prod

/-!
# Native logarithmic translation of the complete theta profile

This file constructs the scale motion before any Mellin readout.  The
operator translates the *entire* continuous theta/CAP coefficient profile on
logarithmic scale,

`(S a f)(t) = f(t - a)`.

It is a fixed linear isometry with inverse `S (-a)`.  In particular, it does
not depend on a spectral parameter, a Xi zero, an admission predicate, or a
critical-line statement.  Those parameters may enter a canonical state or a
later Mellin functional, but not this geometric scale operator.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeThetaProfileLogShift

open MeasureTheory
open NativeContinuousThetaCAPHilbertCarrier

noncomputable section

/-- Translation by `a` in logarithmic scale, written in the pullback
orientation used by the profile operator. -/
def logScaleTranslateMap (a : ℝ) (t : ℝ) : ℝ :=
  t - a

/-- Lebesgue measure is preserved by logarithmic translation. -/
theorem logScaleTranslateMap_measurePreserving (a : ℝ) :
    MeasurePreserving (logScaleTranslateMap a)
      (volume : Measure ℝ) volume := by
  change MeasurePreserving (fun t : ℝ => t + (-a)) volume volume
  exact measurePreserving_add_right (volume : Measure ℝ) (-a)

/-- Fixed logarithmic translation on the full completed coefficient profile.
No finite-dimensional readout is taken. -/
def thetaProfileLogShift (a : ℝ) :
    ContinuousThetaCAPCoefficientHilbert →ₗᵢ[ℂ]
      ContinuousThetaCAPCoefficientHilbert :=
  MeasureTheory.Lp.compMeasurePreservingₗᵢ ℂ
    (logScaleTranslateMap a)
    (logScaleTranslateMap_measurePreserving a)

/-- The profile shift has its intended pointwise action almost everywhere. -/
theorem thetaProfileLogShift_ae
    (a : ℝ) (state : ContinuousThetaCAPCoefficientHilbert) :
    thetaProfileLogShift a state =ᵐ[volume]
      fun t => state (t - a) := by
  simpa [thetaProfileLogShift, logScaleTranslateMap,
    Function.comp_def] using
    (MeasureTheory.Lp.coeFn_compMeasurePreserving state
      (logScaleTranslateMap_measurePreserving a))

/-- Translation preserves the full positive coefficient-profile norm. -/
@[simp]
theorem norm_thetaProfileLogShift
    (a : ℝ) (state : ContinuousThetaCAPCoefficientHilbert) :
    ‖thetaProfileLogShift a state‖ = ‖state‖ :=
  (thetaProfileLogShift a).norm_map state

/-- Zero logarithmic translation is the identity. -/
@[simp]
theorem thetaProfileLogShift_zero
    (state : ContinuousThetaCAPCoefficientHilbert) :
    thetaProfileLogShift 0 state = state := by
  change
    MeasureTheory.Lp.compMeasurePreserving
        (logScaleTranslateMap 0)
        (logScaleTranslateMap_measurePreserving 0) state = state
  have hmap : logScaleTranslateMap 0 = id := by
    funext t
    simp [logScaleTranslateMap]
  simpa only [hmap] using
    (MeasureTheory.Lp.compMeasurePreserving_id_apply state)

/-- Logarithmic translations compose additively. -/
theorem thetaProfileLogShift_add
    (a b : ℝ) (state : ContinuousThetaCAPCoefficientHilbert) :
    thetaProfileLogShift a (thetaProfileLogShift b state) =
      thetaProfileLogShift (a + b) state := by
  change
    MeasureTheory.Lp.compMeasurePreserving
        (logScaleTranslateMap a)
        (logScaleTranslateMap_measurePreserving a)
        (MeasureTheory.Lp.compMeasurePreserving
          (logScaleTranslateMap b)
          (logScaleTranslateMap_measurePreserving b) state) =
      MeasureTheory.Lp.compMeasurePreserving
        (logScaleTranslateMap (a + b))
        (logScaleTranslateMap_measurePreserving (a + b)) state
  rw [← MeasureTheory.Lp.compMeasurePreserving_comp_apply state
    (logScaleTranslateMap_measurePreserving b)
    (logScaleTranslateMap_measurePreserving a)]
  have hmap :
      logScaleTranslateMap b ∘ logScaleTranslateMap a =
        logScaleTranslateMap (a + b) := by
    funext t
    dsimp [logScaleTranslateMap, Function.comp_def]
    ring
  apply Lp.ext (μ := volume)
  filter_upwards [
      MeasureTheory.Lp.coeFn_compMeasurePreserving state
        ((logScaleTranslateMap_measurePreserving b).comp
          (logScaleTranslateMap_measurePreserving a)),
      MeasureTheory.Lp.coeFn_compMeasurePreserving state
        (logScaleTranslateMap_measurePreserving (a + b))] with t hleft hright
  simpa only [hmap, Function.comp_apply] using hleft.trans hright.symm

/-- Translation by the opposite scale is a left inverse. -/
@[simp]
theorem thetaProfileLogShift_neg_left
    (a : ℝ) (state : ContinuousThetaCAPCoefficientHilbert) :
    thetaProfileLogShift (-a) (thetaProfileLogShift a state) = state := by
  rw [thetaProfileLogShift_add]
  simp

/-- Translation by the opposite scale is a right inverse. -/
@[simp]
theorem thetaProfileLogShift_neg_right
    (a : ℝ) (state : ContinuousThetaCAPCoefficientHilbert) :
    thetaProfileLogShift a (thetaProfileLogShift (-a) state) = state := by
  rw [thetaProfileLogShift_add]
  simp

/-- The fixed logarithmic translation as a linear isometric equivalence. -/
def thetaProfileLogShiftEquiv (a : ℝ) :
    ContinuousThetaCAPCoefficientHilbert ≃ₗᵢ[ℂ]
      ContinuousThetaCAPCoefficientHilbert where
  toFun := thetaProfileLogShift a
  invFun := thetaProfileLogShift (-a)
  left_inv := thetaProfileLogShift_neg_left a
  right_inv := thetaProfileLogShift_neg_right a
  map_add' := (thetaProfileLogShift a).map_add
  map_smul' := (thetaProfileLogShift a).map_smul
  norm_map' := (thetaProfileLogShift a).norm_map

end

end NativeThetaProfileLogShift
end AnalyticEEP
end HatHull
end EEPRH
