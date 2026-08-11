import EEPRH.AnalyticEEP.StationaryMeasure
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Two-sided Hat hierarchy scale flow

A one-sided hierarchy address remembers only successive deflations.  The
natural extension keeps a legal typed Hat descent step at every integer scale.
Its scale translation is invertible by construction.

This module forms the Hilbert sum of one native real Hat-energy sector over
all legal two-sided hierarchy states.  Reindexing by the scale translation is
then an exact real-linear isometric equivalence: a genuine unitary scale shift
without introducing a complex coordinate chart or an external spectrum.

The counting Hilbert sum used here is distinct from the stationary
Perron--Frobenius probability realization.  The preceding module proves the
finite-cylinder stationary data needed to relate those two presentations.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP

open scoped lp

noncomputable section

/-- A legal Hat hierarchy path extending in both scale directions. -/
structure TwoSidedHierarchy where
  step : ℤ → HierarchyStep
  compatible :
    ∀ scale : ℤ,
      (step scale).child =
        (step (scale + 1)).parent

namespace TwoSidedHierarchy

@[ext]
theorem ext
    {left right : TwoSidedHierarchy}
    (hstep : left.step = right.step) :
    left = right := by
  cases left
  cases right
  cases hstep
  rfl

/-- The constant legal `H` path proves the natural extension is nonempty. -/
def stationaryH : TwoSidedHierarchy where
  step _ := stationaryHStep
  compatible _ := rfl

instance : Nonempty TwoSidedHierarchy :=
  ⟨stationaryH⟩

/-- Translate the hierarchy observation forward by one inflation scale. -/
def shift (state : TwoSidedHierarchy) :
    TwoSidedHierarchy where
  step scale := state.step (scale + 1)
  compatible scale := by
    exact state.compatible (scale + 1)

/-- Translate the hierarchy observation backward by one inflation scale. -/
def unshift (state : TwoSidedHierarchy) :
    TwoSidedHierarchy where
  step scale := state.step (scale - 1)
  compatible scale := by
    have hleft : scale - 1 + 1 = scale := by omega
    have hright : scale + 1 - 1 = scale := by omega
    simpa only [hleft, hright] using
      state.compatible (scale - 1)

@[simp]
theorem shift_step
    (state : TwoSidedHierarchy)
    (scale : ℤ) :
    (shift state).step scale =
      state.step (scale + 1) :=
  rfl

@[simp]
theorem unshift_step
    (state : TwoSidedHierarchy)
    (scale : ℤ) :
    (unshift state).step scale =
      state.step (scale - 1) :=
  rfl

@[simp]
theorem shift_unshift
    (state : TwoSidedHierarchy) :
    shift (unshift state) = state := by
  apply ext
  funext scale
  simp [shift, unshift]

@[simp]
theorem unshift_shift
    (state : TwoSidedHierarchy) :
    unshift (shift state) = state := by
  apply ext
  funext scale
  simp [shift, unshift]

/-- Invertible native scale translation on the two-sided Hat hierarchy. -/
def shiftEquiv :
    TwoSidedHierarchy ≃ TwoSidedHierarchy where
  toFun := shift
  invFun := unshift
  left_inv := unshift_shift
  right_inv := shift_unshift

end TwoSidedHierarchy

/--
Hilbert sum of native Hat-energy coefficients indexed by legal two-sided
hierarchy states.
-/
abbrev TwoSidedScaleHilbert :=
  ℓ²(TwoSidedHierarchy, Hat.RealEnergySector)

/-- Reindex one square-summable state by an equivalence of Hat hierarchies. -/
noncomputable def hilbertReindex
    (equiv : TwoSidedHierarchy ≃ TwoSidedHierarchy)
    (state : TwoSidedScaleHilbert) :
    TwoSidedScaleHilbert :=
  ⟨fun hierarchy => state (equiv.symm hierarchy), by
    apply (memℓp_gen_iff (p := 2) (by norm_num)).2
    have hstate :
        Summable
          (fun hierarchy =>
            ‖state hierarchy‖ ^
              (2 : ENNReal).toReal) :=
      (memℓp_gen_iff (p := 2)
        (by norm_num)).1 state.property
    change Summable
      ((fun hierarchy =>
          ‖state hierarchy‖ ^
            (2 : ENNReal).toReal) ∘ equiv.symm)
    exact equiv.symm.summable_iff.mpr hstate⟩

@[simp]
theorem hilbertReindex_apply
    (equiv : TwoSidedHierarchy ≃ TwoSidedHierarchy)
    (state : TwoSidedScaleHilbert)
    (hierarchy : TwoSidedHierarchy) :
    hilbertReindex equiv state hierarchy =
      state (equiv.symm hierarchy) :=
  rfl

/-- Reindexing by the identity hierarchy equivalence is the identity. -/
theorem hilbertReindex_refl
    (state : TwoSidedScaleHilbert) :
    hilbertReindex (Equiv.refl TwoSidedHierarchy) state =
      state := by
  apply lp.ext
  funext hierarchy
  rfl

/-- Reindexing respects composition of hierarchy equivalences. -/
theorem hilbertReindex_trans
    (first second :
      TwoSidedHierarchy ≃ TwoSidedHierarchy)
    (state : TwoSidedScaleHilbert) :
    hilbertReindex (first.trans second) state =
      hilbertReindex second (hilbertReindex first state) := by
  apply lp.ext
  funext hierarchy
  rfl

/-- Reindexing is linear in native Hat-energy coefficients. -/
noncomputable def hilbertReindexLinearEquiv
    (equiv : TwoSidedHierarchy ≃ TwoSidedHierarchy) :
    TwoSidedScaleHilbert ≃ₗ[ℝ]
      TwoSidedScaleHilbert where
  toFun := hilbertReindex equiv
  invFun := hilbertReindex equiv.symm
  left_inv state := by
    apply lp.ext
    funext hierarchy
    simp [hilbertReindex_apply]
  right_inv state := by
    apply lp.ext
    funext hierarchy
    simp [hilbertReindex_apply]
  map_add' left right := by
    apply lp.ext
    funext hierarchy
    rfl
  map_smul' scalar state := by
    apply lp.ext
    funext hierarchy
    rfl

/-- Reindexing a Hat hierarchy Hilbert sum preserves its norm exactly. -/
theorem norm_hilbertReindex
    (equiv : TwoSidedHierarchy ≃ TwoSidedHierarchy)
    (state : TwoSidedScaleHilbert) :
    ‖hilbertReindex equiv state‖ = ‖state‖ := by
  have hrpow :
      ‖hilbertReindex equiv state‖ ^ (2 : ENNReal).toReal =
        ‖state‖ ^ (2 : ENNReal).toReal := by
    rw [lp.norm_rpow_eq_tsum (p := 2)
      (by norm_num)]
    rw [lp.norm_rpow_eq_tsum (p := 2)
      (by norm_num)]
    simpa only [hilbertReindex_apply] using
      (equiv.symm.tsum_eq
        (fun hierarchy =>
          ‖state hierarchy‖ ^
            (2 : ENNReal).toReal))
  have hsquare :
      ‖hilbertReindex equiv state‖ ^ (2 : ℕ) =
        ‖state‖ ^ (2 : ℕ) := by
    simpa [ENNReal.toReal_ofNat, Real.rpow_two] using hrpow
  rcases (sq_eq_sq_iff_eq_or_eq_neg.mp hsquare) with h | h
  · exact h
  · nlinarith [norm_nonneg (hilbertReindex equiv state),
      norm_nonneg state]

/-- Every hierarchy reindexing is a native real-linear isometry. -/
noncomputable def hilbertReindexIsometryEquiv
    (equiv : TwoSidedHierarchy ≃ TwoSidedHierarchy) :
    TwoSidedScaleHilbert ≃ₗᵢ[ℝ]
      TwoSidedScaleHilbert :=
  LinearIsometryEquiv.mk
    (hilbertReindexLinearEquiv equiv)
    (norm_hilbertReindex equiv)

/--
The intrinsic two-sided Hat scale shift is a real-unitary operator.
-/
noncomputable def unitaryScaleShift :
    TwoSidedScaleHilbert ≃ₗᵢ[ℝ]
      TwoSidedScaleHilbert :=
  hilbertReindexIsometryEquiv
    TwoSidedHierarchy.shiftEquiv

@[simp]
theorem unitaryScaleShift_apply
    (state : TwoSidedScaleHilbert)
    (hierarchy : TwoSidedHierarchy) :
    unitaryScaleShift state hierarchy =
      state (TwoSidedHierarchy.unshift hierarchy) :=
  rfl

theorem unitaryScaleShift_norm
    (state : TwoSidedScaleHilbert) :
    ‖unitaryScaleShift state‖ = ‖state‖ :=
  unitaryScaleShift.norm_map state

end

end AnalyticEEP
end HatHull
end EEPRH
