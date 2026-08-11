import EEPRH.AnalyticEEP.NativeProfileFaithfulHatThetaScaleMemoryColligation
import Mathlib.Analysis.Normed.Lp.ProdLp

/-!
# The profile-faithful Hat scale-memory colligation as a genuine unitary

The earlier scale-memory construction proved involutivity and the exact
positive two-port energy ledger on the record
`ThetaProfileScaleMemoryState`.  This file packages the same primitive Hat
incidence map on the actual `L²` product Hilbert carrier.  No spectral
parameter, theta zero, graph-admission predicate, or arithmetic conclusion
enters the construction.

This is the bounded incidence block required by a later source-aware
unbounded operator.  It is not itself asserted to be that generator.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeProfileFaithfulHatThetaScaleMemoryUnitary

open NativeProfileFaithfulHatThetaScaleMemoryColligation

noncomputable section

/-- Positive visible-plus-memory carrier at one legal Hat refinement. -/
abbrev ThetaProfileScaleMemoryHilbert (depth : ℕ) :=
  WithLp 2
    (ThetaProfileOccurrenceHilbert depth ×
      ThetaProfileOccurrenceHilbert depth)

/-- Forget only the `WithLp` wrapper.  Both full profile channels remain. -/
def scaleMemoryPair
    {depth : ℕ}
    (state : ThetaProfileScaleMemoryHilbert depth) :
    ThetaProfileOccurrenceHilbert depth ×
      ThetaProfileOccurrenceHilbert depth :=
  WithLp.ofLp state

/-- The primitive colligation on the positive product carrier. -/
def thetaProfileScaleMemoryUnitaryToFun
    (depth : ℕ)
    (state : ThetaProfileScaleMemoryHilbert depth) :
    ThetaProfileScaleMemoryHilbert depth :=
  let pair := scaleMemoryPair state
  WithLp.toLp 2
    (thetaProfileOccurrenceVisible depth pair.1 +
        thetaProfileOccurrenceDetail depth pair.2,
      thetaProfileOccurrenceDetail depth pair.1 -
        thetaProfileOccurrenceVisible depth pair.2)

@[simp]
theorem thetaProfileScaleMemoryUnitaryToFun_fst
    (depth : ℕ)
    (state : ThetaProfileScaleMemoryHilbert depth) :
    (scaleMemoryPair
      (thetaProfileScaleMemoryUnitaryToFun depth state)).1 =
      thetaProfileOccurrenceVisible depth (scaleMemoryPair state).1 +
        thetaProfileOccurrenceDetail depth (scaleMemoryPair state).2 := by
  rfl

@[simp]
theorem thetaProfileScaleMemoryUnitaryToFun_snd
    (depth : ℕ)
    (state : ThetaProfileScaleMemoryHilbert depth) :
    (scaleMemoryPair
      (thetaProfileScaleMemoryUnitaryToFun depth state)).2 =
      thetaProfileOccurrenceDetail depth (scaleMemoryPair state).1 -
        thetaProfileOccurrenceVisible depth (scaleMemoryPair state).2 := by
  rfl

/-- The bundled map is additive. -/
theorem thetaProfileScaleMemoryUnitaryToFun_add
    (depth : ℕ)
    (left right : ThetaProfileScaleMemoryHilbert depth) :
    thetaProfileScaleMemoryUnitaryToFun depth (left + right) =
      thetaProfileScaleMemoryUnitaryToFun depth left +
        thetaProfileScaleMemoryUnitaryToFun depth right := by
  apply WithLp.ofLp_injective
  apply Prod.ext
  · simp [thetaProfileScaleMemoryUnitaryToFun, scaleMemoryPair,
      map_add, thetaProfileOccurrenceDetail_add]
    abel
  · simp [thetaProfileScaleMemoryUnitaryToFun, scaleMemoryPair,
      map_add, thetaProfileOccurrenceDetail_add]
    abel

/-- The bundled map commutes with complex scaling. -/
theorem thetaProfileScaleMemoryUnitaryToFun_smul
    (depth : ℕ) (scalar : ℂ)
    (state : ThetaProfileScaleMemoryHilbert depth) :
    thetaProfileScaleMemoryUnitaryToFun depth (scalar • state) =
      scalar • thetaProfileScaleMemoryUnitaryToFun depth state := by
  apply WithLp.ofLp_injective
  apply Prod.ext
  · simp [thetaProfileScaleMemoryUnitaryToFun, scaleMemoryPair,
      thetaProfileOccurrenceDetail]
    module
  · simp [thetaProfileScaleMemoryUnitaryToFun, scaleMemoryPair,
      thetaProfileOccurrenceDetail]
    module

/-- Linear form of the fixed full-profile Hat colligation. -/
def thetaProfileScaleMemoryUnitaryLinearMap
    (depth : ℕ) :
    ThetaProfileScaleMemoryHilbert depth →ₗ[ℂ]
      ThetaProfileScaleMemoryHilbert depth where
  toFun := thetaProfileScaleMemoryUnitaryToFun depth
  map_add' := thetaProfileScaleMemoryUnitaryToFun_add depth
  map_smul' := thetaProfileScaleMemoryUnitaryToFun_smul depth

/-- The product-carrier map is the earlier record-level colligation. -/
theorem thetaProfileScaleMemoryUnitaryToFun_agrees
    (depth : ℕ)
    (state : ThetaProfileScaleMemoryHilbert depth) :
    let output := thetaProfileScaleMemoryColligation depth
      ⟨(scaleMemoryPair state).1, (scaleMemoryPair state).2⟩
    scaleMemoryPair (thetaProfileScaleMemoryUnitaryToFun depth state) =
      (output.visible, output.memory) := by
  rfl

/-- The full-carrier colligation is an involution. -/
theorem thetaProfileScaleMemoryUnitaryToFun_involutive
    (depth : ℕ)
    (state : ThetaProfileScaleMemoryHilbert depth) :
    thetaProfileScaleMemoryUnitaryToFun depth
        (thetaProfileScaleMemoryUnitaryToFun depth state) = state := by
  apply WithLp.ofLp_injective
  let input : ThetaProfileScaleMemoryState depth :=
    ⟨(scaleMemoryPair state).1, (scaleMemoryPair state).2⟩
  have hinv := thetaProfileScaleMemoryColligation_involutive depth input
  have hpair := congrArg
    (fun output : ThetaProfileScaleMemoryState depth =>
      (output.visible, output.memory)) hinv
  change
    scaleMemoryPair
        (thetaProfileScaleMemoryUnitaryToFun depth
          (thetaProfileScaleMemoryUnitaryToFun depth state)) =
      scaleMemoryPair state
  simpa [input, thetaProfileScaleMemoryUnitaryToFun_agrees] using hpair

/-- Exact norm preservation on the true positive product Hilbert carrier. -/
theorem norm_thetaProfileScaleMemoryUnitaryToFun
    (depth : ℕ)
    (state : ThetaProfileScaleMemoryHilbert depth) :
    ‖thetaProfileScaleMemoryUnitaryToFun depth state‖ = ‖state‖ := by
  have henergy := thetaProfileScaleMemoryColligation_energy depth
    (⟨(scaleMemoryPair state).1,
      (scaleMemoryPair state).2⟩ : ThetaProfileScaleMemoryState depth)
  have hsquare :
      ‖thetaProfileScaleMemoryUnitaryToFun depth state‖ ^ 2 =
        ‖state‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2,
      WithLp.prod_norm_sq_eq_of_L2]
    change
      ‖(scaleMemoryPair
          (thetaProfileScaleMemoryUnitaryToFun depth state)).1‖ ^ 2 +
          ‖(scaleMemoryPair
            (thetaProfileScaleMemoryUnitaryToFun depth state)).2‖ ^ 2 =
        ‖(scaleMemoryPair state).1‖ ^ 2 +
          ‖(scaleMemoryPair state).2‖ ^ 2
    simpa [ThetaProfileScaleMemoryState.energy,
      thetaProfileScaleMemoryUnitaryToFun_agrees] using henergy
  nlinarith [norm_nonneg state,
    norm_nonneg (thetaProfileScaleMemoryUnitaryToFun depth state)]

/-- The incidence colligation as a linear involutive equivalence. -/
def thetaProfileScaleMemoryLinearEquiv
    (depth : ℕ) :
    ThetaProfileScaleMemoryHilbert depth ≃ₗ[ℂ]
      ThetaProfileScaleMemoryHilbert depth where
  toLinearMap := thetaProfileScaleMemoryUnitaryLinearMap depth
  invFun := thetaProfileScaleMemoryUnitaryToFun depth
  left_inv := thetaProfileScaleMemoryUnitaryToFun_involutive depth
  right_inv := thetaProfileScaleMemoryUnitaryToFun_involutive depth

/-- The fixed profile-faithful Hat source/detail router is a unitary on the
entire visible-plus-memory carrier. -/
def thetaProfileScaleMemoryUnitary
    (depth : ℕ) :
    ThetaProfileScaleMemoryHilbert depth ≃ₗᵢ[ℂ]
      ThetaProfileScaleMemoryHilbert depth :=
  LinearIsometryEquiv.mk
    (thetaProfileScaleMemoryLinearEquiv depth)
    (norm_thetaProfileScaleMemoryUnitaryToFun depth)

@[simp]
theorem thetaProfileScaleMemoryUnitary_apply
    (depth : ℕ)
    (state : ThetaProfileScaleMemoryHilbert depth) :
    thetaProfileScaleMemoryUnitary depth state =
      thetaProfileScaleMemoryUnitaryToFun depth state :=
  rfl

@[simp]
theorem thetaProfileScaleMemoryUnitary_sq
    (depth : ℕ)
    (state : ThetaProfileScaleMemoryHilbert depth) :
    thetaProfileScaleMemoryUnitary depth
        (thetaProfileScaleMemoryUnitary depth state) = state :=
  thetaProfileScaleMemoryUnitaryToFun_involutive depth state

end

end NativeProfileFaithfulHatThetaScaleMemoryUnitary
end AnalyticEEP
end HatHull
end EEPRH
