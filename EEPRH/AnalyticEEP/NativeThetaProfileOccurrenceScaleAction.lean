import EEPRH.AnalyticEEP.NativeThetaProfileLogShift
import EEPRH.AnalyticEEP.NativeProfileFaithfulHatThetaScaleMemoryColligation

/-!
# Occurrence-wise logarithmic scale action

The logarithmic translation of the complete theta profile is lifted
coordinatewise to every authenticated Hat cylinder.  This retains the full
arithmetic-role, chirality, occurrence, and analytic-scale data.  The action
is fixed and parameter independent.

The central theorem is the primitive commuting square: profile translation
commutes with one legal PF-normalized Hat refinement.  Thus scale motion is
performed on the full state before any coarsening or Mellin readout.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeThetaProfileOccurrenceScaleAction

open NativeThetaProfileLogShift
open NativeContinuousThetaCAPHilbertCarrier
open NativeEulerMellinCellwiseEmbedding
open NativeProfileFaithfulHatThetaSynthesis
open NativeProfileFaithfulHatThetaScaleMemoryColligation

noncomputable section

/-- Coordinatewise logarithmic translation on a complete finite Hat carrier. -/
def thetaProfileHatLogShiftEquiv
    (depth : ℕ) (a : ℝ) :
    ThetaProfileHatHilbert depth ≃ₗᵢ[ℂ]
      ThetaProfileHatHilbert depth :=
  LinearIsometryEquiv.piLpCongrRight 2
    (fun _ => thetaProfileLogShiftEquiv a)

@[simp]
theorem thetaProfileHatLogShiftEquiv_apply
    (depth : ℕ) (a : ℝ)
    (state : ThetaProfileHatHilbert depth)
    (patch : hierarchySystem.LegalPatch depth.succ) :
    thetaProfileHatLogShiftEquiv depth a state patch =
      thetaProfileLogShift a (state patch) :=
  rfl

/-- The full Hat occurrence shift preserves the complete positive norm. -/
@[simp]
theorem norm_thetaProfileHatLogShift
    (depth : ℕ) (a : ℝ)
    (state : ThetaProfileHatHilbert depth) :
    ‖thetaProfileHatLogShiftEquiv depth a state‖ = ‖state‖ :=
  (thetaProfileHatLogShiftEquiv depth a).norm_map state

/-- The opposite occurrence shift is the inverse. -/
@[simp]
theorem thetaProfileHatLogShift_neg
    (depth : ℕ) (a : ℝ)
    (state : ThetaProfileHatHilbert depth) :
    thetaProfileHatLogShiftEquiv depth (-a)
        (thetaProfileHatLogShiftEquiv depth a state) = state := by
  apply PiLp.ext
  intro patch
  simp

/-- One primitive legal Hat refinement commutes with full-profile logarithmic
translation.  Neither side performs a Mellin readout. -/
theorem thetaProfileHatRefine_logShift
    (depth : ℕ) (a : ℝ)
    (state : ThetaProfileHatHilbert depth) :
    thetaProfileHatRefine depth
        (thetaProfileHatLogShiftEquiv depth a state) =
      thetaProfileHatLogShiftEquiv depth.succ a
        (thetaProfileHatRefine depth state) := by
  apply PiLp.ext
  intro next
  simp only [thetaProfileHatRefine_apply,
    thetaProfileHatLogShiftEquiv_apply]
  exact ((thetaProfileLogShift a).map_smul _ _).symm

/-- Bundled occurrence refinement commutes with the full-profile scale
action. -/
theorem thetaProfileOccurrenceW_logShift
    (depth : ℕ) (a : ℝ)
    (state : ThetaProfileParentHilbert depth) :
    thetaProfileOccurrenceW depth
        (thetaProfileHatLogShiftEquiv depth a state) =
      thetaProfileHatLogShiftEquiv depth.succ a
        (thetaProfileOccurrenceW depth state) :=
  thetaProfileHatRefine_logShift depth a state

/-- Continuous-linear form of the full occurrence shift. -/
def thetaProfileHatLogShiftCLM
    (depth : ℕ) (a : ℝ) :
    ThetaProfileHatHilbert depth →L[ℂ]
      ThetaProfileHatHilbert depth :=
  (thetaProfileHatLogShiftEquiv depth a).toContinuousLinearEquiv.toContinuousLinearMap

@[simp]
theorem thetaProfileHatLogShiftCLM_apply
    (depth : ℕ) (a : ℝ)
    (state : ThetaProfileHatHilbert depth) :
    thetaProfileHatLogShiftCLM depth a state =
      thetaProfileHatLogShiftEquiv depth a state :=
  rfl

/-- The adjoint of a full-profile scale shift is the opposite shift. -/
theorem thetaProfileHatLogShiftCLM_adjoint
    (depth : ℕ) (a : ℝ) :
    ContinuousLinearMap.adjoint
        (thetaProfileHatLogShiftCLM depth a) =
      thetaProfileHatLogShiftCLM depth (-a) := by
  unfold thetaProfileHatLogShiftCLM
  rw [(thetaProfileHatLogShiftEquiv depth a).adjoint_eq_symm]
  apply ContinuousLinearMap.ext
  intro state
  apply PiLp.ext
  intro patch
  rfl

/-- Adjoint coarsening also commutes with the full-profile logarithmic scale
action.  This is derived from the primitive refinement square and unitarity,
not postulated as a readout law. -/
theorem thetaProfileOccurrenceP_logShift
    (depth : ℕ) (a : ℝ)
    (state : ThetaProfileOccurrenceHilbert depth) :
    thetaProfileOccurrenceP depth
        (thetaProfileHatLogShiftEquiv depth.succ a state) =
      thetaProfileHatLogShiftEquiv depth a
        (thetaProfileOccurrenceP depth state) := by
  have hcomm :
      thetaProfileOccurrenceWCLM depth ∘L
          thetaProfileHatLogShiftCLM depth (-a) =
        thetaProfileHatLogShiftCLM depth.succ (-a) ∘L
          thetaProfileOccurrenceWCLM depth := by
    apply ContinuousLinearMap.ext
    intro parent
    exact thetaProfileOccurrenceW_logShift depth (-a) parent
  have hadjoint := congrArg ContinuousLinearMap.adjoint hcomm
  rw [ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_comp,
      thetaProfileHatLogShiftCLM_adjoint,
      thetaProfileHatLogShiftCLM_adjoint] at hadjoint
  have happ := congrArg (fun operator => operator state) hadjoint.symm
  simpa [thetaProfileOccurrenceP] using happ

/-- Root insertion commutes with logarithmic translation. -/
theorem thetaProfileHatRootEmbedding_logShift
    (a : ℝ)
    (profile : ContinuousThetaCAPCoefficientHilbert) :
    thetaProfileHatRootEmbedding
        (thetaProfileLogShift a profile) =
      thetaProfileHatLogShiftEquiv 0 a
        (thetaProfileHatRootEmbedding profile) := by
  apply PiLp.ext
  intro patch
  by_cases hpatch : patch = mellinCAPRootPatch
  · subst patch
    simp [thetaProfileHatRootEmbedding,
      thetaProfileHatRootEmbeddingLinear]
  · simp [thetaProfileHatRootEmbedding,
      thetaProfileHatRootEmbeddingLinear, hpatch]

/-- The entire coherent Hat synthesis commutes with logarithmic translation. -/
theorem thetaProfileHatJ_logShift
    (depth : ℕ) (a : ℝ)
    (profile : ContinuousThetaCAPCoefficientHilbert) :
    thetaProfileHatJ depth (thetaProfileLogShift a profile) =
      thetaProfileHatLogShiftEquiv depth a
        (thetaProfileHatJ depth profile) := by
  induction depth with
  | zero =>
      exact thetaProfileHatRootEmbedding_logShift a profile
  | succ depth ih =>
      change
        thetaProfileHatRefine depth
            (thetaProfileHatJ depth
              (thetaProfileLogShift a profile)) =
          thetaProfileHatLogShiftEquiv depth.succ a
            (thetaProfileHatRefine depth
              (thetaProfileHatJ depth profile))
      rw [ih]
      exact thetaProfileHatRefine_logShift depth a
        (thetaProfileHatJ depth profile)

end

end NativeThetaProfileOccurrenceScaleAction
end AnalyticEEP
end HatHull
end EEPRH
