import EEPRH.AnalyticEEP.NativeProfileFaithfulHatThetaSourceAwareAdmissionAudit
import EEPRH.AnalyticEEP.NativeSelfDualThetaKernel

/-!
# Marked-orbit synthesis for the source-aware Hat colligation

The one-collar audit proves that a boundary inlet is not a completed scale
mode.  This file constructs the required next layer without collapsing the
Hat/CAP state: a copy of the full local visible-plus-memory Hilbert carrier is
placed at every member of the genuine injective marked Hat scale orbit.

Distinct marker positions are orthogonal.  Their Hilbert sum therefore
embeds isometrically into the complete two-sided hierarchy carrier.  The
fixed source-aware hierarchy unitary moves each marked cell by one genuine
inflation scale and applies the same primitive local colligation.  This is
the exact parameter-independent scale-detail synthesis; no scalar readout,
Xi zero, or spectral parameter is used to define it.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeProfileFaithfulHatThetaSourceAwareMarkedSynthesis

open scoped Classical lp

open NativeProfileFaithfulHatThetaScaleMemoryUnitary
open NativeProfileFaithfulHatThetaSourceAwareScaleUnitary

noncomputable section

/-- Complete local source-aware Hat/CAP port at one marked scale. -/
abbrev SourceAwareLocalCarrier :=
  ThetaProfileScaleMemoryHilbert 0

/-- Square-summable family of complete local ports over the genuine integral
marked Hat scale line. -/
abbrev SourceAwareMarkedCarrier :=
  ℓ²(ℤ, SourceAwareLocalCarrier)

local instance twoSidedHierarchyDecidableEq :
    DecidableEq TwoSidedHierarchy :=
  Classical.decEq _

/-- Isometric insertion of one complete local port at one genuine marked Hat
hierarchy. -/
def sourceAwareMarkedScaleInsertion
    (scale : ℤ) :
    SourceAwareLocalCarrier →ₗᵢ[ℂ]
      ThetaSourceAwareTwoSidedScaleHilbert where
  toLinearMap :=
    lp.lsingle
      (𝕜 := ℂ)
      (E := fun _ : TwoSidedHierarchy => SourceAwareLocalCarrier)
      2 (markedScaleHierarchy scale)
  norm_map' state :=
    lp.norm_single (p := (2 : ENNReal)) (by norm_num) _ _

@[simp]
theorem sourceAwareMarkedScaleInsertion_apply
    (scale : ℤ) (state : SourceAwareLocalCarrier) :
    sourceAwareMarkedScaleInsertion scale state =
      lp.single 2 (markedScaleHierarchy scale) state :=
  rfl

/-- Different marked scales carry orthogonal copies of the entire local
source-aware port—not merely orthogonal scalar readings. -/
theorem orthogonal_sourceAwareMarkedScaleInsertion :
    OrthogonalFamily ℂ
      (fun _ : ℤ => SourceAwareLocalCarrier)
      sourceAwareMarkedScaleInsertion := by
  intro left right hleftRight leftState rightState
  change
    inner ℂ
        (lp.single
          (E := fun _ : TwoSidedHierarchy => SourceAwareLocalCarrier)
          2 (markedScaleHierarchy left) leftState)
        (lp.single
          (E := fun _ : TwoSidedHierarchy => SourceAwareLocalCarrier)
          2 (markedScaleHierarchy right) rightState) = 0
  rw [lp.inner_single_left]
  have hscale :
      markedScaleHierarchy left ≠ markedScaleHierarchy right := by
    intro heq
    exact hleftRight (markedScaleHierarchy_injective heq)
  rw [lp.single_apply_ne
    (E := fun _ : TwoSidedHierarchy => SourceAwareLocalCarrier)
    2
    (markedScaleHierarchy right)
    rightState
    hscale]
  simp

/-- Parameter-independent, scale-detail-preserving synthesis of the marked
multichannel carrier into the complete legal Hat hierarchy carrier. -/
def sourceAwareMarkedSynthesis :
    SourceAwareMarkedCarrier →ₗᵢ[ℂ]
      ThetaSourceAwareTwoSidedScaleHilbert :=
  orthogonal_sourceAwareMarkedScaleInsertion.linearIsometry

@[simp]
theorem sourceAwareMarkedSynthesis_single
    (scale : ℤ) (state : SourceAwareLocalCarrier) :
    sourceAwareMarkedSynthesis (lp.single 2 scale state) =
      sourceAwareMarkedScaleInsertion scale state := by
  exact
    orthogonal_sourceAwareMarkedScaleInsertion
      |>.linearIsometry_apply_single state

/-- The synthesis loses no channel or scale-detail energy. -/
theorem norm_sourceAwareMarkedSynthesis
    (state : SourceAwareMarkedCarrier) :
    ‖sourceAwareMarkedSynthesis state‖ = ‖state‖ :=
  sourceAwareMarkedSynthesis.norm_map state

/-- The full hierarchy unitary moves one complete marked port through one
actual Hat inflation step and applies the primitive local colligation. -/
theorem thetaSourceAwareScaleUnitary_markedScaleInsertion
    (scale : ℤ) (state : SourceAwareLocalCarrier) :
    thetaSourceAwareScaleUnitary
        (sourceAwareMarkedScaleInsertion scale state) =
      sourceAwareMarkedScaleInsertion (scale - 1)
        (thetaProfileScaleMemoryUnitary 0 state) := by
  apply lp.ext
  funext hierarchy
  by_cases hhierarchy : hierarchy = markedScaleHierarchy (scale - 1)
  · subst hierarchy
    change
      thetaProfileScaleMemoryUnitary 0
          ((lp.single 2 (markedScaleHierarchy scale) state :
              ThetaSourceAwareTwoSidedScaleHilbert)
            (TwoSidedHierarchy.shiftEquiv.symm
              (markedScaleHierarchy (scale - 1)))) =
        (lp.single 2 (markedScaleHierarchy (scale - 1))
            (thetaProfileScaleMemoryUnitary 0 state) :
              ThetaSourceAwareTwoSidedScaleHilbert)
          (markedScaleHierarchy (scale - 1))
    rw [show TwoSidedHierarchy.shiftEquiv.symm
          (markedScaleHierarchy (scale - 1)) =
        markedScaleHierarchy scale by
      change TwoSidedHierarchy.unshift
          (markedScaleHierarchy (scale - 1)) = _
      rw [unshift_markedScaleHierarchy]
      congr 1
      omega]
    rw [lp.single_apply_self, lp.single_apply_self]
  · have hpreimage :
        TwoSidedHierarchy.shiftEquiv.symm hierarchy ≠
          markedScaleHierarchy scale := by
      intro heq
      apply hhierarchy
      calc
        hierarchy = TwoSidedHierarchy.shiftEquiv
            (TwoSidedHierarchy.shiftEquiv.symm hierarchy) := by
          symm
          exact TwoSidedHierarchy.shiftEquiv.apply_symm_apply hierarchy
        _ = TwoSidedHierarchy.shiftEquiv
            (markedScaleHierarchy scale) := by rw [heq]
        _ = markedScaleHierarchy (scale - 1) :=
          shift_markedScaleHierarchy scale
    change
      thetaProfileScaleMemoryUnitary 0
          ((lp.single 2 (markedScaleHierarchy scale) state :
              ThetaSourceAwareTwoSidedScaleHilbert)
            (TwoSidedHierarchy.shiftEquiv.symm hierarchy)) =
        (lp.single 2 (markedScaleHierarchy (scale - 1))
            (thetaProfileScaleMemoryUnitary 0 state) :
              ThetaSourceAwareTwoSidedScaleHilbert) hierarchy
    rw [lp.single_apply_ne 2 _ _ hpreimage]
    rw [lp.single_apply_ne 2 _ _ hhierarchy]
    exact map_zero (thetaProfileScaleMemoryUnitary 0)

/-- Exact intertwining on every finitely supported marked Hat current.  This
is the finite-cell form from which a completed intertwining can be obtained
by density and continuity. -/
theorem thetaSourceAwareScaleUnitary_finiteMarkedSynthesis
    (support : Finset ℤ)
    (coefficient : ℤ → SourceAwareLocalCarrier) :
    thetaSourceAwareScaleUnitary
        (∑ scale ∈ support,
          sourceAwareMarkedScaleInsertion scale (coefficient scale)) =
      ∑ scale ∈ support,
        sourceAwareMarkedScaleInsertion (scale - 1)
          (thetaProfileScaleMemoryUnitary 0 (coefficient scale)) := by
  simp_rw [map_sum,
    thetaSourceAwareScaleUnitary_markedScaleInsertion]

end

end NativeProfileFaithfulHatThetaSourceAwareMarkedSynthesis
end AnalyticEEP
end HatHull
end EEPRH
