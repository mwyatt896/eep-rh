import EEPRH.AnalyticEEP.NativeEulerMellinCellwiseEmbedding
import EEPRH.AnalyticEEP.NativePrimitiveThetaMellinCAPNoGo
import EEPRH.AnalyticEEP.NativeRiemannReduction

/-!
# Canonical cross-carrier factorization and the exact Mellin boundary

The legal Hat hierarchy supplies three parameter-free Hilbert maps:

* `Jₙ`, the isometric insertion of a Mellin/Hat state into the authenticated
  cellwise hierarchy;
* `Wₙ`, the diagonal unitary Hat scale shift on every retained cell; and
* `Pₙ = Jₙ*`, the contractive coarsening back to the Mellin/Hat carrier.

This file proves the exact primitive factorization

`U = Pₙ Wₙ Jₙ`,

where `U` is the two-channel unitary Hat scale shift.  It then proves the
precise boundary for the parameter-weighted Mellin transfer

`Tₛ = η^(Re(s)-1/2) U`.

On a nonzero mode, a factorization of `Tₛ` through an isometry and a
contraction implies `Re(s) ≤ 1/2`; together with reflected factorization it
implies `Re(s) = 1/2`.  Thus the geometry-only factorization is complete, and
the additional parameter-dependent cross-carrier identity is exactly the
remaining zero-mode admission theorem rather than a consequence of bare PF
refinement.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeEulerMellinCrossCarrierFactorization

open scoped RealInnerProductSpace
open NativeCriticalStripDependency
open NativeCompletedXiEEP
open NativeEulerMellinCellwiseEmbedding
open NativeSpectralHatCoupling
open NativeXiCyclic
open NativeXiMellinEnergy
open NativeXiMellinSelectionBoundary
open NativeRiemannReduction

noncomputable section

/-! ## The cellwise unitary Hat scale shift -/

/-- Apply the same native unitary Hat shift to every authenticated cell. -/
def mellinCAPCellwiseShiftLinear
    (depth : ℕ) :
    MellinCAPHilbert depth →ₗ[ℝ] MellinCAPHilbert depth where
  toFun state :=
    WithLp.toLp 2 fun patch =>
      coupledHatScaleShiftEquiv (state patch)
  map_add' left right := by
    apply PiLp.ext
    intro patch
    exact map_add coupledHatScaleShiftEquiv
      (left patch) (right patch)
  map_smul' scalar state := by
    apply PiLp.ext
    intro patch
    exact map_smul coupledHatScaleShiftEquiv
      scalar (state patch)

@[simp]
theorem mellinCAPCellwiseShiftLinear_apply
    (depth : ℕ)
    (state : MellinCAPHilbert depth)
    (patch : hierarchySystem.LegalPatch depth.succ) :
    mellinCAPCellwiseShiftLinear depth state patch =
      coupledHatScaleShiftEquiv (state patch) :=
  rfl

set_option maxHeartbeats 800000 in
/-- The cellwise Hat shift preserves the complete positive CAP norm. -/
theorem norm_mellinCAPCellwiseShiftLinear
    (depth : ℕ)
    (state : MellinCAPHilbert depth) :
    ‖mellinCAPCellwiseShiftLinear depth state‖ = ‖state‖ := by
  have hsquare :
      ‖mellinCAPCellwiseShiftLinear depth state‖ ^ 2 =
        ‖state‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    apply Finset.sum_congr rfl
    intro patch _
    rw [mellinCAPCellwiseShiftLinear_apply,
      coupledHatScaleShiftEquiv.norm_map]
  rcases (sq_eq_sq_iff_eq_or_eq_neg.mp hsquare) with h | h
  · exact h
  · nlinarith [norm_nonneg
        (mellinCAPCellwiseShiftLinear depth state),
      norm_nonneg state]

/-- The cellwise Hat shift bundled as a real-linear isometry. -/
def mellinCAPCellwiseShift
    (depth : ℕ) :
    MellinCAPHilbert depth →ₗᵢ[ℝ] MellinCAPHilbert depth :=
  LinearIsometry.mk
    (mellinCAPCellwiseShiftLinear depth)
    (norm_mellinCAPCellwiseShiftLinear depth)

/-! ## Commutation with primitive legal refinement -/

/-- Unit scale transport commutes with one primitive PF Hat refinement. -/
theorem mellinCAPCellwiseShift_refine
    (depth : ℕ)
    (state : MellinCAPHilbert depth) :
    mellinCAPCellwiseShift depth.succ
        (mellinCAPPureRefineIsometry depth state) =
      mellinCAPPureRefineIsometry depth
        (mellinCAPCellwiseShift depth state) := by
  apply PiLp.ext
  intro next
  change
    coupledHatScaleShiftEquiv
        (Real.sqrt
            (slotProbability
              (terminalParent
                (legalPatchSuccEquiv depth next).1.1)
              (legalPatchSuccEquiv depth next).2) •
          state (legalPatchSuccEquiv depth next).1) =
      Real.sqrt
          (slotProbability
            (terminalParent
              (legalPatchSuccEquiv depth next).1.1)
            (legalPatchSuccEquiv depth next).2) •
        coupledHatScaleShiftEquiv
          (state (legalPatchSuccEquiv depth next).1)
  exact map_smul coupledHatScaleShiftEquiv _ _

/-- Unit scale transport commutes with `Jₙ` at every finite depth. -/
theorem mellinCAPCellwiseShift_J
    (depth : ℕ)
    (state : SpectralHatHilbert) :
    mellinCAPCellwiseShift depth
        (mellinCAPJ depth state) =
      mellinCAPJ depth
        (coupledHatScaleShiftEquiv state) := by
  induction depth with
  | zero =>
      apply PiLp.ext
      intro patch
      by_cases hpatch : patch = mellinCAPRootPatch
      · subst patch
        simp [mellinCAPJ, mellinCAPRootEmbedding,
          mellinCAPRootEmbeddingLinear,
          mellinCAPCellwiseShift]
      · simp [mellinCAPJ, mellinCAPRootEmbedding,
          mellinCAPRootEmbeddingLinear,
          mellinCAPCellwiseShift, hpatch,
          coupledHatScaleShiftEquiv_apply,
          coupledHatScaleShiftOperator]
  | succ depth ih =>
      rw [← mellinCAPPureRefine_J,
        ← mellinCAPPureRefine_J,
        mellinCAPCellwiseShift_refine,
        ih]

/-! ## Contractive coarsening and the exact primitive factorization -/

/-- `Pₙ`: Hilbert adjoint of the authenticated cellwise insertion `Jₙ`. -/
def mellinCAPJProjection
    (depth : ℕ) :
    MellinCAPHilbert depth →L[ℝ] SpectralHatHilbert :=
  ContinuousLinearMap.adjoint
    (mellinCAPJ depth).toContinuousLinearMap

@[simp]
theorem mellinCAPJProjection_J
    (depth : ℕ)
    (state : SpectralHatHilbert) :
    mellinCAPJProjection depth (mellinCAPJ depth state) =
      state := by
  change
    (ContinuousLinearMap.adjoint
          (mellinCAPJ depth).toContinuousLinearMap ∘L
        (mellinCAPJ depth).toContinuousLinearMap) state =
      state
  rw [(mellinCAPJ depth).adjoint_comp_self]
  rfl

/-- Coarsening from the full cellwise carrier is contractive. -/
theorem norm_mellinCAPJProjection_le
    (depth : ℕ)
    (state : MellinCAPHilbert depth) :
    ‖mellinCAPJProjection depth state‖ ≤ ‖state‖ := by
  calc
    ‖mellinCAPJProjection depth state‖ ≤
        ‖mellinCAPJProjection depth‖ * ‖state‖ :=
      (mellinCAPJProjection depth).le_opNorm state
    _ = ‖(mellinCAPJ depth).toContinuousLinearMap‖ *
          ‖state‖ := by
      unfold mellinCAPJProjection
      rw [ContinuousLinearMap.adjoint.norm_map]
    _ ≤ 1 * ‖state‖ := by
      exact mul_le_mul_of_nonneg_right
        (mellinCAPJ depth).norm_toContinuousLinearMap_le
        (norm_nonneg state)
    _ = ‖state‖ := one_mul _

/--
The complete primitive cross-carrier identity: legal cellwise scale
transport, followed by conditional expectation, is exactly the native
unitary Hat scale shift.
-/
theorem primitive_crossCarrier_factorization
    (depth : ℕ)
    (state : SpectralHatHilbert) :
    mellinCAPJProjection depth
        (mellinCAPCellwiseShift depth
          (mellinCAPJ depth state)) =
      coupledHatScaleShiftEquiv state := by
  rw [mellinCAPCellwiseShift_J,
    mellinCAPJProjection_J]

/-! ## The parameter-dependent boundary -/

/-- The native hierarchy multiplier equals one exactly on the center line. -/
theorem hierarchyMultiplier_eq_one_iff_centered
    (point : SpectralPoint) :
    hierarchyMultiplier point = 1 ↔
      point.1 = (1 / 2 : ℝ) := by
  have hmono :
      StrictMono (etaReal ^ · : ℝ → ℝ) :=
    Real.strictMono_rpow_of_base_gt_one
      NativeInfinitePoissonRenormalization.one_lt_etaReal
  constructor
  · intro hmultiplier
    have hpow :
        etaReal ^ (point.1 - (1 / 2 : ℝ)) =
          etaReal ^ (0 : ℝ) := by
      simpa [hierarchyMultiplier] using hmultiplier
    have hexponent :
        point.1 - (1 / 2 : ℝ) = 0 :=
      hmono.injective hpow
    linarith
  · intro hcenter
    simp [hierarchyMultiplier, hcenter]

/--
The canonical primitive CAP factorization reproduces the parameter-weighted
transfer on a nonzero state exactly at the centered exponent.  This is the
machine-checked version of the finite-cell boundary: primitive lossless
refinement supplies the unitary scale transport, while the Mellin multiplier
requires the separate zero-mode admission law.
-/
theorem weighted_eq_primitive_crossCarrier_iff_centered
    (depth : ℕ)
    (point : SpectralPoint)
    {state : SpectralHatHilbert}
    (hstate : state ≠ 0) :
    spectralForwardHierarchyTransfer point state =
        mellinCAPJProjection depth
          (mellinCAPCellwiseShift depth
            (mellinCAPJ depth state)) ↔
      point.1 = (1 / 2 : ℝ) := by
  rw [primitive_crossCarrier_factorization]
  constructor
  · intro heq
    have hnorm := congrArg norm heq
    rw [norm_spectralForwardHierarchyTransfer,
      coupledHatScaleShiftEquiv.norm_map] at hnorm
    have hnormPos : 0 < ‖state‖ :=
      norm_pos_iff.mpr hstate
    have hmultiplier : hierarchyMultiplier point = 1 := by
      nlinarith
    exact
      (hierarchyMultiplier_eq_one_iff_centered point).mp
        hmultiplier
  · intro hcenter
    rw [spectralForwardHierarchyTransfer_apply,
      (hierarchyMultiplier_eq_one_iff_centered point).mpr
        hcenter,
      one_smul]

/--
Any isometric-insertion/contractive-readout factorization of the weighted
transfer on a nonzero state forces the centered left-half-plane inequality.
This theorem prevents a parameter from being hidden in a pulled-back norm.
-/
theorem leftHalfPlane_of_crossCarrier_factorization
    (point : SpectralPoint)
    {state : SpectralHatHilbert}
    (hstate : state ≠ 0)
    {carrier : Type*}
    [NormedAddCommGroup carrier]
    [InnerProductSpace ℝ carrier]
    (J : SpectralHatHilbert →ₗᵢ[ℝ] carrier)
    (W : carrier →ₗᵢ[ℝ] carrier)
    (P : carrier →L[ℝ] SpectralHatHilbert)
    (hP : ∀ x, ‖P x‖ ≤ ‖x‖)
    (hfactor :
      spectralForwardHierarchyTransfer point state =
        P (W (J state))) :
    point.1 ≤ (1 / 2 : ℝ) := by
  rw [← norm_spectralForwardHierarchyTransfer_le_iff
    point hstate]
  rw [hfactor]
  calc
    ‖P (W (J state))‖ ≤ ‖W (J state)‖ :=
      hP _
    _ = ‖J state‖ := W.norm_map _
    _ = ‖state‖ := J.norm_map _

/--
If the same nonzero mode has forward and reflected cross-carrier
factorizations, the parameter is on the critical line.
-/
theorem centered_of_bidirectional_crossCarrier_factorization
    (point : SpectralPoint)
    {state : SpectralHatHilbert}
    (hstate : state ≠ 0)
    {forwardCarrier reverseCarrier : Type*}
    [NormedAddCommGroup forwardCarrier]
    [InnerProductSpace ℝ forwardCarrier]
    [NormedAddCommGroup reverseCarrier]
    [InnerProductSpace ℝ reverseCarrier]
    (Jf : SpectralHatHilbert →ₗᵢ[ℝ] forwardCarrier)
    (Wf : forwardCarrier →ₗᵢ[ℝ] forwardCarrier)
    (Pf : forwardCarrier →L[ℝ] SpectralHatHilbert)
    (hfP : ∀ x, ‖Pf x‖ ≤ ‖x‖)
    (hf :
      spectralForwardHierarchyTransfer point state =
        Pf (Wf (Jf state)))
    (Jr : SpectralHatHilbert →ₗᵢ[ℝ] reverseCarrier)
    (Wr : reverseCarrier →ₗᵢ[ℝ] reverseCarrier)
    (Pr : reverseCarrier →L[ℝ] SpectralHatHilbert)
    (hrP : ∀ x, ‖Pr x‖ ≤ ‖x‖)
    (hr :
      spectralReflectedReverseHierarchyTransfer point state =
        Pr (Wr (Jr state))) :
    point.1 = (1 / 2 : ℝ) := by
  have hforward :
      ‖spectralForwardHierarchyTransfer point state‖ ≤
        ‖state‖ := by
    rw [hf]
    calc
      ‖Pf (Wf (Jf state))‖ ≤ ‖Wf (Jf state)‖ := hfP _
      _ = ‖Jf state‖ := Wf.norm_map _
      _ = ‖state‖ := Jf.norm_map _
  have hreverse :
      ‖spectralReflectedReverseHierarchyTransfer point state‖ ≤
        ‖state‖ := by
    rw [hr]
    calc
      ‖Pr (Wr (Jr state))‖ ≤ ‖Wr (Jr state)‖ := hrP _
      _ = ‖Jr state‖ := Wr.norm_map _
      _ = ‖state‖ := Jr.norm_map _
  exact
    (spectral_bidirectional_contractivity_iff_centered
      point hstate).mp ⟨hforward, hreverse⟩

/-! ## The exact completed admission statement -/

/--
Every closed native Xi zero has the parameter-weighted cross-carrier identity
on its concrete nonzero Mellin mode, at every authenticated Hat depth.

The definition mentions only already constructed maps; it introduces no
auxiliary energy witness, residual scalar, or adjustable norm.
-/
def NativeXiPrimitiveCrossCarrierAdmission : Prop :=
  ∀ sigma tau : ℝ,
    nativeXiEEP sigma tau = 0 →
      ∀ depth : ℕ,
        spectralForwardHierarchyTransfer (sigma, tau)
            (pairedMellinHatMode sigma tau) =
          mellinCAPJProjection depth
            (mellinCAPCellwiseShift depth
              (mellinCAPJ depth
                (pairedMellinHatMode sigma tau)))

/-- The completed cross-carrier admission is exactly the native critical-line law. -/
theorem nativeXiPrimitiveCrossCarrierAdmission_iff_criticalLine :
    NativeXiPrimitiveCrossCarrierAdmission ↔
      (∀ sigma tau : ℝ,
        nativeXiEEP sigma tau = 0 →
          sigma = (1 / 2 : ℝ)) := by
  constructor
  · intro hadmission sigma tau hzero
    exact
      (weighted_eq_primitive_crossCarrier_iff_centered
        0 (sigma, tau)
        (pairedMellinHatMode_ne_zero_of_nativeXiEEP_eq_zero
          hzero)).mp
        (hadmission sigma tau hzero 0)
  · intro hcritical sigma tau hzero depth
    exact
      (weighted_eq_primitive_crossCarrier_iff_centered
        depth (sigma, tau)
        (pairedMellinHatMode_ne_zero_of_nativeXiEEP_eq_zero
          hzero)).mpr
        (hcritical sigma tau hzero)

/--
Closed downstream theorem: proving the primitive weighted admission directly
from the arithmetic CAP incidence rules would prove Mathlib's exact RH.
-/
theorem riemannHypothesis_of_nativeXiPrimitiveCrossCarrierAdmission
    (hadmission : NativeXiPrimitiveCrossCarrierAdmission) :
    RiemannHypothesis := by
  apply riemannHypothesis_of_nativeXiCriticalLine
  exact
    nativeXiPrimitiveCrossCarrierAdmission_iff_criticalLine.mp
      hadmission

end

end NativeEulerMellinCrossCarrierFactorization
end AnalyticEEP
end HatHull
end EEPRH
