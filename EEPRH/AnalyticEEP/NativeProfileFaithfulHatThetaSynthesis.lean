import EEPRH.AnalyticEEP.NativeFaithfulHatCylinderSynthesis
import EEPRH.AnalyticEEP.NativeContinuousThetaXiZeroSourceCarrier

/-!
# Profile-faithful Hat synthesis of the continuous theta current

The earlier finite Euler/Hat synthesis first applied the bounded Mellin
readout and only then inserted the resulting two real coordinates into the
Hat carrier.  Consequently every mean-zero analytic scale profile was lost
before the occurrence-faithful Hat refinement began.

This file performs the required dependency inversion.  A legal Hat cylinder
now carries the complete continuous CAP coefficient profile
`L²(ℝ, ContinuousThetaCAPCoefficientFiber)` as its coefficient.  Primitive
Hat refinement changes only the authenticated cylinder address.  It is an
exact isometry, has a pointwise density presentation, and never applies a
Mellin integral or any other finite-dimensional readout.

At a centered Xi zero the already constructed canonical theta profile is
inserted at the authenticated root and refined through the full Hat tower.
The resulting tower is nonzero and coherent, and it is bundled with the
independently proved bilateral source witness.  No graph admission,
critical-line statement, or RH proposition is assumed or proved here.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeProfileFaithfulHatThetaSynthesis

open MeasureTheory
open NativeEulerMellinCellwiseEmbedding
open NativeHatCylinderMeasure
open NativeContinuousThetaCAPHilbertCarrier
open NativeContinuousThetaXiZeroCanonicalCarrier
open NativeContinuousThetaXiZeroSourceCarrier
open NativeContinuousThetaXiZeroL2Mode
open NativeContinuousThetaBilateralSourcePort
open NativeContinuousThetaOffDiagonalSourcePort
open NativeCenteredThetaGaugePencil
open NativeHedenmalmThetaGaugeCandidate

noncomputable section

local instance legalPatchDecidableEq (depth : ℕ) :
    DecidableEq (hierarchySystem.LegalPatch depth) :=
  Classical.decEq _

/-! ## The profile-valued finite Hat carrier -/

/-- Every authenticated Hat cylinder carries a complete continuous theta/CAP
coefficient profile.  Unlike `MellinCAPHilbert`, the coefficient is not a
fixed discrete test state multiplied by a scalar readout. -/
abbrev ThetaProfileHatHilbert (depth : ℕ) :=
  PiLp 2
    (fun _ : hierarchySystem.LegalPatch depth.succ =>
      ContinuousThetaCAPCoefficientHilbert)

/-- One primitive PF-normalized Hat refinement.  It changes only the cylinder
address and leaves the complete analytic profile intact. -/
def thetaProfileHatRefine
    (depth : ℕ) :
    ThetaProfileHatHilbert depth →ₗ[ℂ]
      ThetaProfileHatHilbert depth.succ where
  toFun state :=
    WithLp.toLp 2 fun next =>
      (Real.sqrt
          (slotProbability
            (terminalParent
              (legalPatchSuccEquiv depth next).1.1)
            (legalPatchSuccEquiv depth next).2) : ℂ) •
        state (legalPatchSuccEquiv depth next).1
  map_add' left right := by
    apply PiLp.ext
    intro next
    simp [smul_add]
  map_smul' scalar state := by
    apply PiLp.ext
    intro next
    change
      ((Real.sqrt
          (slotProbability
            (terminalParent
              (legalPatchSuccEquiv depth next).1.1)
            (legalPatchSuccEquiv depth next).2) : ℂ) •
          (scalar • state (legalPatchSuccEquiv depth next).1)) =
        scalar •
          ((Real.sqrt
              (slotProbability
                (terminalParent
                  (legalPatchSuccEquiv depth next).1.1)
                (legalPatchSuccEquiv depth next).2) : ℂ) •
            state (legalPatchSuccEquiv depth next).1)
    module

@[simp]
theorem thetaProfileHatRefine_apply
    (depth : ℕ) (state : ThetaProfileHatHilbert depth)
    (next : hierarchySystem.LegalPatch depth.succ.succ) :
    thetaProfileHatRefine depth state next =
      (Real.sqrt
          (slotProbability
            (terminalParent
              (legalPatchSuccEquiv depth next).1.1)
            (legalPatchSuccEquiv depth next).2) : ℂ) •
        state (legalPatchSuccEquiv depth next).1 :=
  rfl

set_option maxHeartbeats 1000000 in
/-- Profile-valued Hat refinement is an isometry.  This is the same primitive
child-mass conservation law as the earlier finite carrier, now applied before
any analytic readout. -/
theorem norm_thetaProfileHatRefine
    (depth : ℕ) (state : ThetaProfileHatHilbert depth) :
    ‖thetaProfileHatRefine depth state‖ = ‖state‖ := by
  have hsquare :
      ‖thetaProfileHatRefine depth state‖ ^ 2 = ‖state‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    calc
      (∑ next : hierarchySystem.LegalPatch depth.succ.succ,
          ‖thetaProfileHatRefine depth state next‖ ^ 2) =
        ∑ address : OneStepAddress depth,
          ‖(Real.sqrt
                (slotProbability
                  (terminalParent address.1.1) address.2) : ℂ) •
              state address.1‖ ^ 2 := by
        simpa only [thetaProfileHatRefine_apply] using
          (legalPatchSuccEquiv depth).sum_comp
            (fun address : OneStepAddress depth =>
              ‖(Real.sqrt
                    (slotProbability
                      (terminalParent address.1.1) address.2) : ℂ) •
                  state address.1‖ ^ 2)
      _ =
        ∑ parent : hierarchySystem.LegalPatch depth.succ,
          ∑ slot : ChildSlot (terminalParent parent.1),
            ‖(Real.sqrt
                  (slotProbability
                    (terminalParent parent.1) slot) : ℂ) •
                state parent‖ ^ 2 := by
          rw [Fintype.sum_sigma]
      _ =
        ∑ parent : hierarchySystem.LegalPatch depth.succ,
          ‖state parent‖ ^ 2 := by
        apply Finset.sum_congr rfl
        intro parent _
        calc
          (∑ slot : ChildSlot (terminalParent parent.1),
              ‖(Real.sqrt
                    (slotProbability
                      (terminalParent parent.1) slot) : ℂ) •
                  state parent‖ ^ 2) =
            ∑ slot : ChildSlot (terminalParent parent.1),
              slotProbability
                  (terminalParent parent.1) slot *
                ‖state parent‖ ^ 2 := by
              apply Finset.sum_congr rfl
              intro slot _
              rw [norm_smul, Complex.norm_real,
                Real.norm_eq_abs,
                abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
                Real.sq_sqrt (slotProbability_pos _ _).le]
          _ =
            (∑ slot : ChildSlot (terminalParent parent.1),
                slotProbability
                  (terminalParent parent.1) slot) *
              ‖state parent‖ ^ 2 := by
                rw [Finset.sum_mul]
          _ = ‖state parent‖ ^ 2 := by
            rw [sum_slotProbability, one_mul]
  rcases (sq_eq_sq_iff_eq_or_eq_neg.mp hsquare) with h | h
  · exact h
  · nlinarith [norm_nonneg (thetaProfileHatRefine depth state),
      norm_nonneg state]

/-- Bundled primitive profile-valued refinement isometry. -/
def thetaProfileHatRefineIsometry
    (depth : ℕ) :
    ThetaProfileHatHilbert depth →ₗᵢ[ℂ]
      ThetaProfileHatHilbert depth.succ :=
  LinearIsometry.mk (thetaProfileHatRefine depth)
    (norm_thetaProfileHatRefine depth)

/-! ## Root insertion and the coherent profile tower -/

/-- Put one complete analytic CAP profile on the authenticated stationary Hat
root. -/
def thetaProfileHatRootEmbeddingLinear :
    ContinuousThetaCAPCoefficientHilbert →ₗ[ℂ]
      ThetaProfileHatHilbert 0 where
  toFun profile := PiLp.single 2 mellinCAPRootPatch profile
  map_add' left right := by
    apply PiLp.ext
    intro patch
    by_cases hpatch : patch = mellinCAPRootPatch
    · subst patch
      simp
    · simp [hpatch]
  map_smul' scalar profile := by
    apply PiLp.ext
    intro patch
    by_cases hpatch : patch = mellinCAPRootPatch
    · subst patch
      simp
    · simp [hpatch]

/-- Root insertion preserves the full `L²` profile norm. -/
def thetaProfileHatRootEmbedding :
    ContinuousThetaCAPCoefficientHilbert →ₗᵢ[ℂ]
      ThetaProfileHatHilbert 0 :=
  LinearIsometry.mk thetaProfileHatRootEmbeddingLinear
    (fun profile => by
      simpa [thetaProfileHatRootEmbeddingLinear] using
        (PiLp.norm_single 2 mellinCAPRootPatch profile))

/-- The profile-faithful Hat synthesis at any observation depth. -/
def thetaProfileHatJ :
    (depth : ℕ) →
      ContinuousThetaCAPCoefficientHilbert →ₗᵢ[ℂ]
        ThetaProfileHatHilbert depth
  | 0 => thetaProfileHatRootEmbedding
  | depth + 1 =>
      (thetaProfileHatRefineIsometry depth).comp
        (thetaProfileHatJ depth)

@[simp]
theorem norm_thetaProfileHatJ
    (depth : ℕ) (profile : ContinuousThetaCAPCoefficientHilbert) :
    ‖thetaProfileHatJ depth profile‖ = ‖profile‖ :=
  (thetaProfileHatJ depth).norm_map profile

theorem thetaProfileHatRefine_J
    (depth : ℕ) (profile : ContinuousThetaCAPCoefficientHilbert) :
    thetaProfileHatRefine depth
        (thetaProfileHatJ depth profile) =
      thetaProfileHatJ depth.succ profile :=
  rfl

/-! ## Parameter-independent coarsening into the continuous carrier -/

/-- Hilbert adjoint of the profile-faithful Hat insertion.  This is the
canonical conditional expectation from finite Hat cylinders back to the
complete analytic coefficient profile. -/
def thetaProfileHatJProjection
    (depth : ℕ) :
    ThetaProfileHatHilbert depth →L[ℂ]
      ContinuousThetaCAPCoefficientHilbert :=
  ContinuousLinearMap.adjoint
    (thetaProfileHatJ depth).toContinuousLinearMap

@[simp]
theorem thetaProfileHatJProjection_J
    (depth : ℕ)
    (profile : ContinuousThetaCAPCoefficientHilbert) :
    thetaProfileHatJProjection depth
        (thetaProfileHatJ depth profile) = profile := by
  change
    (ContinuousLinearMap.adjoint
          (thetaProfileHatJ depth).toContinuousLinearMap ∘L
        (thetaProfileHatJ depth).toContinuousLinearMap) profile = profile
  rw [(thetaProfileHatJ depth).adjoint_comp_self]
  rfl

/-- Profile coarsening is contractive. -/
theorem norm_thetaProfileHatJProjection_le
    (depth : ℕ) (state : ThetaProfileHatHilbert depth) :
    ‖thetaProfileHatJProjection depth state‖ ≤ ‖state‖ := by
  calc
    ‖thetaProfileHatJProjection depth state‖ ≤
        ‖thetaProfileHatJProjection depth‖ * ‖state‖ :=
      (thetaProfileHatJProjection depth).le_opNorm state
    _ = ‖(thetaProfileHatJ depth).toContinuousLinearMap‖ *
          ‖state‖ := by
      unfold thetaProfileHatJProjection
      rw [ContinuousLinearMap.adjoint.norm_map]
    _ ≤ 1 * ‖state‖ := by
      exact mul_le_mul_of_nonneg_right
        (thetaProfileHatJ depth).norm_toContinuousLinearMap_le
        (norm_nonneg state)
    _ = ‖state‖ := one_mul _

/-- Cross-carrier synthesis from a finite profile-valued Hat state into the
closed positive continuous CAP Hilbert space.  It is fixed before choosing a
spectral parameter: first coarsen the authenticated Hat cylinders, then use
the already proved split positive chiral embedding. -/
def thetaProfileHatToPositive
    (depth : ℕ) :
    ThetaProfileHatHilbert depth →L[ℂ]
      ContinuousThetaCAPEmbeddedPositiveHilbert :=
  continuousThetaCAPEmbeddedPositiveEquiv.toContinuousLinearMap.comp
    (thetaProfileHatJProjection depth)

/-- The cross-carrier synthesis is exact on every profile inserted by the
authenticated Hat map.  No analytic information is discarded. -/
@[simp]
theorem thetaProfileHatToPositive_J
    (depth : ℕ)
    (profile : ContinuousThetaCAPCoefficientHilbert) :
    thetaProfileHatToPositive depth
        (thetaProfileHatJ depth profile) =
      continuousThetaCAPEmbeddedPositiveEquiv profile := by
  simp [thetaProfileHatToPositive]

/-- A coherent inverse-system presentation of one complete analytic profile
on every finite Hat cylinder level. -/
structure ThetaProfileHatTower where
  state : ∀ depth : ℕ, ThetaProfileHatHilbert depth
  coherent : ∀ depth : ℕ,
    thetaProfileHatRefine depth (state depth) = state depth.succ

/-- Canonical tower generated from one complete analytic CAP profile. -/
def thetaProfileHatTowerOf
    (profile : ContinuousThetaCAPCoefficientHilbert) :
    ThetaProfileHatTower where
  state depth := thetaProfileHatJ depth profile
  coherent depth := thetaProfileHatRefine_J depth profile

/-! ## Canonical theta and its retained affine source witness -/

/-- The full canonical energy coefficient profile before any scalar readout. -/
def canonicalThetaCoefficientProfile
    (alpha : ℂ) (hzero : centeredXiEEP alpha = 0) :
    ContinuousThetaCAPCoefficientHilbert :=
  closedThetaEnergyCoefficientHilbert
    (centeredThetaModeLp alpha hzero)

/-- The canonical Xi-zero theta profile refined through authenticated Hat
cylinders without compressing its logarithmic-scale dependence. -/
def canonicalThetaProfileHatTower
    (alpha : ℂ) (hzero : centeredXiEEP alpha = 0) :
    ThetaProfileHatTower :=
  thetaProfileHatTowerOf
    (canonicalThetaCoefficientProfile alpha hzero)

/-- Reading any finite Hat level of the canonical profile tower gives the
specific canonical continuous positive theta state, not merely an unrelated
state with the same scalar Mellin integral. -/
theorem canonicalThetaProfileHatTower_toPositive
    (alpha : ℂ) (hzero : centeredXiEEP alpha = 0)
    (depth : ℕ) :
    thetaProfileHatToPositive depth
        ((canonicalThetaProfileHatTower alpha hzero).state depth) =
      canonicalClosedThetaPositiveState alpha hzero := by
  simp [canonicalThetaProfileHatTower,
    thetaProfileHatTowerOf, canonicalThetaCoefficientProfile,
    canonicalClosedThetaPositiveState]

/-- Every finite level of the profile-faithful canonical tower is nonzero. -/
theorem canonicalThetaProfileHatTower_state_ne_zero
    (alpha : ℂ) (hzero : centeredXiEEP alpha = 0)
    (depth : ℕ) :
    (canonicalThetaProfileHatTower alpha hzero).state depth ≠ 0 := by
  intro hstate
  have hnorm : ‖canonicalThetaCoefficientProfile alpha hzero‖ = 0 := by
    rw [← norm_thetaProfileHatJ depth
      (canonicalThetaCoefficientProfile alpha hzero)]
    simpa [canonicalThetaProfileHatTower,
      thetaProfileHatTowerOf] using congrArg norm hstate
  have hprofile : canonicalThetaCoefficientProfile alpha hzero = 0 :=
    norm_eq_zero.mp hnorm
  have hmode : centeredThetaModeLp alpha hzero = 0 := by
    apply closedThetaEnergyCoefficientHilbert_injective
    simpa [canonicalThetaCoefficientProfile] using hprofile
  exact centeredThetaModeLp_ne_zero alpha hzero hmode

/-- Source-aware completed data: the occurrence-faithful profile tower and
the already proved bilateral affine-source witness are retained together.
The source is not erased and is not declared to be an eigenvector equation. -/
structure CanonicalSourceAwareThetaHatTower
    (alpha : ℂ) (hzero : centeredXiEEP alpha = 0) where
  profileTower : ThetaProfileHatTower
  profileTower_eq :
    profileTower = canonicalThetaProfileHatTower alpha hzero
  sourceWitness : CanonicalClosedThetaSourceWitness alpha hzero

/-- Every centered Xi zero has a canonical source-aware, profile-faithful Hat
tower.  This theorem is constructive from the previously proved theta mode,
Hat refinement, and bilateral source gluing. -/
def canonicalSourceAwareThetaHatTower
    (alpha : ℂ) (hzero : centeredXiEEP alpha = 0) :
    CanonicalSourceAwareThetaHatTower alpha hzero where
  profileTower := canonicalThetaProfileHatTower alpha hzero
  profileTower_eq := rfl
  sourceWitness := canonicalClosedThetaSourceWitness alpha hzero

/-- The affine source port attached to the profile-faithful Hat tower closes
pointwise at a centered Xi zero.  Both oriented reservoir equations and the
return seam are included, so this is stronger than source erasure. -/
theorem canonicalSourceAwareThetaHatTower_closedBilateralPort
    (pairDerivative : ℝ) (alpha : ℂ)
    (hzero : centeredXiEEP alpha = 0) (x : ℝ) :
    coupledThetaReservoirPencilResidualJet pairDerivative alpha
        (lowerCoupledThetaSourceState alpha x)
        (lowerCoupledThetaSourceStateFirst alpha x) = 0 ∧
      coupledThetaReservoirPencilResidualJet pairDerivative alpha
        (upperCoupledThetaSourceState alpha x)
        (upperCoupledThetaSourceStateFirst alpha x) = 0 ∧
      bilateralThetaSourceReturnSeam pairDerivative alpha x = 0 :=
  closedBilateralThetaSourcePort_of_centeredXi
    pairDerivative alpha x hzero

/-- The source-aware tower's energy projection is exactly the analytic
profile transported by every finite Hat level.  This is the precise
source/profile compatibility needed before asking an operator-domain
question. -/
theorem canonicalSourceAwareThetaHatTower_profileCompatibility
    (alpha : ℂ) (hzero : centeredXiEEP alpha = 0)
    (depth : ℕ) :
    thetaProfileHatToPositive depth
        (((canonicalSourceAwareThetaHatTower alpha hzero).profileTower).state
          depth) =
      canonicalClosedThetaPositiveState alpha hzero := by
  exact canonicalThetaProfileHatTower_toPositive alpha hzero depth

end

end NativeProfileFaithfulHatThetaSynthesis
end AnalyticEEP
end HatHull
end EEPRH
