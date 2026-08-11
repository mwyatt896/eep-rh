import EEPRH.AnalyticEEP.NativeHatCAPSignedPickConnection
import EEPRH.AnalyticEEP.NativeEulerCAPMellinIncidenceReadout
import EEPRH.AnalyticEEP.NativeProfileFaithfulHatThetaSourceAwareScaleUnitary

/-!
# The full-vector Hat/CAP defect-decay boundary

The scalar compensated tail is only one coordinate of the arithmetic
Hat/CAP compatibility defect.  This module performs the corresponding
full-vector audit.

It proves four facts without a zero, critical-line, or RH premise.

1. The six relevant port classes form an explicit positive direct-sum
   carrier, and a vanishing boundary readout does not determine the complete
   vector.
2. The authenticated arithmetic theta router is occurrence-independent.
   Consequently its canonical two-sheet lift is chiral-even, not chiral-odd;
   antisymmetrizing the two occurrences removes the arithmetic source itself.
3. The complete source-aware hierarchy transport is unitary.  It therefore
   cannot strictly contract a nonzero hidden even component.
4. If a genuinely constructed, possibly cutoff-dependent routing has
   full-vector defect tending to zero, the existing signed-energy promotion
   theorem remains valid.  Thus the analytic promotion step is ready, but the
   arithmetic cancellation hypothesis is not silently inserted.

Together these statements isolate the remaining theorem precisely: one must
derive decay of the complete authenticated arithmetic defect from a new
arithmetic/CAP coupling.  Scalar tail decay, chirality by itself, and lossless
hierarchy transport do not imply that theorem.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeHatCAPFullVectorDefectDecayBoundary

open scoped lp

open Filter
open NativeCriticalStripDependency
open NativeEulerCAPCrossRoleScaleIncidence
open NativeEulerCAPAuthenticatedThetaRouter
open NativeEulerCAPMellinIncidenceReadout
open NativeEulerCAPOccurrencePorts
open NativeSpectralEulerHalfPlane
open NativeHatCAPSignedPickConnection
open NativeProfileFaithfulHatThetaSourceAwareScaleUnitary

noncomputable section

/-! ## The complete six-port defect carrier -/

/-- The port classes which must be controlled by a genuine vector defect
estimate.  The scalar outer boundary is only the final constructor. -/
inductive HatCAPDefectPort
  | parent
  | gamma
  | coarse
  | detail
  | ordering
  | boundary
  deriving DecidableEq

instance : Fintype HatCAPDefectPort where
  elems := {
    .parent, .gamma, .coarse, .detail, .ordering, .boundary
  }
  complete role := by cases role <;> simp

/-- Positive orthogonal direct sum of all six defect ports. -/
abbrev HatCAPFullVectorDefect :=
  PiLp 2 (fun _ : HatCAPDefectPort => ℂ)

/-- Assemble a complete defect vector without quotienting any port. -/
def fullVectorDefect
    (parent gamma coarse detail ordering boundary : ℂ) :
    HatCAPFullVectorDefect :=
  WithLp.toLp 2 fun role =>
    match role with
    | .parent => parent
    | .gamma => gamma
    | .coarse => coarse
    | .detail => detail
    | .ordering => ordering
    | .boundary => boundary

@[simp] theorem fullVectorDefect_parent
    (parent gamma coarse detail ordering boundary : ℂ) :
    fullVectorDefect parent gamma coarse detail ordering boundary
        .parent = parent := rfl

@[simp] theorem fullVectorDefect_gamma
    (parent gamma coarse detail ordering boundary : ℂ) :
    fullVectorDefect parent gamma coarse detail ordering boundary
        .gamma = gamma := rfl

@[simp] theorem fullVectorDefect_coarse
    (parent gamma coarse detail ordering boundary : ℂ) :
    fullVectorDefect parent gamma coarse detail ordering boundary
        .coarse = coarse := rfl

@[simp] theorem fullVectorDefect_detail
    (parent gamma coarse detail ordering boundary : ℂ) :
    fullVectorDefect parent gamma coarse detail ordering boundary
        .detail = detail := rfl

@[simp] theorem fullVectorDefect_ordering
    (parent gamma coarse detail ordering boundary : ℂ) :
    fullVectorDefect parent gamma coarse detail ordering boundary
        .ordering = ordering := rfl

@[simp] theorem fullVectorDefect_boundary
    (parent gamma coarse detail ordering boundary : ℂ) :
    fullVectorDefect parent gamma coarse detail ordering boundary
        .boundary = boundary := rfl

/-- The already-controlled scalar outer-tail readout. -/
def scalarBoundaryReadout
    (defect : HatCAPFullVectorDefect) : ℂ :=
  defect .boundary

/-- A unit detail eddy invisible to the scalar boundary readout. -/
def hiddenDetailDefect : HatCAPFullVectorDefect :=
  fullVectorDefect 0 0 0 1 0 0

@[simp] theorem scalarBoundaryReadout_hiddenDetailDefect :
    scalarBoundaryReadout hiddenDetailDefect = 0 := rfl

/-- The invisible detail eddy is nevertheless a nonzero complete state. -/
theorem hiddenDetailDefect_ne_zero :
    hiddenDetailDefect ≠ 0 := by
  intro hzero
  have hcoordinate := congrArg (fun state : HatCAPFullVectorDefect =>
    state HatCAPDefectPort.detail) hzero
  norm_num [hiddenDetailDefect, fullVectorDefect] at hcoordinate

/-- The invisible detail eddy carries strictly positive full-vector norm. -/
theorem hiddenDetailDefect_norm_pos :
    0 < ‖hiddenDetailDefect‖ :=
  norm_pos_iff.mpr hiddenDetailDefect_ne_zero

/-- Therefore scalar tail equality cannot, on its own, prove equality of the
complete vector defect. -/
theorem scalarBoundaryReadout_not_injective :
    ¬ Function.Injective scalarBoundaryReadout := by
  intro hinjective
  have hzero : hiddenDetailDefect = 0 :=
    hinjective (by
      change (0 : ℂ) = 0
      rfl)
  exact hiddenDetailDefect_ne_zero hzero

/-! ## What authenticated occurrence symmetry actually does -/

/-- Two authenticated occurrences of the same arithmetic role, retained as
the two candidate chiral sheets. -/
def arithmeticOccurrencePair
    (cutoff : ℕ) (point : SpectralPoint) (level : ℤ)
    (role : CrossRoleScalePort) (left right : CAPOccurrence) :
    PhaseScalar × PhaseScalar :=
  (authenticatedThetaCAPRouter cutoff point level (role, left),
    authenticatedThetaCAPRouter cutoff point level (role, right))

/-- Exchange the two candidate chiral sheets. -/
def swapArithmeticOccurrences
    (pair : PhaseScalar × PhaseScalar) : PhaseScalar × PhaseScalar :=
  (pair.2, pair.1)

/-- The primitive router is diagonal across authenticated occurrences. -/
theorem arithmeticOccurrencePair_eq_diagonal
    (cutoff : ℕ) (point : SpectralPoint) (level : ℤ)
    (role : CrossRoleScalePort) (left right : CAPOccurrence) :
    arithmeticOccurrencePair cutoff point level role left right =
      (authenticatedThetaCAPRouter cutoff point level (role, left),
        authenticatedThetaCAPRouter cutoff point level (role, left)) := by
  apply Prod.ext
  · rfl
  · exact authenticatedThetaCAPRouter_occurrence_independent
      cutoff point level role right left

/-- Hence the authenticated arithmetic source is chiral-even. -/
theorem swapArithmeticOccurrences_pair
    (cutoff : ℕ) (point : SpectralPoint) (level : ℤ)
    (role : CrossRoleScalePort) (left right : CAPOccurrence) :
    swapArithmeticOccurrences
        (arithmeticOccurrencePair cutoff point level role left right) =
      arithmeticOccurrencePair cutoff point level role left right := by
  rw [arithmeticOccurrencePair_eq_diagonal]
  rfl

/-- Its antisymmetric occurrence component vanishes identically.  Thus a
naive chiral subtraction cancels the source rather than selectively removing
an expanding arithmetic remainder. -/
theorem arithmeticOccurrenceOddComponent_eq_zero
    (cutoff : ℕ) (point : SpectralPoint) (level : ℤ)
    (role : CrossRoleScalePort) (left right : CAPOccurrence) :
    (arithmeticOccurrencePair cutoff point level role left right).1 -
        (arithmeticOccurrencePair cutoff point level role left right).2 = 0 := by
  change
    authenticatedThetaCAPRouter cutoff point level (role, left) -
      authenticatedThetaCAPRouter cutoff point level (role, right) = 0
  rw [authenticatedThetaCAPRouter_occurrence_independent
    cutoff point level role left right]
  simp

/-! ## Lossless transport is not strict decay -/

/-- A linear isometry cannot be a strict contraction on a nonzero vector. -/
theorem linearIsometryEquiv_not_strictly_contract_nonzero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (unitary : E ≃ₗᵢ[ℂ] E) {state : E} (hstate : state ≠ 0)
    {q : ℝ} (hq : q < 1) :
    ¬ ‖unitary state‖ ≤ q * ‖state‖ := by
  intro hcontract
  rw [unitary.norm_map] at hcontract
  have hnorm : 0 < ‖state‖ := norm_pos_iff.mpr hstate
  nlinarith

/-- In particular, the complete source-aware Hat hierarchy unitary does not
strictly damp a nonzero full multichannel state. -/
theorem thetaSourceAwareScaleUnitary_not_strictly_contract_nonzero
    {state : ThetaSourceAwareTwoSidedScaleHilbert}
    (hstate : state ≠ 0) {q : ℝ} (hq : q < 1) :
    ¬ ‖thetaSourceAwareScaleUnitary state‖ ≤ q * ‖state‖ :=
  linearIsometryEquiv_not_strictly_contract_nonzero
    thetaSourceAwareScaleUnitary hstate hq

/-- The exact outcome of the proposed primitive cancellation mechanism:
authenticated occurrence chirality removes no selective arithmetic remainder,
while lossless hierarchy transport supplies no strict decay. -/
theorem authenticatedChirality_and_losslessTransport_boundary
    (cutoff : ℕ) (point : SpectralPoint) (level : ℤ)
    (role : CrossRoleScalePort) (left right : CAPOccurrence)
    {state : ThetaSourceAwareTwoSidedScaleHilbert}
    (hstate : state ≠ 0) {q : ℝ} (hq : q < 1) :
    (arithmeticOccurrencePair cutoff point level role left right).1 -
          (arithmeticOccurrencePair cutoff point level role left right).2 = 0 ∧
      ¬ ‖thetaSourceAwareScaleUnitary state‖ ≤ q * ‖state‖ :=
  ⟨arithmeticOccurrenceOddComponent_eq_zero
      cutoff point level role left right,
    thetaSourceAwareScaleUnitary_not_strictly_contract_nonzero
      hstate hq⟩

/-! ## Completion with a cutoff-dependent genuine routing -/

variable
    {Eplus Eminus : Type*}
    [NormedAddCommGroup Eplus] [NormedSpace ℂ Eplus]
    [NormedAddCommGroup Eminus] [NormedSpace ℂ Eminus]

/-- The signed-energy completion theorem remains valid when the independently
constructed contraction varies with the cutoff.  This is the form needed for
the proposed diagonal `J(L)` argument. -/
theorem signedFeatureEnergy_limit_nonnegative_of_varying_defect_tendsto_zero
    (routing : ℕ → ContractiveRouting Eplus Eminus)
    (positive : ℕ → Eplus)
    (negative : ℕ → Eminus)
    (bound limitEnergy : ℝ)
    (hbound : ∀ index, ‖positive index‖ ≤ bound)
    (hdefect :
      Tendsto
        (fun index =>
          ‖compatibilityDefect (routing index)
            (positive index) (negative index)‖)
        atTop (nhds 0))
    (henergy :
      Tendsto
        (fun index =>
          signedFeatureEnergy (positive index) (negative index))
        atTop (nhds limitEnergy)) :
    0 ≤ limitEnergy := by
  let defectNorm : ℕ → ℝ := fun index =>
    ‖compatibilityDefect (routing index)
      (positive index) (negative index)‖
  let lowerError : ℕ → ℝ := fun index =>
    -(2 * bound * defectNorm index + defectNorm index ^ 2)
  have herror : Tendsto lowerError atTop (nhds 0) := by
    have hcontinuous :
        ContinuousAt (fun value : ℝ =>
          -(2 * bound * value + value ^ 2)) 0 := by
      fun_prop
    change Tendsto
      ((fun value : ℝ => -(2 * bound * value + value ^ 2)) ∘
        defectNorm) atTop (nhds 0)
    simpa [defectNorm, Function.comp_apply] using
      hcontinuous.tendsto.comp hdefect
  have hlower : ∀ index,
      lowerError index ≤
        signedFeatureEnergy (positive index) (negative index) := by
    intro index
    have hfinite := signedFeatureEnergy_lower_bound
      (routing index) (positive index) (negative index)
    have hdefectNonneg : 0 ≤ defectNorm index := norm_nonneg _
    have hcoefficient :
        2 * ‖positive index‖ * defectNorm index + defectNorm index ^ 2 ≤
          2 * bound * defectNorm index + defectNorm index ^ 2 := by
      nlinarith [hbound index]
    dsimp [lowerError]
    exact le_trans (neg_le_neg hcoefficient) (by
      simpa [defectNorm] using hfinite)
  exact le_of_tendsto_of_tendsto herror henergy
    (Filter.Eventually.of_forall hlower)

end

end NativeHatCAPFullVectorDefectDecayBoundary
end AnalyticEEP
end HatHull
end EEPRH
