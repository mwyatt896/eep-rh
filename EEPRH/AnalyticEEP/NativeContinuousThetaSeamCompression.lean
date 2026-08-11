import EEPRH.AnalyticEEP.NativeContinuousThetaSourceCouplingLift

/-!
# Canonical compression to the closed bilateral CAP seam

At a centered Xi zero the lower and upper CAP coefficient channels agree.
The raw companion substitution does not preserve that diagonal subspace;
requiring it to do so is the assembly error isolated in
`NativeContinuousThetaSourceCouplingLift`.

The correct closed-system operation is the positive-metric compression of
the companion to the diagonal seam.  Chirality makes the diagonal and
anti-diagonal CAP polarizations orthogonal, so this compression is canonical.
On the closed diagonal it acts by the real scalar `3 / 2`.  The primitive
theta-source connection acts identically in both channels and therefore
preserves the same seam exactly.

This file proves those finite-fibre facts without a zero, spectral parameter,
critical-line, passivity, admission, or RH premise.  A Xi zero is needed only
later to prove that the explicit bilateral theta state belongs to the seam.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeContinuousThetaSeamCompression

open NativeChiralCAPFiberHilbertLift
open NativeContinuousThetaCAPHilbertCarrier
open NativeContinuousThetaSourceCouplingLift
open NativeContinuousThetaBilateralSourcePort
open NativeBilateralThetaCAPSeam
open NativeContinuousThetaOffDiagonalSourcePort
open NativeHedenmalmThetaGaugeCandidate
open NativeGlobalOrientedCAPPencil
open NativeCenteredThetaGaugePencil

noncomputable section

/-- Embed one three-role port as equal lower and upper CAP channels. -/
def closedCAPSeamEmbedding :
    ContinuousThetaRoleFiber →ₗ[ℂ]
      ContinuousThetaCAPCoefficientFiber where
  toFun := fun state => WithLp.toLp 2 ![state, state]
  map_add' := by
    intro left right
    apply PiLp.ext
    intro index
    fin_cases index <;> simp
  map_smul' := by
    intro scalar state
    apply PiLp.ext
    intro index
    fin_cases index <;> simp

/-- Orthogonal projection onto the equal-channel seam.  In the chiral
positive metric, diagonal and anti-diagonal polarizations are orthogonal, so
the ordinary average is also the positive-CAP orthogonal projection. -/
def closedCAPSeamProjection :
    ContinuousThetaCAPCoefficientFiber →ₗ[ℂ]
      ContinuousThetaCAPCoefficientFiber where
  toFun := fun state =>
    let average := (2 : ℂ)⁻¹ •
      (WithLp.ofLp state 0 + WithLp.ofLp state 1)
    WithLp.toLp 2 ![average, average]
  map_add' := by
    intro left right
    apply PiLp.ext
    intro index
    fin_cases index <;> simp <;> module
  map_smul' := by
    intro scalar state
    apply PiLp.ext
    intro index
    fin_cases index <;> simp <;> module

@[simp] theorem closedCAPSeamEmbedding_apply_zero
    (state : ContinuousThetaRoleFiber) :
    WithLp.ofLp (closedCAPSeamEmbedding state) 0 = state := by
  rfl

@[simp] theorem closedCAPSeamEmbedding_apply_one
    (state : ContinuousThetaRoleFiber) :
    WithLp.ofLp (closedCAPSeamEmbedding state) 1 = state := by
  rfl

/-- The closed-seam embedding is faithful: either CAP channel recovers the
underlying three-role port. -/
theorem closedCAPSeamEmbedding_injective :
    Function.Injective closedCAPSeamEmbedding := by
  intro left right heq
  have hcoordinate := congrArg
    (fun state : ContinuousThetaCAPCoefficientFiber => WithLp.ofLp state 0)
    heq
  simpa using hcoordinate

/-- The seam projection fixes every closed diagonal state. -/
@[simp] theorem closedCAPSeamProjection_embedding
    (state : ContinuousThetaRoleFiber) :
    closedCAPSeamProjection (closedCAPSeamEmbedding state) =
      closedCAPSeamEmbedding state := by
  apply PiLp.ext
  intro index
  fin_cases index <;>
    simp [closedCAPSeamProjection, closedCAPSeamEmbedding] <;>
    module

/-- The seam projection is idempotent. -/
@[simp] theorem closedCAPSeamProjection_idempotent
    (state : ContinuousThetaCAPCoefficientFiber) :
    closedCAPSeamProjection (closedCAPSeamProjection state) =
      closedCAPSeamProjection state := by
  apply PiLp.ext
  intro index
  fin_cases index <;>
    simp [closedCAPSeamProjection] <;>
    module

/-- The averaging projection is self-adjoint in the positive chiral CAP
metric, so it is the genuine orthogonal seam projection rather than an
arbitrary coordinate average. -/
theorem closedCAPSeamProjection_symmetric
    (left right : ContinuousThetaCAPCoefficientFiber) :
    inner ℂ
        (capFiberPositiveEmbedding ContinuousThetaRoleFiber
          (closedCAPSeamProjection left))
        (capFiberPositiveEmbedding ContinuousThetaRoleFiber right) =
      inner ℂ
        (capFiberPositiveEmbedding ContinuousThetaRoleFiber left)
        (capFiberPositiveEmbedding ContinuousThetaRoleFiber
          (closedCAPSeamProjection right)) := by
  have hstarTwo : starRingEnd ℂ (2 : ℂ) = 2 := by
    apply Complex.ext <;> norm_num
  simp [closedCAPSeamProjection, capFiberPositiveEmbedding,
    PiLp.inner_apply, Fin.sum_univ_four,
    inner_add_left, inner_add_right,
    inner_smul_left, inner_smul_right, hstarTwo]
  simp only [Fin.sum_univ_three]
  ring

/-- The discarded open-return polarization is orthogonal to every closed
seam state. -/
theorem closedCAPSeamProjection_residual_orthogonal
    (state : ContinuousThetaCAPCoefficientFiber)
    (seam : ContinuousThetaRoleFiber) :
    inner ℂ
        (capFiberPositiveEmbedding ContinuousThetaRoleFiber
          (state - closedCAPSeamProjection state))
        (capFiberPositiveEmbedding ContinuousThetaRoleFiber
          (closedCAPSeamEmbedding seam)) = 0 := by
  rw [map_sub, inner_sub_left,
    closedCAPSeamProjection_symmetric]
  rw [closedCAPSeamProjection_embedding]
  simp

/-- Compression of the authenticated CAP companion to the closed seam. -/
def closedCAPSeamCompanion :
    ContinuousThetaCAPCoefficientFiber →ₗ[ℂ]
      ContinuousThetaCAPCoefficientFiber :=
  closedCAPSeamProjection.comp
    (capFiberCompanionSubstitution ContinuousThetaRoleFiber)

/-- The compressed companion acts on a closed seam by the real geometric
shift `3 / 2`.  This is the part of the CAP companion that remains after the
open anti-diagonal return has been removed by seam closure. -/
theorem closedCAPSeamCompanion_on_embedding
    (state : ContinuousThetaRoleFiber) :
    closedCAPSeamCompanion (closedCAPSeamEmbedding state) =
      closedCAPSeamEmbedding ((3 / 2 : ℂ) • state) := by
  apply PiLp.ext
  intro index
  fin_cases index <;>
    simp [closedCAPSeamCompanion, closedCAPSeamProjection,
      closedCAPSeamEmbedding, capFiberCompanionSubstitution] <;>
    module

/-- The primitive theta-source connection preserves the closed seam because
the same authenticated local connection is used in both chiral channels. -/
theorem thetaSourceConnection_preserves_closedCAPSeam
    (pairDerivative : ℝ) (state : ContinuousThetaRoleFiber) :
    thetaSourceConnectionCoefficientFiber pairDerivative
        (closedCAPSeamEmbedding state) =
      closedCAPSeamEmbedding
        (thetaSourceConnectionRoleFiber pairDerivative state) := by
  apply PiLp.ext
  intro index
  fin_cases index <;>
    rfl

/-- The finite closed-seam generator is the compressed CAP companion plus
the source connection. -/
def closedCAPSeamSourceGenerator
    (pairDerivative : ℝ) :
    ContinuousThetaCAPCoefficientFiber →ₗ[ℂ]
      ContinuousThetaCAPCoefficientFiber :=
  closedCAPSeamCompanion +
    closedCAPSeamProjection.comp
      (thetaSourceConnectionCoefficientFiber pairDerivative)

/-- Exact action of the closed generator on one diagonal three-role port. -/
theorem closedCAPSeamSourceGenerator_on_embedding
    (pairDerivative : ℝ) (state : ContinuousThetaRoleFiber) :
    closedCAPSeamSourceGenerator pairDerivative
        (closedCAPSeamEmbedding state) =
      closedCAPSeamEmbedding
        (thetaSourceConnectionRoleFiber pairDerivative state +
          (3 / 2 : ℂ) • state) := by
  rw [show closedCAPSeamSourceGenerator pairDerivative
        (closedCAPSeamEmbedding state) =
      closedCAPSeamCompanion (closedCAPSeamEmbedding state) +
        closedCAPSeamProjection
          (thetaSourceConnectionCoefficientFiber pairDerivative
            (closedCAPSeamEmbedding state)) by
      rfl,
    closedCAPSeamCompanion_on_embedding,
    thetaSourceConnection_preserves_closedCAPSeam,
    closedCAPSeamProjection_embedding]
  apply PiLp.ext
  intro index
  fin_cases index <;>
    simp [closedCAPSeamEmbedding] <;>
    module

/-- The closed finite-fibre generator is symmetric on the seam in the
positive chiral CAP metric. -/
theorem closedCAPSeamSourceGenerator_symmetric_on_embedding
    (pairDerivative : ℝ)
    (left right : ContinuousThetaRoleFiber) :
    inner ℂ
        (capFiberPositiveEmbedding ContinuousThetaRoleFiber
          (closedCAPSeamSourceGenerator pairDerivative
            (closedCAPSeamEmbedding left)))
        (capFiberPositiveEmbedding ContinuousThetaRoleFiber
          (closedCAPSeamEmbedding right)) =
      inner ℂ
        (capFiberPositiveEmbedding ContinuousThetaRoleFiber
          (closedCAPSeamEmbedding left))
        (capFiberPositiveEmbedding ContinuousThetaRoleFiber
          (closedCAPSeamSourceGenerator pairDerivative
            (closedCAPSeamEmbedding right))) := by
  rw [closedCAPSeamSourceGenerator_on_embedding,
    closedCAPSeamSourceGenerator_on_embedding]
  let scale : ContinuousThetaRoleFiber →ₗ[ℂ]
      ContinuousThetaRoleFiber :=
    thetaSourceConnectionRoleFiber pairDerivative +
      (3 / 2 : ℂ) • LinearMap.id
  have hscale : IsSymmetricScaleOperator ContinuousThetaRoleFiber scale := by
    intro first second
    have hsource :=
      thetaSourceConnectionRoleFiber_symmetric
        pairDerivative first second
    have hstarThree : starRingEnd ℂ (3 : ℂ) = 3 := by
      apply Complex.ext <;> norm_num
    have hstarTwo : starRingEnd ℂ (2 : ℂ) = 2 := by
      apply Complex.ext <;> norm_num
    simp [scale, inner_add_left, inner_add_right,
      inner_smul_left, inner_smul_right, hstarThree, hstarTwo]
    rw [hsource]
  have h :=
    capFiberPositiveScaleGenerator_symmetric ContinuousThetaRoleFiber
      scale hscale (closedCAPSeamEmbedding left)
        (closedCAPSeamEmbedding right)
  simpa [capFiberPositiveScaleGenerator, capFiberDiagonalScale,
    closedCAPSeamEmbedding, scale] using h

/-! ## The explicit bilateral theta state enters the compressed seam -/

/-- Coordinate-preserving realization of the record-valued local source
state in the actual three-role Hilbert fibre. -/
def coupledThetaSourceStateRoleFiber
    (state : CoupledThetaSourceState) : ContinuousThetaRoleFiber :=
  WithLp.toLp 2 ![state.visible, state.source, state.reservoir]

@[simp] theorem coupledThetaSourceStateRoleFiber_apply_zero
    (state : CoupledThetaSourceState) :
    WithLp.ofLp (coupledThetaSourceStateRoleFiber state) 0 =
      state.visible := by
  rfl

@[simp] theorem coupledThetaSourceStateRoleFiber_apply_one
    (state : CoupledThetaSourceState) :
    WithLp.ofLp (coupledThetaSourceStateRoleFiber state) 1 =
      state.source := by
  rfl

@[simp] theorem coupledThetaSourceStateRoleFiber_apply_two
    (state : CoupledThetaSourceState) :
    WithLp.ofLp (coupledThetaSourceStateRoleFiber state) 2 =
      state.reservoir := by
  rfl

/-- Lower and upper theta source ports as the two CAP coefficient channels. -/
def bilateralThetaSourceCoefficientState
    (alpha : ℂ) (x : ℝ) : ContinuousThetaCAPCoefficientFiber :=
  WithLp.toLp 2 ![
    coupledThetaSourceStateRoleFiber
      (lowerCoupledThetaSourceState alpha x),
    coupledThetaSourceStateRoleFiber
      (upperCoupledThetaSourceState alpha x)
  ]

@[simp] theorem bilateralThetaSourceCoefficientState_apply_zero
    (alpha : ℂ) (x : ℝ) :
    WithLp.ofLp (bilateralThetaSourceCoefficientState alpha x) 0 =
      coupledThetaSourceStateRoleFiber
        (lowerCoupledThetaSourceState alpha x) := by
  rfl

@[simp] theorem bilateralThetaSourceCoefficientState_apply_one
    (alpha : ℂ) (x : ℝ) :
    WithLp.ofLp (bilateralThetaSourceCoefficientState alpha x) 1 =
      coupledThetaSourceStateRoleFiber
        (upperCoupledThetaSourceState alpha x) := by
  rfl

/-- Coordinatewise closedness of a two-channel CAP coefficient state.  This
form is intentionally lighter than forcing Lean to normalize a nested
`PiLp` equality. -/
def IsClosedCAPSeamState
    (state : ContinuousThetaCAPCoefficientFiber) : Prop :=
  ∀ role : Fin 3,
    WithLp.ofLp (WithLp.ofLp state 0) role =
      WithLp.ofLp (WithLp.ofLp state 1) role

/-- Equality of the lower and upper theta amplitudes closes all three source
roles: visible, arithmetic source, and reservoir. -/
theorem bilateralThetaSourceCoefficientState_isClosed_of_glue
    (alpha : ℂ) (x : ℝ)
    (hglue : centeredThetaMode alpha x = centeredThetaUpperMode alpha x) :
    IsClosedCAPSeamState (bilateralThetaSourceCoefficientState alpha x) := by
  unfold IsClosedCAPSeamState
  intro role
  fin_cases role
  · change (lowerCoupledThetaSourceState alpha x).visible =
        (upperCoupledThetaSourceState alpha x).visible
    exact hglue
  · change (lowerCoupledThetaSourceState alpha x).source =
        (upperCoupledThetaSourceState alpha x).source
    rfl
  · change (lowerCoupledThetaSourceState alpha x).reservoir =
        (upperCoupledThetaSourceState alpha x).reservoir
    exact hglue

/-- At a centered Xi zero, the explicit bilateral theta source state is
coordinatewise closed on the diagonal CAP seam. -/
theorem bilateralThetaSourceCoefficientState_isClosed_of_centeredXi
    (alpha : ℂ) (x : ℝ)
    (hzero : centeredXiEEP alpha = 0) :
    IsClosedCAPSeamState (bilateralThetaSourceCoefficientState alpha x) := by
  have hseam : bilateralThetaSourceReturnSeam 0 alpha x = 0 :=
    bilateralThetaSourceReturnSeam_eq_zero_of_centeredXi
      0 alpha x hzero
  have hglue :
      centeredThetaMode alpha x = centeredThetaUpperMode alpha x :=
    (bilateralThetaSourceReturnSeam_eq_zero_iff 0 alpha x).mp hseam
  exact bilateralThetaSourceCoefficientState_isClosed_of_glue
    alpha x hglue

/-! ## The compressed centered pencil and its real CAP shift -/

/-- Positive gauge from one closed three-role port into the four-channel
chiral CAP carrier. -/
def closedCAPSeamGauge :
    ContinuousThetaRoleFiber →ₗ[ℂ]
      ContinuousThetaCAPPositiveFiber :=
  (capFiberPositiveEmbedding ContinuousThetaRoleFiber).comp
    closedCAPSeamEmbedding

/-- A three-role scale generator lifted to the closed CAP seam together with
the exactly derived real companion shift `3 / 2`. -/
def closedCAPSeamGaugedGenerator
    (scale : ContinuousThetaRoleFiber →ₗ[ℂ]
      ContinuousThetaRoleFiber) :
    ContinuousThetaRoleFiber →ₗ[ℂ]
      ContinuousThetaCAPPositiveFiber :=
  (capFiberPositiveEmbedding ContinuousThetaRoleFiber).comp
    (closedCAPSeamEmbedding.comp
      (scale + (3 / 2 : ℂ) • LinearMap.id))

/-- The closed-seam gauge rescales the role-fibre inner product by the
positive real constant `10`.  This direct formula avoids treating the
four-channel positive lift as an opaque coordinate change. -/
theorem closedCAPSeamGauge_inner
    (left right : ContinuousThetaRoleFiber) :
    inner ℂ (closedCAPSeamGauge left) (closedCAPSeamGauge right) =
      (10 : ℂ) * inner ℂ left right := by
  simp [closedCAPSeamGauge, closedCAPSeamEmbedding,
    capFiberPositiveEmbedding, PiLp.inner_apply,
    Fin.sum_univ_four, inner_add_left, inner_add_right,
    inner_smul_left, inner_smul_right]
  simp only [Fin.sum_univ_three]
  ring

/-- Symmetry of the role generator is preserved by closed-seam compression.
The CAP contribution is a real shift and hence introduces no imaginary
spectral component. -/
theorem closedCAPSeamGaugedGenerator_symmetric
    (scale : ContinuousThetaRoleFiber →ₗ[ℂ]
      ContinuousThetaRoleFiber)
    (hscale : IsSymmetricScaleOperator ContinuousThetaRoleFiber scale) :
    IsSymmetricCenteredPencil closedCAPSeamGauge
      (closedCAPSeamGaugedGenerator scale) := by
  intro left right
  let shifted : ContinuousThetaRoleFiber →ₗ[ℂ]
      ContinuousThetaRoleFiber :=
    scale + (3 / 2 : ℂ) • LinearMap.id
  have hstarThree : starRingEnd ℂ (3 : ℂ) = 3 := by
    apply Complex.ext <;> norm_num
  have hstarTwo : starRingEnd ℂ (2 : ℂ) = 2 := by
    apply Complex.ext <;> norm_num
  have hshifted : IsSymmetricScaleOperator ContinuousThetaRoleFiber shifted := by
    intro first second
    have h := hscale first second
    simp [shifted, inner_add_left, inner_add_right,
      inner_smul_left, inner_smul_right, hstarThree, hstarTwo]
    rw [h]
  change inner ℂ (closedCAPSeamGauge (shifted left))
      (closedCAPSeamGauge right) =
    inner ℂ (closedCAPSeamGauge left)
      (closedCAPSeamGauge (shifted right))
  rw [closedCAPSeamGauge_inner, closedCAPSeamGauge_inner]
  rw [hshifted left right]

/-- A role mode for parameter `alpha` becomes a closed-seam CAP mode for the
real-shifted parameter `alpha - 3/2`. -/
theorem closedCAPSeam_mode_of_role_mode
    (scale : ContinuousThetaRoleFiber →ₗ[ℂ]
      ContinuousThetaRoleFiber)
    (alpha : ℂ) (mode : ContinuousThetaRoleFiber)
    (hmode : scale mode + alpha • mode = 0) :
    IsCenteredPencilMode closedCAPSeamGauge
      (closedCAPSeamGaugedGenerator scale)
      (alpha - (3 / 2 : ℂ)) mode := by
  unfold IsCenteredPencilMode
  change closedCAPSeamGauge
      (scale mode + (3 / 2 : ℂ) • mode) +
      (alpha - (3 / 2 : ℂ)) • closedCAPSeamGauge mode = 0
  rw [← closedCAPSeamGauge.map_smul,
    ← closedCAPSeamGauge.map_add]
  have hinterior :
      scale mode + (3 / 2 : ℂ) • mode +
          (alpha - (3 / 2 : ℂ)) • mode = 0 := by
    calc
      scale mode + (3 / 2 : ℂ) • mode +
          (alpha - (3 / 2 : ℂ)) • mode =
          scale mode + alpha • mode := by module
      _ = 0 := hmode
  rw [hinterior, map_zero]

/-- The real CAP shift does not change the imaginary part of the centered
spectral parameter. -/
@[simp] theorem closedCAP_realShift_im (alpha : ℂ) :
    (alpha - (3 / 2 : ℂ)).im = alpha.im := by
  norm_num

/-- Consequently, any nonzero symmetric closed-seam mode still forces the
unshifted centered parameter to be real. -/
theorem roleParameter_im_eq_zero_of_closedCAPSeam_mode
    (scale : ContinuousThetaRoleFiber →ₗ[ℂ]
      ContinuousThetaRoleFiber)
    (hscale : IsSymmetricScaleOperator ContinuousThetaRoleFiber scale)
    (alpha : ℂ) (mode : ContinuousThetaRoleFiber)
    (hmode : scale mode + alpha • mode = 0)
    (hmodeNe : mode ≠ 0) :
    alpha.im = 0 := by
  have hvisible : closedCAPSeamGauge mode ≠ 0 := by
    intro hzero
    have hpositive :
        capFiberPositiveEmbedding ContinuousThetaRoleFiber
            (closedCAPSeamEmbedding mode) =
          capFiberPositiveEmbedding ContinuousThetaRoleFiber 0 := by
      simpa [closedCAPSeamGauge] using hzero
    have hembed :
        closedCAPSeamEmbedding mode = closedCAPSeamEmbedding 0 := by
      exact capFiberPositiveEmbedding_injective ContinuousThetaRoleFiber
        hpositive
    exact hmodeNe (closedCAPSeamEmbedding_injective hembed)
  have him := spectralParameter_im_eq_zero_of_symmetric_mode
    (closedCAPSeamGaugedGenerator_symmetric scale hscale)
    (closedCAPSeam_mode_of_role_mode scale alpha mode hmode)
    hvisible
  simpa using him

end

end NativeContinuousThetaSeamCompression
end AnalyticEEP
end HatHull
end EEPRH
