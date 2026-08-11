import EEPRH.AnalyticEEP.NativeContinuousThetaCAPEssentialSelfAdjoint
import EEPRH.AnalyticEEP.NativeContinuousThetaBilateralSourcePort
import EEPRH.AnalyticEEP.NativeContinuousThetaGraphDomain
import EEPRH.AnalyticEEP.NativeGlobalOrientedCAPPencil

/-!
# Finite-fibre lift and assembly boundary for the continuous theta source port

The primitive three-role theta source connection was originally expressed on
the record `CoupledThetaSourceState`.  The completed continuous CAP Hilbert
carrier instead uses `PiLp` fibres.  This file supplies the exact linear
finite-fibre lift and proves that it is Hermitian in the positive CAP metric.

It also performs the first full-operator assembly test.  A centered Xi zero
closes the bilateral source-return seam, but it makes the two CAP coefficient
channels diagonal.  The already authenticated CAP companion substitution
does not preserve a nonzero diagonal vector as a pencil mode.  Thus the
source port cannot simply be added to the Wave-55 operator while leaving the
CAP companion term untouched.  The eventual closed realization must glue the
source return and the CAP companion boundary in one operator relation (or
derive an authenticated cross-channel compensator); it may not assert that
the bare diagonal profile is an eigenvector of the unmodified companion.

No critical-line, passivity, admission, or RH premise is used in the lift or
the obstruction.  A centered Xi zero is used only in the final seam-closing
statement.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeContinuousThetaSourceCouplingLift

open NativeBilateralThetaCAPSeam
open NativeContinuousThetaBilateralSourcePort
open NativeContinuousThetaCAPHilbertCarrier
open NativeContinuousThetaGraphDomain
open NativeHedenmalmThetaGaugeCandidate
open NativeContinuousThetaOffDiagonalSourcePort
open NativeChiralCAPFiberHilbertLift
open NativeChiralCAPPositiveMetric
open NativeGlobalOrientedCAPPencil

noncomputable section

/-! ## The exact three-role linear fibre map -/

/-- The primitive source connection on the actual `Fin 3` Hilbert fibre.
Coordinates are visible, source, and reservoir, in that order. -/
def thetaSourceConnectionRoleFiber
    (pairDerivative : ℝ) :
    ContinuousThetaRoleFiber →ₗ[ℂ] ContinuousThetaRoleFiber where
  toFun := fun state =>
    WithLp.toLp 2 ![
      Complex.I * ((pairDerivative : ℂ) / 2) * WithLp.ofLp state 2,
      -Complex.I * WithLp.ofLp state 2,
      -Complex.I * ((pairDerivative : ℂ) / 2) * WithLp.ofLp state 0 +
        Complex.I * WithLp.ofLp state 1
    ]
  map_add' := by
    intro left right
    apply PiLp.ext
    intro index
    fin_cases index
    · change
        Complex.I * ((pairDerivative : ℂ) / 2) *
            (WithLp.ofLp left 2 + WithLp.ofLp right 2) =
          Complex.I * ((pairDerivative : ℂ) / 2) * WithLp.ofLp left 2 +
            Complex.I * ((pairDerivative : ℂ) / 2) * WithLp.ofLp right 2
      ring
    · change
        -Complex.I * (WithLp.ofLp left 2 + WithLp.ofLp right 2) =
          -Complex.I * WithLp.ofLp left 2 +
            -Complex.I * WithLp.ofLp right 2
      ring
    · change
        -Complex.I * ((pairDerivative : ℂ) / 2) *
              (WithLp.ofLp left 0 + WithLp.ofLp right 0) +
            Complex.I * (WithLp.ofLp left 1 + WithLp.ofLp right 1) =
          (-Complex.I * ((pairDerivative : ℂ) / 2) * WithLp.ofLp left 0 +
              Complex.I * WithLp.ofLp left 1) +
            (-Complex.I * ((pairDerivative : ℂ) / 2) * WithLp.ofLp right 0 +
              Complex.I * WithLp.ofLp right 1)
      ring
  map_smul' := by
    intro scalar state
    apply PiLp.ext
    intro index
    fin_cases index
    · change
        Complex.I * ((pairDerivative : ℂ) / 2) *
            (scalar * WithLp.ofLp state 2) =
          scalar *
            (Complex.I * ((pairDerivative : ℂ) / 2) * WithLp.ofLp state 2)
      ring
    · change
        -Complex.I * (scalar * WithLp.ofLp state 2) =
          scalar * (-Complex.I * WithLp.ofLp state 2)
      ring
    · change
        -Complex.I * ((pairDerivative : ℂ) / 2) *
              (scalar * WithLp.ofLp state 0) +
            Complex.I * (scalar * WithLp.ofLp state 1) =
          scalar *
            (-Complex.I * ((pairDerivative : ℂ) / 2) * WithLp.ofLp state 0 +
              Complex.I * WithLp.ofLp state 1)
      ring

@[simp] theorem thetaSourceConnectionRoleFiber_apply_zero
    (pairDerivative : ℝ) (state : ContinuousThetaRoleFiber) :
    WithLp.ofLp (thetaSourceConnectionRoleFiber pairDerivative state) 0 =
      Complex.I * ((pairDerivative : ℂ) / 2) * WithLp.ofLp state 2 := by
  rfl

@[simp] theorem thetaSourceConnectionRoleFiber_apply_one
    (pairDerivative : ℝ) (state : ContinuousThetaRoleFiber) :
    WithLp.ofLp (thetaSourceConnectionRoleFiber pairDerivative state) 1 =
      -Complex.I * WithLp.ofLp state 2 := by
  rfl

@[simp] theorem thetaSourceConnectionRoleFiber_apply_two
    (pairDerivative : ℝ) (state : ContinuousThetaRoleFiber) :
    WithLp.ofLp (thetaSourceConnectionRoleFiber pairDerivative state) 2 =
      -Complex.I * ((pairDerivative : ℂ) / 2) * WithLp.ofLp state 0 +
        Complex.I * WithLp.ofLp state 1 := by
  rfl

/-- The `PiLp` lift is exactly the previous record-valued connection. -/
theorem thetaSourceConnectionRoleFiber_agrees
    (pairDerivative : ℝ) (state : ContinuousThetaRoleFiber) :
    thetaSourceConnectionRight pairDerivative
        ⟨WithLp.ofLp state 0, WithLp.ofLp state 1,
          WithLp.ofLp state 2⟩ =
      ⟨WithLp.ofLp (thetaSourceConnectionRoleFiber pairDerivative state) 0,
        WithLp.ofLp (thetaSourceConnectionRoleFiber pairDerivative state) 1,
        WithLp.ofLp (thetaSourceConnectionRoleFiber pairDerivative state) 2⟩ := by
  rfl

/-- The primitive source connection is Hermitian in the positive three-role
inner product. -/
theorem thetaSourceConnectionRoleFiber_symmetric
    (pairDerivative : ℝ)
    (left right : ContinuousThetaRoleFiber) :
    inner ℂ (thetaSourceConnectionRoleFiber pairDerivative left) right =
      inner ℂ left (thetaSourceConnectionRoleFiber pairDerivative right) := by
  have hstarTwo :
      starRingEnd ℂ (2 : ℂ) = 2 := by
    apply Complex.ext <;> norm_num
  simp [thetaSourceConnectionRoleFiber, PiLp.inner_apply,
    Fin.sum_univ_three, inner_add_left, inner_add_right,
    inner_smul_left, inner_smul_right, hstarTwo]
  ring_nf

/-! ## The two-channel CAP coefficient lift -/

/-- Apply the same local source connection in both CAP companion channels. -/
def thetaSourceConnectionCoefficientFiber
    (pairDerivative : ℝ) :
    ContinuousThetaCAPCoefficientFiber →ₗ[ℂ]
      ContinuousThetaCAPCoefficientFiber where
  toFun := fun state =>
    WithLp.toLp 2 ![
      thetaSourceConnectionRoleFiber pairDerivative (WithLp.ofLp state 0),
      thetaSourceConnectionRoleFiber pairDerivative (WithLp.ofLp state 1)
    ]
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

/-- Role coupling commutes with the chiral CAP embedding because it acts
identically in each companion channel. -/
theorem thetaSourceConnectionCoefficientFiber_commutes_positiveEmbedding
    (pairDerivative : ℝ)
    (state : ContinuousThetaCAPCoefficientFiber) :
    capFiberPositiveEmbedding ContinuousThetaRoleFiber
        (thetaSourceConnectionCoefficientFiber pairDerivative state) =
      WithLp.toLp 2 ![
        thetaSourceConnectionRoleFiber pairDerivative
          (WithLp.ofLp state 0 + WithLp.ofLp state 1),
        thetaSourceConnectionRoleFiber pairDerivative
          (WithLp.ofLp state 0 + WithLp.ofLp state 1),
        thetaSourceConnectionRoleFiber pairDerivative (WithLp.ofLp state 0),
        thetaSourceConnectionRoleFiber pairDerivative (WithLp.ofLp state 1)
      ] := by
  apply PiLp.ext
  intro index
  fin_cases index <;>
    simp [capFiberPositiveEmbedding,
      thetaSourceConnectionCoefficientFiber]

/-- The lifted source connection remains Hermitian after the positive chiral
CAP embedding.  This is the finite-fibre theorem needed before any variable
coefficient `L²` multiplication operator is constructed. -/
theorem thetaSourceConnectionCoefficientFiber_symmetric
    (pairDerivative : ℝ)
    (left right : ContinuousThetaCAPCoefficientFiber) :
    inner ℂ
        (capFiberPositiveEmbedding ContinuousThetaRoleFiber
          (thetaSourceConnectionCoefficientFiber pairDerivative left))
        (capFiberPositiveEmbedding ContinuousThetaRoleFiber right) =
      inner ℂ
        (capFiberPositiveEmbedding ContinuousThetaRoleFiber left)
        (capFiberPositiveEmbedding ContinuousThetaRoleFiber
          (thetaSourceConnectionCoefficientFiber pairDerivative right)) := by
  have hscale :
      IsSymmetricScaleOperator ContinuousThetaRoleFiber
        (thetaSourceConnectionRoleFiber pairDerivative) :=
    thetaSourceConnectionRoleFiber_symmetric pairDerivative
  have h :=
    capFiberPositiveScaleGenerator_symmetric ContinuousThetaRoleFiber
      (thetaSourceConnectionRoleFiber pairDerivative) hscale left right
  simpa [capFiberPositiveScaleGenerator, capFiberDiagonalScale,
    thetaSourceConnectionCoefficientFiber] using h

/-! ## Exact assembly test against the Wave-55 CAP companion -/

/-- A centered Xi zero closes the source seam at every cut, but at some cut
the common diagonal amplitude is nonzero and therefore cannot be a mode of
the unmodified local CAP companion pencil. -/
theorem exists_closed_source_port_not_bareCAPCompanion
    (pairDerivative : ℝ) (alpha : ℂ)
    (hzero : NativeHedenmalmThetaGaugeCandidate.centeredXiEEP alpha = 0) :
    ∃ x : ℝ,
      bilateralThetaSourceReturnSeam pairDerivative alpha x = 0 ∧
      capCompanionSubstitutionComplex.mulVec
            ![centeredThetaMode alpha x, centeredThetaMode alpha x] +
          alpha • ![centeredThetaMode alpha x, centeredThetaMode alpha x] ≠ 0 := by
  have hmode : centeredThetaMode alpha ≠ 0 :=
    centeredThetaMode_ne_zero alpha
  have hexists : ∃ x : ℝ, centeredThetaMode alpha x ≠ 0 := by
    by_contra hnone
    push_neg at hnone
    apply hmode
    funext x
    exact hnone x
  obtain ⟨x, hx⟩ := hexists
  exact ⟨x,
    bilateralThetaSourceReturnSeam_eq_zero_of_centeredXi
      pairDerivative alpha x hzero,
    no_localCAPCompanionPencil_on_nonzero_diagonal alpha
      (centeredThetaMode alpha x) hx⟩

/-- Consequently, seam closure plus the two reservoir equations does not by
itself produce an eigenstate of the unmodified Wave-55 companion operator.
The missing datum is specifically the gluing of its CAP companion return to
the source-port return. -/
theorem closed_source_port_does_not_imply_bare_companion_mode
    (pairDerivative : ℝ) (alpha : ℂ)
    (hzero : NativeHedenmalmThetaGaugeCandidate.centeredXiEEP alpha = 0) :
    ¬ (∀ x : ℝ,
      capCompanionSubstitutionComplex.mulVec
            ![centeredThetaMode alpha x, centeredThetaMode alpha x] +
          alpha • ![centeredThetaMode alpha x, centeredThetaMode alpha x] = 0) := by
  rintro hall
  obtain ⟨x, _hclosed, hne⟩ :=
    exists_closed_source_port_not_bareCAPCompanion
      pairDerivative alpha hzero
  exact hne (hall x)

end

end NativeContinuousThetaSourceCouplingLift
end AnalyticEEP
end HatHull
end EEPRH
