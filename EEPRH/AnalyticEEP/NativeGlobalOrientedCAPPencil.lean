import EEPRH.AnalyticEEP.NativeChiralCAPFiberHilbertLift
import EEPRH.AnalyticEEP.NativeCenteredThetaGaugePencil

/-!
# The global oriented CAP pencil over a scale Hilbert carrier

The positive chiral CAP construction is functorial in its coefficient
Hilbert space.  This file uses that fact to assemble the two pieces of the
global scale generator on one carrier:

* a scale operator acting diagonally on the two lower/upper CAP channels;
* the authenticated CAP companion connection.

If the coefficient-scale operator is symmetric, their sum is symmetric after
the positive four-channel CAP embedding.  This is the operator-theoretic
version of the oriented Green cancellation: local CAP routing and global scale
motion contribute separate symmetric terms, rather than identifying a
nonnegative detail square with a signed boundary flux.

No Xi zero, critical-line statement, weighted admission law, or universal
completion premise occurs in the construction.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeGlobalOrientedCAPPencil

open NativeCenteredThetaGaugePencil
open NativeChiralCAPFiberHilbertLift

noncomputable section

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Apply one complex-linear scale operator independently to the two CAP
companion channels. -/
def capFiberDiagonalScale
    (scale : H →ₗ[ℂ] H) :
    CAPFiberDomain H →ₗ[ℂ] CAPFiberDomain H where
  toFun := fun state =>
    WithLp.toLp 2 ![
      scale (WithLp.ofLp state 0),
      scale (WithLp.ofLp state 1)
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

/-- The scale operator followed by the positive chiral CAP embedding. -/
def capFiberPositiveScaleGenerator
    (scale : H →ₗ[ℂ] H) :
    CAPFiberDomain H →ₗ[ℂ] CAPFiberCarrier H :=
  (capFiberPositiveEmbedding H).comp
    (capFiberDiagonalScale H scale)

/-- The complete oriented generator: diagonal scale motion plus the local CAP
companion connection, both observed in the same positive four-channel fibre. -/
def capFiberGlobalOrientedGenerator
    (scale : H →ₗ[ℂ] H) :
    CAPFiberDomain H →ₗ[ℂ] CAPFiberCarrier H :=
  capFiberPositiveScaleGenerator H scale +
    capFiberGaugedGenerator H

/-- Symmetry of a coefficient-scale operator in its native Hilbert metric. -/
def IsSymmetricScaleOperator
    (scale : H →ₗ[ℂ] H) : Prop :=
  ∀ left right : H,
    inner ℂ (scale left) right =
      inner ℂ left (scale right)

/-- A symmetric coefficient-scale operator remains symmetric after diagonal
two-channel lift and positive chiral CAP embedding. -/
theorem capFiberPositiveScaleGenerator_symmetric
    (scale : H →ₗ[ℂ] H)
    (hscale : IsSymmetricScaleOperator H scale) :
    IsSymmetricCenteredPencil
      (capFiberPositiveEmbedding H)
      (capFiberPositiveScaleGenerator H scale) := by
  intro left right
  have h00 := hscale (WithLp.ofLp left 0) (WithLp.ofLp right 0)
  have h01 := hscale (WithLp.ofLp left 0) (WithLp.ofLp right 1)
  have h10 := hscale (WithLp.ofLp left 1) (WithLp.ofLp right 0)
  have h11 := hscale (WithLp.ofLp left 1) (WithLp.ofLp right 1)
  simp [capFiberPositiveScaleGenerator,
    capFiberPositiveEmbedding, capFiberDiagonalScale,
    PiLp.inner_apply, Fin.sum_univ_four,
    inner_add_left, inner_add_right]
  linear_combination 3 * h00 + 2 * h01 + 2 * h10 + 3 * h11

/-- The sum of the symmetric global scale motion and the authenticated local
CAP connection is a positive symmetric centered pencil. -/
theorem capFiberGlobalOrientedGenerator_symmetric
    (scale : H →ₗ[ℂ] H)
    (hscale : IsSymmetricScaleOperator H scale) :
    IsSymmetricCenteredPencil
      (capFiberPositiveEmbedding H)
      (capFiberGlobalOrientedGenerator H scale) := by
  intro left right
  have hscaleSymmetric :=
    capFiberPositiveScaleGenerator_symmetric H scale hscale left right
  have hcapSymmetric := capFiberSubstitution_symmetric H left right
  simp only [capFiberGlobalOrientedGenerator, LinearMap.add_apply,
    inner_add_left, inner_add_right]
  exact congrArg₂ (· + ·) hscaleSymmetric hcapSymmetric

/-- The constructed maps form the operator half of a centered CAP pencil,
without any reference to a spectral mode. -/
def globalOrientedOperatorPair
    (scale : H →ₗ[ℂ] H) :
    (CAPFiberDomain H →ₗ[ℂ] CAPFiberCarrier H) ×
      (CAPFiberDomain H →ₗ[ℂ] CAPFiberCarrier H) :=
  (capFiberPositiveEmbedding H,
    capFiberGlobalOrientedGenerator H scale)

/-- The operator pair is symmetric whenever the scale operator is symmetric. -/
theorem globalOrientedOperatorPair_symmetric
    (scale : H →ₗ[ℂ] H)
    (hscale : IsSymmetricScaleOperator H scale) :
    IsSymmetricCenteredPencil
      (globalOrientedOperatorPair H scale).1
      (globalOrientedOperatorPair H scale).2 := by
  exact capFiberGlobalOrientedGenerator_symmetric H scale hscale

end

end NativeGlobalOrientedCAPPencil
end AnalyticEEP
end HatHull
end EEPRH
