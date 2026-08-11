import EEPRH.AnalyticEEP.NativeEulerCAPInterRoleJunction
import EEPRH.AnalyticEEP.NativeEulerMellinArithmeticCAPScattering

/-!
# Energy audit for the finite inter-role Euler--CAP junction

The nonlinear Fold junction removes the independent-role defect exposed by
the directed Wave-30 current.  This file checks the next logical step: does
that source legality alone produce a positive lossless compression of the
parameter-weighted Mellin transfer?

It does not.  At `s = 2`, the canonical typed junction contains a nonzero
pole mode.  A positive factorization through an isometric insertion, an
isometric internal evolution, and a contractive readout would force
`Re(s) <= 1/2`, contradicting `Re(2) > 1/2`.

This is not a no-go theorem for an augmented boundary colligation.  It proves
that the boundary/source feed-through term cannot be omitted: a bare positive
compression is too strong on the full parameter plane.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeEulerCAPInterRoleGreenAudit

open scoped RealInnerProductSpace
open NativeEulerCAPInterRoleJunction
open NativeEulerDeterminantProfile
open NativeEulerMellinArithmeticCAPScattering
open NativeEulerMellinCrossCarrierFactorization
open NativeSpectralHatCoupling
open NativeXiHatOperator
open NativeXiMellinSelectionBoundary

noncomputable section

/-- Spectral point corresponding to the real Euler parameter `s = 2`. -/
def junctionStrictRightPoint : SpectralPoint :=
  (2, 0)

theorem junctionStrictRightPoint_gt_half :
    (1 / 2 : ℝ) < junctionStrictRightPoint.1 := by
  norm_num [junctionStrictRightPoint]

/-- The canonical junction's pole source, acting on a fixed nonzero mode. -/
def junctionPoleMode (cutoff : ℕ) : SpectralHatHilbert :=
  spectralHatMultiplicationOperator
    (junctionPoleSource cutoff (2 : ℂ))
    xiOperatorTestState

/-- At `s = 2`, the canonical pole mode is exactly the fixed test mode. -/
theorem junctionPoleMode_eq (cutoff : ℕ) :
    junctionPoleMode cutoff = xiOperatorTestState := by
  rw [junctionPoleMode, junctionPoleSource_two]
  exact DFunLike.congr_fun spectralHatMultiplicationOperator_one _

theorem junctionPoleMode_ne_zero (cutoff : ℕ) :
    junctionPoleMode cutoff ≠ 0 := by
  rw [junctionPoleMode_eq]
  exact xiOperatorTestState_ne_zero

/--
The bare positive factorization requested by the first Cayley-compression
attempt, specialized to the authenticated two-port CAP carrier.
-/
def HasBarePositiveCAPCompression
    (point : SpectralPoint)
    (state : SpectralHatHilbert) : Prop :=
  ∃ (J : SpectralHatHilbert →ₗᵢ[ℝ] ArithmeticCAPPortHilbert)
      (W : ArithmeticCAPPortHilbert →ₗᵢ[ℝ] ArithmeticCAPPortHilbert)
      (P : ArithmeticCAPPortHilbert →L[ℝ] SpectralHatHilbert),
    (∀ x, ‖P x‖ ≤ ‖x‖) ∧
    spectralForwardHierarchyTransfer point state =
      P (W (J state))

/--
The canonical typed junction does not turn its strict-right nonzero pole mode
into a bare positive compression.  Any such compression would already imply
the left-half-plane inequality.
-/
theorem no_barePositiveCAPCompression_for_junctionPole
    (cutoff : ℕ) :
    ¬ HasBarePositiveCAPCompression
      junctionStrictRightPoint (junctionPoleMode cutoff) := by
  rintro ⟨J, W, P, hP, hfactor⟩
  have hleft : junctionStrictRightPoint.1 ≤ (1 / 2 : ℝ) :=
    leftHalfPlane_of_crossCarrier_factorization
      junctionStrictRightPoint
      (junctionPoleMode_ne_zero cutoff)
      J W P hP hfactor
  exact (not_le_of_gt junctionStrictRightPoint_gt_half) hleft

/--
Exact combined status: the canonical source satisfies the nonlinear typed
Hat/CAP junction, while its nonzero strict-right pole mode cannot possess the
bare positive factorization.  Hence the remaining Green theorem must retain
an explicit boundary/source feed-through channel.
-/
theorem typedJunction_legal_but_requires_boundaryFeedthrough
    (cutoff : ℕ) :
    SatisfiesTypedEulerCAPJunction cutoff (2 : ℂ)
        (finiteEulerCAPJunctionSource cutoff (2 : ℂ)) ∧
      ¬ HasBarePositiveCAPCompression
        junctionStrictRightPoint (junctionPoleMode cutoff) := by
  exact ⟨finiteEulerCAPJunctionSource_typed_legal cutoff (2 : ℂ),
    no_barePositiveCAPCompression_for_junctionPole cutoff⟩

end

end NativeEulerCAPInterRoleGreenAudit
end AnalyticEEP
end HatHull
end EEPRH
