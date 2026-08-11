import EEPRH.AnalyticEEP.NativeEEPConditionalFoldHermitianGreen

/-!
# The exact normalization boundary between conditional Fold and Hat energy

The source-addressed Fold carrier and the positive Hat cylinder carrier live
on the same authenticated child slots, but they coarsen different objects:

* `slotExpectation` is the uniform conditional mean of values.  It preserves
  parent constants and gives the exact finite Fold/covariance identity.
* `hilbertSlotCoarsening` is the square-root Perron--Frobenius sum of
  amplitudes.  It is the parent coordinate of the isometric Hat cylinder
  refinement.

This file puts the two maps on one native phase-valued fibre and proves that
they are not interchangeable.  The result is a normalization theorem, not an
RH premise: any Euler--Mellin Green bridge has to retain the two carriers and
prove a separate intertwining law between their readouts.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeEEPConditionalGreenPFNormalizationBoundary

open scoped BigOperators
open MetaTile
open NativeEEPSourceAddressedConditionalFold
open NativeEEPConditionalFoldHermitianGreen
open NativeEulerCAPOccurrencePorts
open NativeEulerCAPRoleSeparatedOccurrenceCandidate
open NativeHilbertFoldObstruction
open NativeSpectralEulerHalfPlane

noncomputable section

/-- Parent amplitude obtained by the isometric PF Hat-cylinder coarsening. -/
def hilbertSlotCoarsening (parent : MetaTile)
    (state : SlotField parent) : PhaseScalar :=
  ∑ slot : ChildSlot parent,
    realToPhaseHom (Real.sqrt (slotProbability parent slot)) * state slot

/-- One native phase impulse at a selected authenticated child slot. -/
def phaseSlotImpulse (parent : MetaTile) (selected : ChildSlot parent) :
    SlotField parent :=
  fun slot => if slot = selected then 1 else 0

/-- Uniform conditional coarsening of a point impulse is reciprocal
cardinality. -/
theorem slotExpectation_phaseSlotImpulse
    (parent : MetaTile) (selected : ChildSlot parent) :
    slotExpectation parent (phaseSlotImpulse parent selected) =
      realToPhaseHom
        ((Fintype.card (ChildSlot parent) : ℝ)⁻¹) := by
  unfold slotExpectation phaseSlotImpulse
  have hinv :
      ((Fintype.card (ChildSlot parent) : PhaseScalar)⁻¹) =
        realToPhaseHom
          ((Fintype.card (ChildSlot parent) : ℝ)⁻¹) := by
    calc
      ((Fintype.card (ChildSlot parent) : PhaseScalar)⁻¹) =
          (realToPhaseHom
            (Fintype.card (ChildSlot parent) : ℝ))⁻¹ := by
              rw [map_natCast]
      _ = realToPhaseHom
          ((Fintype.card (ChildSlot parent) : ℝ)⁻¹) := by
            exact (map_inv₀ realToPhaseHom _).symm
  have hsum :
      (∑ slot : ChildSlot parent,
          (if slot = selected then (1 : PhaseScalar) else 0)) = 1 := by
    simp
  rw [hsum, mul_one, hinv]

/-- PF Hilbert coarsening of a point impulse is the square root of its
authenticated slot probability. -/
theorem hilbertSlotCoarsening_phaseSlotImpulse
    (parent : MetaTile) (selected : ChildSlot parent) :
    hilbertSlotCoarsening parent (phaseSlotImpulse parent selected) =
      realToPhaseHom (Real.sqrt (slotProbability parent selected)) := by
  unfold hilbertSlotCoarsening phaseSlotImpulse
  simp

/-- The Hat area scale is strictly below ten. -/
theorem areaScale_lt_ten : areaScale < 10 := by
  rw [areaScale_eq]
  have hsqrtSq : (Real.sqrt 5) ^ 2 = 5 := by norm_num
  have hsqrtNonneg : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  nlinarith

/-- The stationary slot-zero PF probability is strictly larger than the
uniform probability of one of the ten source addresses. -/
theorem one_tenth_lt_hSlotZero_probability :
    (1 / 10 : ℝ) < slotProbability H hSlotZero := by
  rw [hSlotZero_probability]
  exact one_div_lt_one_div_of_lt areaScale_pos areaScale_lt_ten

/-- On a genuine branching slot, square-root PF amplitude is strictly larger
than the PF probability itself. -/
theorem hSlotZero_probability_lt_sqrt :
    slotProbability H hSlotZero <
      Real.sqrt (slotProbability H hSlotZero) := by
  have hp := slotProbability_pos H hSlotZero
  have hlt := hSlotZero_probability_lt_one
  have hsqrtSq := Real.sq_sqrt hp.le
  have hsqrtNonneg := Real.sqrt_nonneg (slotProbability H hSlotZero)
  nlinarith

/-- The uniform Fold mean and PF Hilbert parent amplitude already differ on
one authenticated source slot. -/
theorem stationaryImpulse_coarsening_ne :
    slotExpectation H (phaseSlotImpulse H hSlotZero) ≠
      hilbertSlotCoarsening H (phaseSlotImpulse H hSlotZero) := by
  rw [slotExpectation_phaseSlotImpulse,
    hilbertSlotCoarsening_phaseSlotImpulse,
    hChildSlot_card]
  intro heq
  have hre := congrArg phaseRe heq
  simp only [realToPhaseHom_apply, phaseRe_mk] at hre
  have hchain :
      (1 / 10 : ℝ) <
        Real.sqrt (slotProbability H hSlotZero) :=
    lt_trans one_tenth_lt_hSlotZero_probability
      hSlotZero_probability_lt_sqrt
  linarith

/-- Exact finite statement of the two-carrier normalization boundary. -/
structure ConditionalGreenPFNormalizationBoundary : Prop where
  sameAuthenticatedFibre :
    Fintype.card (ChildSlot H) = 10
  foldImpulseReadout :
    slotExpectation H (phaseSlotImpulse H hSlotZero) =
      realToPhaseHom (1 / 10 : ℝ)
  hilbertImpulseReadout :
    hilbertSlotCoarsening H (phaseSlotImpulse H hSlotZero) =
      realToPhaseHom (Real.sqrt (slotProbability H hSlotZero))
  readoutsDiffer :
    slotExpectation H (phaseSlotImpulse H hSlotZero) ≠
      hilbertSlotCoarsening H (phaseSlotImpulse H hSlotZero)

/-- The distinction is proved from the published Hat substitution weights,
not postulated as an analytic assumption. -/
theorem nativeConditionalGreenPFNormalizationBoundary :
    ConditionalGreenPFNormalizationBoundary := by
  refine ⟨hChildSlot_card, ?_, ?_, stationaryImpulse_coarsening_ne⟩
  · rw [slotExpectation_phaseSlotImpulse, hChildSlot_card]
    congr 1
    norm_num
  · exact hilbertSlotCoarsening_phaseSlotImpulse H hSlotZero

end

end NativeEEPConditionalGreenPFNormalizationBoundary
end AnalyticEEP
end HatHull
end EEPRH
