import EEPRH.AnalyticEEP.NativeUnifiedAnalyticEEP

/-!
# Why pointwise Fold does not descend through PF-normalized refinement

The PF cylinder tower embeds a state at a child slot with amplitude
`sqrt(probability)`.  Pointwise Fold multiplies two such amplitudes and hence
produces `probability`, whereas refining the already-folded state produces
only `sqrt(probability)`.  At any genuinely branching Hat slot these differ.

This file proves the mismatch on the explicit stationary `H` branch.  It
therefore closes the `HilbertFoldRealization` boundary negatively for the
current pointwise/PF-normalized carrier: no operation on its Hilbert
completion can agree with pointwise Fold on every finite cylinder.

The theorem does not rule out a differently normalized or genuinely
nonlinear analytic carrier.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeHilbertFoldObstruction

open MetaTile
open scoped QuadraticAlgebra

noncomputable section

/-- Slot zero of the published `H` substitution. -/
def hSlotZero : ChildSlot H :=
  ⟨0, by decide⟩

/-- Its PF probability is the reciprocal Hat area scale. -/
theorem hSlotZero_probability :
    slotProbability H hSlotZero = 1 / areaScale := by
  simp [slotProbability, hSlotZero, childType, substitutionWord, pfWeight]

/-- The Hat area inflation is strictly larger than one. -/
theorem one_lt_areaScale :
    1 < areaScale := by
  rw [areaScale_eq]
  have hsqrt : 0 < Real.sqrt 5 := Real.sqrt_pos.2 (by norm_num)
  nlinarith

/-- The chosen branching-slot probability lies strictly between zero and one. -/
theorem hSlotZero_probability_lt_one :
    slotProbability H hSlotZero < 1 := by
  rw [hSlotZero_probability]
  exact (div_lt_one areaScale_pos).2 one_lt_areaScale

/-- Its probability cannot equal its square root. -/
theorem sqrt_hSlotZero_probability_ne :
    Real.sqrt (slotProbability H hSlotZero) ≠
      slotProbability H hSlotZero := by
  intro heq
  have hpos := slotProbability_pos H hSlotZero
  have hsquare :=
    Real.sq_sqrt (le_of_lt hpos)
  rw [heq] at hsquare
  have hlt := hSlotZero_probability_lt_one
  nlinarith

/-- The explicit legal depth-one stationary `H` patch. -/
def stationaryHLegalPatchOne :
    hierarchySystem.LegalPatch 1 :=
  ⟨stationaryHPrefix 1, stationaryHPrefix_legal 1⟩

/-- Refine that patch through the explicit branching slot. -/
def stationaryHLegalPatchTwo :
    hierarchySystem.LegalPatch 2 :=
  refineLegalPatch stationaryHLegalPatchOne hSlotZero

/-- The constant native unit cell on the first nonempty cylinder. -/
def unitCylinder : AnalyticTowerObject 0 :=
  nativeAnalyticCellCylinder 0 1

/-- One PF refinement fails to preserve pointwise Fold on the unit cell. -/
theorem unitCylinder_refinement_fold_failure :
    finiteNativeScaleOperator (Nat.le_succ 0)
        (cylinderL2Fold unitCylinder unitCylinder) ≠
      cylinderL2Fold
        (finiteNativeScaleOperator (Nat.le_succ 0) unitCylinder)
        (finiteNativeScaleOperator (Nat.le_succ 0) unitCylinder) := by
  intro heq
  have hcoeff := congrArg
    (fun state : AnalyticTowerObject 1 =>
      (state stationaryHLegalPatchTwo).coeff)
    heq
  have hscale :
      finiteNativeScaleOperator (Nat.le_succ 0) =
        towerRefineL2 0 := by
    rw [finiteNativeScaleOperator,
      analyticTowerMap_succ (le_refl 0),
      analyticTowerMap_refl]
    rfl
  rw [hscale] at hcoeff
  have haddress :
      legalPatchSuccEquiv 0 stationaryHLegalPatchTwo =
        ⟨stationaryHLegalPatchOne, hSlotZero⟩ := by
    change
      legalPatchSuccEquiv 0
          ((legalPatchSuccEquiv 0).symm
            ⟨stationaryHLegalPatchOne, hSlotZero⟩) =
        ⟨stationaryHLegalPatchOne, hSlotZero⟩
    exact
      (legalPatchSuccEquiv 0).apply_symm_apply
        ⟨stationaryHLegalPatchOne, hSlotZero⟩
  simp only [towerRefineL2_apply, towerRefine_apply] at hcoeff
  rw [haddress] at hcoeff
  simp only [cylinderL2Fold_apply_coeff] at hcoeff
  simp only [towerRefineL2_apply, towerRefine_apply] at hcoeff
  rw [haddress] at hcoeff
  change
    (Real.sqrt
          (slotProbability
            (terminalParent (stationaryHPrefix 1))
            hSlotZero) •
        (cylinderL2Fold unitCylinder unitCylinder
          stationaryHLegalPatchOne)).coeff =
      ((Real.sqrt
            (slotProbability
              (terminalParent (stationaryHPrefix 1))
              hSlotZero) •
          (unitCylinder stationaryHLegalPatchOne)).coeff *
        (Real.sqrt
            (slotProbability
              (terminalParent (stationaryHPrefix 1))
              hSlotZero) •
          (unitCylinder stationaryHLegalPatchOne)).coeff) at hcoeff
  change
    (Real.sqrt (slotProbability H hSlotZero) •
        (cylinderL2Fold unitCylinder unitCylinder
          stationaryHLegalPatchOne)).coeff =
      ((Real.sqrt (slotProbability H hSlotZero) •
          (unitCylinder stationaryHLegalPatchOne)).coeff *
        (Real.sqrt (slotProbability H hSlotZero) •
          (unitCylinder stationaryHLegalPatchOne)).coeff) at hcoeff
  simp only [Hat.RealEnergySector.coeff_smul] at hcoeff
  rw [cylinderL2Fold_apply_coeff] at hcoeff
  simp only [unitCylinder,
    nativeAnalyticCellCylinder_apply] at hcoeff
  have hreal := congrArg QuadraticAlgebra.re hcoeff
  simp at hreal
  have hsquare :=
    Real.sq_sqrt
      (le_of_lt (slotProbability_pos H hSlotZero))
  apply sqrt_hSlotZero_probability_ne
  calc
    Real.sqrt (slotProbability H hSlotZero) =
        Real.sqrt (slotProbability H hSlotZero) *
          Real.sqrt (slotProbability H hSlotZero) := hreal
    _ = slotProbability H hSlotZero := by
      simpa [pow_two] using hsquare

/-- Consequently the current PF-normalized Hilbert carrier admits no Fold
operation agreeing with pointwise finite-cylinder Fold at every level. -/
theorem no_hilbertFoldRealization :
    ¬ Nonempty HilbertFoldRealization := by
  intro hexists
  rcases hexists with ⟨realization⟩
  exact unitCylinder_refinement_fold_failure
    (realization.refinement_compatibility
      (Nat.le_succ 0) unitCylinder unitCylinder)

end

end NativeHilbertFoldObstruction
end AnalyticEEP
end HatHull
end EEPRH
