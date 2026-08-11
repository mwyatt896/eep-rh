import EEPRH.AnalyticEEP.PFMeasure

/-!
# Perron--Frobenius normalized Hat refinement

For a legal hierarchy prefix `patch`, the possible next observations are
exactly the declared child slots of its terminal metatile.  The positive Hat
Perron--Frobenius probabilities therefore define two intrinsic maps:

* `normalizedRefine`, which copies a coarse coefficient into every legal
  child channel with square-root PF weight; and
* `average`, which recombines the child channels with the same weights.

The module proves directly in the native Hat trace pairing that these maps
are adjoint, that averaging after normalized refinement is the identity, and
that normalized refinement preserves the positive Hat cylinder energy.

No complex scalar, external spectral measure, or analytic special function
is used.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP

/--
One structurally legal refinement of every depth-`d` hierarchy cylinder.

The dependent child-slot type is the published Hat substitution rule at the
terminal metatile of the observed prefix.
-/
abbrev RefinedCylinderSpace (depth : ℕ) :=
  (patch : hierarchySystem.LegalPatch depth) →
    ChildSlot (terminalParent patch.1) →
      Hat.RealEnergySector

/-- Native Hat trace pairing on one finite cylinder level. -/
noncomputable def cylinderPairing
    {depth : ℕ}
    (left right : CylinderSpace depth) :
    ℝ :=
  ∑ patch,
    Hat.tracePair (left patch).coeff (right patch).coeff

/-- Native Hat trace pairing after one legal child refinement. -/
noncomputable def refinedCylinderPairing
    {depth : ℕ}
    (left right : RefinedCylinderSpace depth) :
    ℝ :=
  ∑ patch,
    ∑ slot,
      Hat.tracePair
        (left patch slot).coeff
        (right patch slot).coeff

/--
Square-root PF normalization of the one-step Hat refinement map.
-/
noncomputable def normalizedRefine
    {depth : ℕ}
    (state : CylinderSpace depth) :
    RefinedCylinderSpace depth :=
  fun patch slot =>
    Real.sqrt
      (slotProbability (terminalParent patch.1) slot) •
        state patch

/--
PF-weighted coarsening of one legal child refinement.
-/
noncomputable def average
    {depth : ℕ}
    (state : RefinedCylinderSpace depth) :
    CylinderSpace depth :=
  fun patch =>
    ∑ slot,
      Real.sqrt
        (slotProbability (terminalParent patch.1) slot) •
          state patch slot

@[simp]
theorem normalizedRefine_apply
    {depth : ℕ}
    (state : CylinderSpace depth)
    (patch : hierarchySystem.LegalPatch depth)
    (slot : ChildSlot (terminalParent patch.1)) :
    normalizedRefine state patch slot =
      Real.sqrt
        (slotProbability (terminalParent patch.1) slot) •
          state patch :=
  rfl

@[simp]
theorem average_apply
    {depth : ℕ}
    (state : RefinedCylinderSpace depth)
    (patch : hierarchySystem.LegalPatch depth) :
    average state patch =
      ∑ slot,
        Real.sqrt
          (slotProbability (terminalParent patch.1) slot) •
            state patch slot :=
  rfl

/-- The square-root PF weight squares back to the child probability. -/
theorem sqrt_slotProbability_sq
    (parent : MetaTile)
    (slot : ChildSlot parent) :
    Real.sqrt (slotProbability parent slot) ^ 2 =
      slotProbability parent slot := by
  exact Real.sq_sqrt (slotProbability_pos parent slot).le

/-- Hat energy is quadratic under real scalar multiplication. -/
theorem energy_real_smul
    (scalar : ℝ)
    (value : Hat.RealEnergySector) :
    Hat.energy (scalar • value).coeff =
      scalar ^ 2 * Hat.energy value.coeff := by
  change
    Hat.tracePair (scalar • value.coeff)
        (scalar • value.coeff) =
      scalar ^ 2 * Hat.tracePair value.coeff value.coeff
  rw [Hat.tracePair_smul_left, Hat.tracePair_smul_right]
  ring

/-- The native coefficient chart commutes with a finite sum. -/
theorem coeff_finset_sum
    {ι : Type*}
    (set : Finset ι)
    (value : ι → Hat.RealEnergySector) :
    (∑ index ∈ set, value index).coeff =
      ∑ index ∈ set, (value index).coeff := by
  classical
  induction set using Finset.induction_on with
  | empty =>
      simp
  | @insert index set hindex ih =>
      simp [hindex, ih]

/-- The Hat trace pairing is additive over a finite right-hand sum. -/
theorem tracePair_finset_sum_right
    {ι : Type*}
    (set : Finset ι)
    (left : Hat.Coeff ℝ)
    (right : ι → Hat.Coeff ℝ) :
    Hat.tracePair left (∑ index ∈ set, right index) =
      ∑ index ∈ set, Hat.tracePair left (right index) := by
  classical
  induction set using Finset.induction_on with
  | empty =>
      simp [Hat.tracePair, Hat.trace]
  | @insert index set hindex ih =>
      simp [hindex, ih, Hat.tracePair_add_right]

/-- Equality in the native real Hat sector is coefficientwise. -/
theorem realEnergySector_eq
    {left right : Hat.RealEnergySector}
    (hcoeff : left.coeff = right.coeff) :
    left = right := by
  cases left
  cases right
  cases hcoeff
  rfl

/--
At every coarse prefix, averaging its normalized refinement recovers the
original native Hat coefficient.
-/
theorem average_normalizedRefine
    {depth : ℕ}
    (state : CylinderSpace depth) :
    average (normalizedRefine state) = state := by
  funext patch
  apply realEnergySector_eq
  simp only [average_apply, normalizedRefine_apply]
  rw [coeff_finset_sum Finset.univ]
  simp only [Hat.RealEnergySector.coeff_smul]
  simp_rw [smul_smul]
  simp_rw [← sq]
  simp_rw [sqrt_slotProbability_sq]
  rw [← Finset.sum_smul]
  rw [sum_slotProbability]
  simp

/-- Total native energy after one structurally legal child refinement. -/
noncomputable def refinedCylinderEnergy
    {depth : ℕ}
    (state : RefinedCylinderSpace depth) :
    ℝ :=
  ∑ patch,
    ∑ slot,
      Hat.energy (state patch slot).coeff

/--
Square-root PF refinement is energy preserving.  This is the exact normalized
Hat restriction/inflation identity at one hierarchy step.
-/
theorem refinedCylinderEnergy_normalizedRefine
    {depth : ℕ}
    (state : CylinderSpace depth) :
    refinedCylinderEnergy (normalizedRefine state) =
      cylinderEnergy state := by
  unfold refinedCylinderEnergy cylinderEnergy normalizedRefine
  apply Finset.sum_congr rfl
  intro patch hpatch
  simp_rw [energy_real_smul]
  simp_rw [sqrt_slotProbability_sq]
  rw [← Finset.sum_mul]
  rw [sum_slotProbability]
  simp

/--
Normalized refinement is adjoint to PF averaging in the native Hat trace
pairing.
-/
theorem refinedCylinderPairing_normalizedRefine
    {depth : ℕ}
    (coarse : CylinderSpace depth)
    (fine : RefinedCylinderSpace depth) :
    refinedCylinderPairing
        (normalizedRefine coarse) fine =
      cylinderPairing coarse (average fine) := by
  unfold refinedCylinderPairing cylinderPairing
  apply Finset.sum_congr rfl
  intro patch hpatch
  change
    (∑ slot,
      Hat.tracePair
        (normalizedRefine coarse patch slot).coeff
        (fine patch slot).coeff) =
      Hat.tracePair
        (coarse patch).coeff
        (average fine patch).coeff
  simp only [normalizedRefine_apply,
    Hat.RealEnergySector.coeff_smul, average_apply]
  simp_rw [Hat.tracePair_smul_left]
  rw [coeff_finset_sum Finset.univ]
  simp only [Hat.RealEnergySector.coeff_smul]
  rw [tracePair_finset_sum_right Finset.univ]
  simp_rw [Hat.tracePair_smul_right]

end AnalyticEEP
end HatHull
end EEPRH
