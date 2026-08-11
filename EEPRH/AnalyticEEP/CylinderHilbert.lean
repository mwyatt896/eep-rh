import EEPRH.HatHull.Hierarchy
import EEPRH.HatIntrinsicPositivity
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Finite Hat hierarchy cylinder modules

At hierarchy depth `d`, a cylinder state assigns one native real Hat-energy
coefficient to every legal published hierarchy prefix of depth `d`.

The carrier is therefore

`hierarchySystem.LegalPatch d → Hat.RealEnergySector`.

This keeps the Hat address in the basis index and the Hat quadratic trace
form in the coefficient.  No complex scalar, Gamma function, zeta function,
or externally supplied spectrum appears.

Restriction of patches induces contravariant pullback of cylinder states.
The module proves exact functoriality and covariance of pointwise Fold and
chirality.  Perron--Frobenius normalization and the adjoint conditional
expectation are deliberately separated into the next module.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP

noncomputable instance hierarchyLegalPatchFintype
    (depth : ℕ) :
    Fintype (hierarchySystem.LegalPatch depth) := by
  classical
  change Fintype {p : HierarchyPrefix depth // PrefixLegal p}
  infer_instance

instance hierarchyLegalPatchNonempty
    (depth : ℕ) :
    Nonempty (hierarchySystem.LegalPatch depth) :=
  ⟨⟨stationaryHPrefix depth,
      stationaryHPrefix_legal depth⟩⟩

/-- Native finite cylinder module at one Hat hierarchy depth. -/
abbrev CylinderSpace (depth : ℕ) :=
  hierarchySystem.LegalPatch depth →
    Hat.RealEnergySector

/-- Finite Hat cylinder modules are finite-dimensional. -/
noncomputable instance cylinderFiniteDimensional
    (depth : ℕ) :
    FiniteDimensional ℝ (CylinderSpace depth) :=
  inferInstance

/-- Finite Hat cylinder modules are complete Hilbert spaces. -/
noncomputable instance cylinderCompleteSpace
    (depth : ℕ) :
    CompleteSpace (CylinderSpace depth) :=
  inferInstance

/-- Pull a cylinder state to a deeper Hat observation. -/
noncomputable def pullback
    {inner outer : ℕ}
    (hio : inner ≤ outer) :
    CylinderSpace inner →ₗ[ℝ] CylinderSpace outer where
  toFun state patch :=
    state (hierarchySystem.legalProject hio patch)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem pullback_apply
    {inner outer : ℕ}
    (hio : inner ≤ outer)
    (state : CylinderSpace inner)
    (patch : hierarchySystem.LegalPatch outer) :
    pullback hio state patch =
      state (hierarchySystem.legalProject hio patch) :=
  rfl

/-- Pullback at equal depth is the identity. -/
theorem pullback_refl
    (depth : ℕ)
    (state : CylinderSpace depth) :
    pullback (le_refl depth) state = state := by
  funext patch
  simp only [pullback_apply,
    hierarchySystem.legalProject_refl]

/-- Cylinder pullbacks compose exactly along hierarchy restriction. -/
theorem pullback_trans
    {inner middle outer : ℕ}
    (him : inner ≤ middle)
    (hmo : middle ≤ outer)
    (state : CylinderSpace inner) :
    pullback hmo (pullback him state) =
      pullback (him.trans hmo) state := by
  funext patch
  simp only [pullback_apply]
  rw [hierarchySystem.legalProject_trans]

/-- A constant native Hat-energy cylinder state. -/
def constant
    (depth : ℕ)
    (value : Hat.RealEnergySector) :
    CylinderSpace depth :=
  fun _ => value

/-- Native pointwise fixed-carrier Fold on cylinder states. -/
def fold
    {depth : ℕ}
    (left right : CylinderSpace depth) :
    CylinderSpace depth :=
  fun patch =>
    ⟨(left patch).coeff * (right patch).coeff⟩

@[simp]
theorem fold_apply
    {depth : ℕ}
    (left right : CylinderSpace depth)
    (patch : hierarchySystem.LegalPatch depth) :
    (fold left right patch).coeff =
      (left patch).coeff * (right patch).coeff :=
  rfl

/-- Native chirality reflection on every coefficient of a cylinder state. -/
noncomputable def reflect
    {depth : ℕ} :
    CylinderSpace depth →ₗ[ℝ] CylinderSpace depth where
  toFun state patch :=
    Hat.RealEnergySector.conjugateLinearEquiv
      (state patch)
  map_add' left right := by
    funext patch
    exact
      Hat.RealEnergySector.conjugateLinearEquiv.map_add
        (left patch) (right patch)
  map_smul' scalar state := by
    funext patch
    exact
      Hat.RealEnergySector.conjugateLinearEquiv.map_smul
        scalar (state patch)

@[simp]
theorem reflect_apply_coeff
    {depth : ℕ}
    (state : CylinderSpace depth)
    (patch : hierarchySystem.LegalPatch depth) :
    (reflect state patch).coeff =
      Hat.conj (state patch).coeff :=
  rfl

/-- Two chirality reflections recover the original cylinder state. -/
theorem reflect_reflect
    {depth : ℕ}
    (state : CylinderSpace depth) :
    reflect (reflect state) = state := by
  funext patch
  apply Hat.RealEnergySector.equivCoeff.injective
  change
    Hat.conj (Hat.conj (state patch).coeff) =
      (state patch).coeff
  rw [Hat.conj_conj]

/-- Reflection preserves native pointwise Fold. -/
theorem reflect_fold
    {depth : ℕ}
    (left right : CylinderSpace depth) :
    reflect (fold left right) =
      fold (reflect left) (reflect right) := by
  funext patch
  apply Hat.RealEnergySector.equivCoeff.injective
  change
    Hat.conj ((left patch).coeff * (right patch).coeff) =
      Hat.conj (left patch).coeff *
        Hat.conj (right patch).coeff
  rw [Hat.conj_mul]

/-- Pullback commutes with native pointwise Fold. -/
theorem pullback_fold
    {inner outer : ℕ}
    (hio : inner ≤ outer)
    (left right : CylinderSpace inner) :
    pullback hio (fold left right) =
      fold (pullback hio left) (pullback hio right) := by
  rfl

/-- Pullback commutes with native chirality reflection. -/
theorem pullback_reflect
    {inner outer : ℕ}
    (hio : inner ≤ outer)
    (state : CylinderSpace inner) :
    pullback hio (reflect state) =
      reflect (pullback hio state) := by
  rfl

/-- Total intrinsic Hat energy of one finite cylinder state. -/
noncomputable def cylinderEnergy
    {depth : ℕ}
    (state : CylinderSpace depth) :
    ℝ :=
  ∑ patch,
    Hat.energy (state patch).coeff

/-- Cylinder energy is nonnegative. -/
theorem cylinderEnergy_nonneg
    {depth : ℕ}
    (state : CylinderSpace depth) :
    0 ≤ cylinderEnergy state := by
  exact
    Finset.sum_nonneg
      (fun patch _ =>
        Hat.energy_nonneg (state patch).coeff)

/-- Cylinder energy vanishes only at the zero state. -/
theorem cylinderEnergy_eq_zero_iff
    {depth : ℕ}
    (state : CylinderSpace depth) :
    cylinderEnergy state = 0 ↔ state = 0 := by
  constructor
  · intro henergy
    have hpoint :
        ∀ patch : hierarchySystem.LegalPatch depth,
          Hat.energy (state patch).coeff = 0 := by
      have hsum :=
        (Finset.sum_eq_zero_iff_of_nonneg
          (fun patch (_ : patch ∈ Finset.univ) =>
            Hat.energy_nonneg (state patch).coeff)).mp
          henergy
      intro patch
      exact hsum patch (Finset.mem_univ patch)
    funext patch
    apply Hat.RealEnergySector.equivCoeff.injective
    change (state patch).coeff =
      (0 : Hat.RealEnergySector).coeff
    rw [Hat.RealEnergySector.coeff_zero]
    exact
      (Hat.energy_eq_zero_iff
        (state patch).coeff).mp
        (hpoint patch)
  · intro hstate
    subst state
    apply Finset.sum_eq_zero
    intro patch hpatch
    simp [Hat.energy, Hat.tracePair, Hat.trace]

end AnalyticEEP
end HatHull
end EEPRH
