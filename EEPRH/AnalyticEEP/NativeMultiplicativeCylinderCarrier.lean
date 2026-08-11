import EEPRH.AnalyticEEP.CylinderHilbert
import Mathlib.Algebra.Colimit.DirectLimit

/-!
# The native multiplicative cylinder carrier

PF-normalized `L²` refinement preserves Hilbert norm, but its square-root
weights prevent pointwise Fold from being a refinement homomorphism.  This
module constructs the exact complementary carrier.

At every finite hierarchy depth we use functions

`legal Hat patches → Hat coefficients`

with pointwise ring operations.  Refinement is *unnormalized pullback* along
hierarchy restriction.  It is therefore an exact star-algebra homomorphism:
addition, Fold/multiplication, real scalars, and Hat chirality all commute
with every refinement.

The algebraic direct limit consequently inherits a genuine commutative
star-algebra and fixed-carrier Fold at arbitrary finite hierarchy depth.

The price is equally explicit.  Unnormalized pullback replicates coefficient
energy over every extension fibre, so it is not the PF `L²` isometry.  We
prove the exact fibre-multiplicity energy formula and a concrete failure of
energy preservation.  No normed or Hilbert completion is asserted without
additional weights or a different analytic norm.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP

open scoped Classical

noncomputable section

/-! ## Finite multiplicative cylinders -/

/-- Native coefficient cylinders with exact pointwise ring operations. -/
abbrev MultiplicativeCylinder
    (depth : ℕ) :=
  hierarchySystem.LegalPatch depth →
    Hat.Coeff ℝ

/--
Unnormalized hierarchy pullback as a star-algebra homomorphism.

Unlike PF square-root refinement, ordinary precomposition preserves products
definitionally.
-/
def multiplicativePullback
    {inner outer : ℕ}
    (hio : inner ≤ outer) :
    MultiplicativeCylinder inner →⋆ₐ[ℝ]
      MultiplicativeCylinder outer :=
  StarAlgHom.mk
    { toFun := fun state patch =>
        state (hierarchySystem.legalProject hio patch)
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
    (fun _ => rfl)

@[simp]
theorem multiplicativePullback_apply
    {inner outer : ℕ}
    (hio : inner ≤ outer)
    (state : MultiplicativeCylinder inner)
    (patch : hierarchySystem.LegalPatch outer) :
    multiplicativePullback hio state patch =
      state (hierarchySystem.legalProject hio patch) :=
  rfl

/-- Equal-depth pullback is the identity. -/
theorem multiplicativePullback_refl
    (depth : ℕ) :
    multiplicativePullback (le_refl depth) =
      StarAlgHom.id ℝ
        (MultiplicativeCylinder depth) := by
  apply StarAlgHom.ext
  intro state
  funext patch
  change
    state
        (hierarchySystem.legalProject
          (le_refl depth) patch) =
      state patch
  rw [hierarchySystem.legalProject_refl]

/-- Unnormalized pullbacks compose exactly. -/
theorem multiplicativePullback_trans
    {inner middle outer : ℕ}
    (him : inner ≤ middle)
    (hmo : middle ≤ outer) :
    (multiplicativePullback hmo).comp
        (multiplicativePullback him) =
      multiplicativePullback (him.trans hmo) := by
  apply StarAlgHom.ext
  intro state
  funext patch
  change
    state
        (hierarchySystem.legalProject him
          (hierarchySystem.legalProject hmo patch)) =
      state
        (hierarchySystem.legalProject
          (him.trans hmo) patch)
  rw [hierarchySystem.legalProject_trans]

/-- Finite Fold is pointwise native Hat multiplication. -/
def multiplicativeCylinderFold
    {depth : ℕ}
    (left right : MultiplicativeCylinder depth) :
    MultiplicativeCylinder depth :=
  left * right

/-- Every pullback preserves finite Fold exactly. -/
theorem multiplicativePullback_fold
    {inner outer : ℕ}
    (hio : inner ≤ outer)
    (left right : MultiplicativeCylinder inner) :
    multiplicativePullback hio
        (multiplicativeCylinderFold left right) =
      multiplicativeCylinderFold
        (multiplicativePullback hio left)
        (multiplicativePullback hio right) :=
  map_mul (multiplicativePullback hio) left right

/-- Finite Hat chirality is pointwise native quadratic conjugation. -/
def multiplicativeCylinderConjugate
    {depth : ℕ}
    (state : MultiplicativeCylinder depth) :
    MultiplicativeCylinder depth :=
  star state

/-- Every pullback preserves chirality exactly. -/
theorem multiplicativePullback_conjugate
    {inner outer : ℕ}
    (hio : inner ≤ outer)
    (state : MultiplicativeCylinder inner) :
    multiplicativePullback hio
        (multiplicativeCylinderConjugate state) =
      multiplicativeCylinderConjugate
        (multiplicativePullback hio state) :=
  map_star (multiplicativePullback hio) state

/-- Chirality is involutive on every finite multiplicative cylinder. -/
@[simp]
theorem multiplicativeCylinderConjugate_involutive
    {depth : ℕ}
    (state : MultiplicativeCylinder depth) :
    multiplicativeCylinderConjugate
        (multiplicativeCylinderConjugate state) =
      state :=
  star_star state

/-- Chirality preserves finite Fold. -/
theorem multiplicativeCylinderConjugate_fold
    {depth : ℕ}
    (left right : MultiplicativeCylinder depth) :
    multiplicativeCylinderConjugate
        (multiplicativeCylinderFold left right) =
      multiplicativeCylinderFold
        (multiplicativeCylinderConjugate left)
        (multiplicativeCylinderConjugate right) :=
  by
    simpa [multiplicativeCylinderConjugate,
      multiplicativeCylinderFold, mul_comm] using
        (star_mul left right)

/-! ## The exact multiplicative direct system -/

/-- The finite cylinder at direct-system level `level`. -/
abbrev MultiplicativeTowerObject
    (level : ℕ) :=
  MultiplicativeCylinder level

/-- Exact multiplicative scale transport between arbitrary hierarchy depths. -/
def multiplicativeTowerMap
    {source target : ℕ}
    (h : source ≤ target) :
    MultiplicativeTowerObject source →⋆ₐ[ℝ]
      MultiplicativeTowerObject target :=
  multiplicativePullback h

instance multiplicativeCylinderDirectedSystem :
    DirectedSystem MultiplicativeTowerObject
      (fun {_ _} h => multiplicativeTowerMap h) where
  map_self := by
    intro level state
    change
      multiplicativePullback (le_refl _) state =
        state
    exact
      DFunLike.congr_fun
        (multiplicativePullback_refl _)
        state
  map_map := by
    intro source middle target hsm hmt state
    exact
      DFunLike.congr_fun
        (multiplicativePullback_trans hsm hmt)
        state

/--
Algebraic direct limit of finite multiplicative Hat cylinders.

Mathlib transports the commutative ring, real algebra, star, and involutive
star structures because every transition is a star-algebra homomorphism.
-/
abbrev NativeMultiplicativeCylinderCarrier :=
  DirectLimit
    MultiplicativeTowerObject
    (fun _ _ h => multiplicativeTowerMap h)

/-- Canonical star-algebra map from one finite hierarchy scale. -/
def cylinderToNativeMultiplicativeCarrier
    (level : ℕ) :
    MultiplicativeTowerObject level →⋆ₐ[ℝ]
      NativeMultiplicativeCylinderCarrier :=
  StarAlgHom.mk
    (DirectLimit.Algebra.of
      MultiplicativeTowerObject
      (fun _ _ h => multiplicativeTowerMap h)
      level)
    (fun state =>
      (DirectLimit.star_def level state).symm)

/-- Scale refinement represents the same element of the direct limit. -/
theorem cylinderToNativeMultiplicativeCarrier_scale
    {source target : ℕ}
    (h : source ≤ target)
    (state : MultiplicativeTowerObject source) :
    cylinderToNativeMultiplicativeCarrier target
        (multiplicativeTowerMap h state) =
      cylinderToNativeMultiplicativeCarrier source state :=
  DirectLimit.Algebra.of_f h state

/-- Finite Fold descends to direct-limit multiplication exactly. -/
theorem cylinderToNativeMultiplicativeCarrier_fold
    (level : ℕ)
    (left right : MultiplicativeTowerObject level) :
    cylinderToNativeMultiplicativeCarrier level
        (multiplicativeCylinderFold left right) =
      cylinderToNativeMultiplicativeCarrier level left *
        cylinderToNativeMultiplicativeCarrier level right :=
  map_mul
    (cylinderToNativeMultiplicativeCarrier level)
    left right

/-- Finite chirality descends to direct-limit chirality exactly. -/
theorem cylinderToNativeMultiplicativeCarrier_conjugate
    (level : ℕ)
    (state : MultiplicativeTowerObject level) :
    cylinderToNativeMultiplicativeCarrier level
        (multiplicativeCylinderConjugate state) =
      star
        (cylinderToNativeMultiplicativeCarrier level state) :=
  map_star
    (cylinderToNativeMultiplicativeCarrier level)
    state

/-- Fixed-carrier direct-limit Fold. -/
def nativeMultiplicativeCarrierFold
    (left right : NativeMultiplicativeCylinderCarrier) :
    NativeMultiplicativeCylinderCarrier :=
  left * right

/-- Direct-limit chirality preserves fixed-carrier Fold. -/
theorem nativeMultiplicativeCarrier_conjugate_fold
    (left right : NativeMultiplicativeCylinderCarrier) :
    star (nativeMultiplicativeCarrierFold left right) =
      nativeMultiplicativeCarrierFold
        (star left) (star right) :=
  by
    simpa [nativeMultiplicativeCarrierFold,
      mul_comm] using (star_mul left right)

/--
Scale on the direct limit is exact identification: all unnormalized
refinements of a finite cylinder are one carrier element.
-/
def nativeMultiplicativeScaleOperator :
    NativeMultiplicativeCylinderCarrier →ₐ[ℝ]
      NativeMultiplicativeCylinderCarrier :=
  AlgHom.id ℝ NativeMultiplicativeCylinderCarrier

@[simp]
theorem nativeMultiplicativeScaleOperator_apply
    (state : NativeMultiplicativeCylinderCarrier) :
    nativeMultiplicativeScaleOperator state = state :=
  rfl

/-- Direct-limit scale identification is Fold coherent. -/
theorem nativeMultiplicativeScaleOperator_fold
    (left right : NativeMultiplicativeCylinderCarrier) :
    nativeMultiplicativeScaleOperator
        (nativeMultiplicativeCarrierFold left right) =
      nativeMultiplicativeCarrierFold
        (nativeMultiplicativeScaleOperator left)
        (nativeMultiplicativeScaleOperator right) :=
  rfl

/-! ## Exact energy tradeoff -/

/-- Intrinsic unnormalized coefficient energy at one finite depth. -/
def multiplicativeCylinderEnergy
    {depth : ℕ}
    (state : MultiplicativeCylinder depth) :
    ℝ :=
  ∑ patch,
    Hat.energy (state patch)

/-- Number of outer legal patches lying over one inner patch. -/
def pullbackMultiplicity
    {inner outer : ℕ}
    (hio : inner ≤ outer)
    (patch : hierarchySystem.LegalPatch inner) :
    ℕ :=
  Fintype.card
    {outerPatch :
        hierarchySystem.LegalPatch outer //
      hierarchySystem.legalProject hio outerPatch =
        patch}

/--
Exact norm tradeoff: unnormalized pullback weights each inner coefficient by
the cardinality of its hierarchy-extension fibre.
-/
theorem multiplicativeCylinderEnergy_pullback
    {inner outer : ℕ}
    (hio : inner ≤ outer)
    (state : MultiplicativeCylinder inner) :
    multiplicativeCylinderEnergy
        (multiplicativePullback hio state) =
      ∑ patch,
        (pullbackMultiplicity hio patch : ℝ) *
          Hat.energy (state patch) := by
  unfold multiplicativeCylinderEnergy
  change
    (∑ outerPatch,
      Hat.energy
        (state
          (hierarchySystem.legalProject
            hio outerPatch))) =
      ∑ patch,
        (pullbackMultiplicity hio patch : ℝ) *
          Hat.energy (state patch)
  rw [←
    Fintype.sum_fiberwise
      (fun outerPatch :
          hierarchySystem.LegalPatch outer =>
        hierarchySystem.legalProject hio outerPatch)
      (fun outerPatch =>
        Hat.energy
          (state
            (hierarchySystem.legalProject
              hio outerPatch)))]
  apply Finset.sum_congr rfl
  intro patch hpatch
  rw [show
      (∑ outerPatch :
          {outerPatch :
              hierarchySystem.LegalPatch outer //
            hierarchySystem.legalProject hio
                outerPatch =
              patch},
        Hat.energy
          (state
            (hierarchySystem.legalProject hio
              outerPatch.1))) =
        ∑ _outerPatch :
          {outerPatch :
              hierarchySystem.LegalPatch outer //
            hierarchySystem.legalProject hio
                outerPatch =
              patch},
          Hat.energy (state patch) by
        apply Finset.sum_congr rfl
        intro outerPatch _
        rw [outerPatch.2]]
  simp [pullbackMultiplicity]

/-- Constant coefficient cylinder used to witness non-isometric pullback. -/
def multiplicativeUnitCylinder
    (depth : ℕ) :
    MultiplicativeCylinder depth :=
  fun _ => Hat.mk 1 0

/-- Depth zero has one legal empty hierarchy prefix. -/
theorem hierarchyLegalPatch_card_zero :
    Fintype.card
        (hierarchySystem.LegalPatch 0) =
      1 := by
  rw [Fintype.card_eq_one_iff]
  let emptyPatch :
      hierarchySystem.LegalPatch 0 :=
    ⟨fun index => Fin.elim0 index,
      by
        intro index
        exact Fin.elim0 index⟩
  refine ⟨emptyPatch, ?_⟩
  intro patch
  apply Subtype.ext
  funext index
  exact Fin.elim0 index

/-- Legal depth-one prefixes are exactly individual typed child slots. -/
def hierarchyLegalPatchOneEquivHierarchyStep :
    hierarchySystem.LegalPatch 1 ≃
      HierarchyStep where
  toFun patch := patch.1 0
  invFun step :=
    ⟨fun _ => step,
      by
        intro index hasNext
        omega⟩
  left_inv patch := by
    apply Subtype.ext
    funext index
    fin_cases index
    rfl
  right_inv step :=
    rfl

/-- Depth one has one patch for every typed child slot in the source data. -/
theorem hierarchyLegalPatch_card_one :
    Fintype.card
        (hierarchySystem.LegalPatch 1) =
      22 := by
  calc
    Fintype.card
        (hierarchySystem.LegalPatch 1) =
      Fintype.card HierarchyStep :=
        Fintype.card_congr
          hierarchyLegalPatchOneEquivHierarchyStep
    _ = 22 := by decide

/-- Energy of a constant finite multiplicative cylinder. -/
theorem multiplicativeCylinderEnergy_constant
    (depth : ℕ)
    (cell : Hat.Coeff ℝ) :
    multiplicativeCylinderEnergy
        (fun _ :
          hierarchySystem.LegalPatch depth => cell) =
      Fintype.card
          (hierarchySystem.LegalPatch depth) *
        Hat.energy cell := by
  unfold multiplicativeCylinderEnergy
  simp

/--
Concrete obstruction to reusing the PF Hilbert norm: ordinary pullback from
depth zero to depth one is not energy preserving.
-/
theorem multiplicativePullback_not_energy_isometry :
    multiplicativeCylinderEnergy
        (multiplicativePullback
          (Nat.zero_le 1)
          (multiplicativeUnitCylinder 0)) ≠
      multiplicativeCylinderEnergy
        (multiplicativeUnitCylinder 0) := by
  rw [show
      multiplicativePullback
          (Nat.zero_le 1)
          (multiplicativeUnitCylinder 0) =
        multiplicativeUnitCylinder 1 by
      rfl]
  change
    multiplicativeCylinderEnergy
        (fun _ :
          hierarchySystem.LegalPatch 1 =>
            Hat.mk 1 0) ≠
      multiplicativeCylinderEnergy
        (fun _ :
          hierarchySystem.LegalPatch 0 =>
            Hat.mk 1 0)
  rw [multiplicativeCylinderEnergy_constant,
    multiplicativeCylinderEnergy_constant,
    hierarchyLegalPatch_card_zero,
    hierarchyLegalPatch_card_one]
  norm_num [Hat.energy, Hat.tracePair, Hat.trace]

/--
Typed boundary for a future analytic completion which retains exact Fold.

An inhabitant must choose a topology/norm for which the algebraic inclusion
and multiplication are continuous.  The preceding theorem rules out simply
reusing the current unweighted finite `L²` energy with unnormalized
pullback.
-/
structure NativeMultiplicativeAnalyticCompletion where
  Carrier : Type
  [instNormedCommRing : NormedCommRing Carrier]
  [instNormedAlgebra : NormedAlgebra ℝ Carrier]
  embedding :
    NativeMultiplicativeCylinderCarrier →ₐ[ℝ] Carrier
  embedding_dense :
    DenseRange embedding

end

end AnalyticEEP
end HatHull
end EEPRH
