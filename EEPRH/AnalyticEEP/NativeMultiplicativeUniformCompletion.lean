import EEPRH.AnalyticEEP.NativeMultiplicativeCylinderCarrier
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.CStarAlgebra.Basic

/-!
# Uniform completion of the native multiplicative cylinder carrier

The unnormalized hierarchy pullback is not an `L²` isometry, but it is an
isometry for the finite-cylinder supremum norm.  This file equips the Hat
coefficient ring with its intrinsic two-real-embedding uniform norm, proves
that legal hierarchy restriction is surjective, and transports the resulting
sup norm through the exact multiplicative direct system.

The algebraic direct limit is thereby a normed commutative real algebra whose
pointwise Fold is submultiplicative.  Its uniform completion is a complete
normed commutative real algebra with dense finite-cylinder images.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP

open scoped Classical

noncomputable section

/-! ## The native uniform norm on Hat coefficients -/

/-- Expanding real root of the Hat polynomial `X² - 3X + 1`. -/
def hatEtaPlus : ℝ :=
  (3 + Real.sqrt 5) / 2

/-- Contracting real root of the Hat polynomial `X² - 3X + 1`. -/
def hatEtaMinus : ℝ :=
  (3 - Real.sqrt 5) / 2

theorem hatEtaPlus_relation :
    hatEtaPlus * hatEtaPlus =
      (-1 : ℝ) + 3 * hatEtaPlus := by
  have hsqrt : (Real.sqrt 5) ^ 2 = (5 : ℝ) :=
    Real.sq_sqrt (by norm_num)
  dsimp [hatEtaPlus]
  nlinarith

theorem hatEtaMinus_relation :
    hatEtaMinus * hatEtaMinus =
      (-1 : ℝ) + 3 * hatEtaMinus := by
  have hsqrt : (Real.sqrt 5) ^ 2 = (5 : ℝ) :=
    Real.sq_sqrt (by norm_num)
  dsimp [hatEtaMinus]
  nlinarith

/-- Evaluation of a Hat coefficient at one real root of its polynomial. -/
def hatRealEvaluation
    (root : ℝ)
    (hroot : root * root = (-1 : ℝ) + 3 * root) :
    Hat.Coeff ℝ →ₐ[ℝ] ℝ :=
  QuadraticAlgebra.lift
    ⟨root, by simpa using hroot⟩

@[simp]
theorem hatRealEvaluation_apply
    (root : ℝ)
    (hroot : root * root = (-1 : ℝ) + 3 * root)
    (value : Hat.Coeff ℝ) :
    hatRealEvaluation root hroot value =
      value.re + value.im * root := by
  simp [hatRealEvaluation, QuadraticAlgebra.lift]

/--
The two-real-place representation of the Hat coefficient algebra.

Multiplication is coordinatewise after this map, so the product sup norm is
submultiplicative.
-/
def hatRealPlaces :
    Hat.Coeff ℝ →ₐ[ℝ] ℝ × ℝ :=
  AlgHom.prod
    (hatRealEvaluation hatEtaPlus
      hatEtaPlus_relation)
    (hatRealEvaluation hatEtaMinus
      hatEtaMinus_relation)

@[simp]
theorem hatRealPlaces_fst
    (value : Hat.Coeff ℝ) :
    (hatRealPlaces value).1 =
      value.re + value.im * hatEtaPlus :=
  by
    simp [hatRealPlaces, hatRealEvaluation_apply]

@[simp]
theorem hatRealPlaces_snd
    (value : Hat.Coeff ℝ) :
    (hatRealPlaces value).2 =
      value.re + value.im * hatEtaMinus :=
  by
    simp [hatRealPlaces, hatRealEvaluation_apply]

theorem hatRealPlaces_injective :
    Function.Injective hatRealPlaces := by
  intro left right heq
  have hplus := congrArg Prod.fst heq
  have hminus := congrArg Prod.snd heq
  simp only [hatRealPlaces_fst] at hplus
  simp only [hatRealPlaces_snd] at hminus
  have hsqrt : 0 < Real.sqrt 5 :=
    Real.sqrt_pos.2 (by norm_num)
  have hroots :
      hatEtaPlus - hatEtaMinus =
        Real.sqrt 5 := by
    dsimp [hatEtaPlus, hatEtaMinus]
    ring
  dsimp [hatEtaPlus, hatEtaMinus] at hplus hminus
  have him : left.im = right.im := by
    nlinarith
  apply QuadraticAlgebra.ext
  · rw [him] at hplus
    nlinarith
  · exact him

/--
The native uniform Hat norm is the maximum of the absolute values at the two
real Hat places.
-/
noncomputable instance hatCoeffNormedCommRing :
    NormedCommRing (Hat.Coeff ℝ) :=
  NormedCommRing.induced
    (Hat.Coeff ℝ)
    (ℝ × ℝ)
    hatRealPlaces
    hatRealPlaces_injective

noncomputable instance hatCoeffNormedAlgebra :
    NormedAlgebra ℝ (Hat.Coeff ℝ) :=
  NormedAlgebra.induced
    ℝ
    (Hat.Coeff ℝ)
    (ℝ × ℝ)
    hatRealPlaces

theorem hatCoeff_norm_eq
    (value : Hat.Coeff ℝ) :
    ‖value‖ =
      max
        |value.re + value.im * hatEtaPlus|
        |value.re + value.im * hatEtaMinus| := by
  change
    ‖hatRealPlaces value‖ =
      max
        |value.re + value.im * hatEtaPlus|
        |value.re + value.im * hatEtaMinus|
  rw [Prod.norm_def]
  simp only [Real.norm_eq_abs,
    hatRealPlaces_fst, hatRealPlaces_snd]

theorem hatRealPlaces_conjugate
    (value : Hat.Coeff ℝ) :
    hatRealPlaces (star value) =
      ((hatRealPlaces value).2,
        (hatRealPlaces value).1) := by
  rcases value with ⟨realPart, hatPart⟩
  apply Prod.ext
  · rw [hatRealPlaces_fst, hatRealPlaces_snd]
    change
      realPart + 3 * hatPart +
          (-hatPart) * hatEtaPlus =
        realPart + hatPart * hatEtaMinus
    have hsum :
        hatEtaPlus + hatEtaMinus = 3 := by
      dsimp [hatEtaPlus, hatEtaMinus]
      ring
    have hroot :
        3 - hatEtaPlus = hatEtaMinus := by
      linarith
    calc
      realPart + 3 * hatPart +
            (-hatPart) * hatEtaPlus =
          realPart +
            hatPart * (3 - hatEtaPlus) := by
        ring
      _ = realPart + hatPart * hatEtaMinus := by
        rw [hroot]
  · rw [hatRealPlaces_fst, hatRealPlaces_snd]
    change
      realPart + 3 * hatPart +
          (-hatPart) * hatEtaMinus =
        realPart + hatPart * hatEtaPlus
    have hsum :
        hatEtaPlus + hatEtaMinus = 3 := by
      dsimp [hatEtaPlus, hatEtaMinus]
      ring
    have hroot :
        3 - hatEtaMinus = hatEtaPlus := by
      linarith
    calc
      realPart + 3 * hatPart +
            (-hatPart) * hatEtaMinus =
          realPart +
            hatPart * (3 - hatEtaMinus) := by
        ring
      _ = realPart + hatPart * hatEtaPlus := by
        rw [hroot]

/-- Hat chirality is an isometry for the native two-place norm. -/
@[simp]
theorem hatCoeff_norm_star
    (value : Hat.Coeff ℝ) :
    ‖star value‖ = ‖value‖ := by
  change
    ‖hatRealPlaces (star value)‖ =
      ‖hatRealPlaces value‖
  rw [hatRealPlaces_conjugate]
  exact max_comm _ _

noncomputable instance hatCoeffNormedStarGroup :
    NormedStarGroup (Hat.Coeff ℝ) where
  norm_star_le value := by
    rw [hatCoeff_norm_star]

/-- Real scalars are fixed by Hat chirality. -/
noncomputable instance hatCoeffStarModule :
    StarModule ℝ (Hat.Coeff ℝ) where
  star_smul scalar value := by
    rcases value with ⟨realPart, hatPart⟩
    apply QuadraticAlgebra.ext
    · simp [QuadraticAlgebra.star_mk]
      ring
    · simp [QuadraticAlgebra.star_mk]

/-! ## Surjective legal refinement and finite sup isometries -/

/-- Every finite legal hierarchy patch has a legal extension at every depth. -/
theorem hierarchyLegalProject_surjective
    {inner outer : ℕ}
    (hio : inner ≤ outer) :
    Function.Surjective
      (hierarchySystem.legalProject hio) := by
  induction outer, hio using Nat.le_induction with
  | base =>
      intro patch
      exact
        ⟨patch,
          hierarchySystem.legalProject_refl patch⟩
  | succ outer hio ih =>
      intro patch
      obtain ⟨middle, hmiddle⟩ := ih patch
      refine
        ⟨inflateHierarchy outer middle, ?_⟩
      rw [←
        hierarchySystem.legalProject_trans
          hio (Nat.le_succ outer)]
      rw [restrict_inflateHierarchy, hmiddle]

/-- Unnormalized pullback is an isometry for the finite-cylinder sup norm. -/
theorem norm_multiplicativePullback
    {inner outer : ℕ}
    (hio : inner ≤ outer)
    (state : MultiplicativeCylinder inner) :
    ‖multiplicativePullback hio state‖ =
      ‖state‖ := by
  exact
    (hierarchyLegalProject_surjective hio).pi_norm_comp
      state

/-- Pullback bundled as a real-linear isometry. -/
def multiplicativePullbackLinearIsometry
    {inner outer : ℕ}
    (hio : inner ≤ outer) :
    MultiplicativeCylinder inner →ₗᵢ[ℝ]
      MultiplicativeCylinder outer :=
  LinearIsometry.mk
    (multiplicativePullback hio).toAlgHom.toLinearMap
    (norm_multiplicativePullback hio)

/-- Pointwise Fold is submultiplicative for the finite-cylinder sup norm. -/
theorem norm_multiplicativeCylinderFold_le
    {depth : ℕ}
    (left right : MultiplicativeCylinder depth) :
    ‖multiplicativeCylinderFold left right‖ ≤
      ‖left‖ * ‖right‖ :=
  norm_mul_le left right

/-- Pointwise Fold is jointly continuous at every finite hierarchy depth. -/
theorem continuous_multiplicativeCylinderFold
    {depth : ℕ} :
    Continuous
      (fun pair :
        MultiplicativeCylinder depth ×
          MultiplicativeCylinder depth =>
        multiplicativeCylinderFold pair.1 pair.2) :=
  continuous_mul

/-! ## Sup norm on the exact algebraic direct limit -/

/-- Sup norm of an algebraic direct-limit element, evaluated on any representative. -/
noncomputable def nativeMultiplicativeCarrierNorm :
    NativeMultiplicativeCylinderCarrier → ℝ :=
  DirectLimit.lift
    (fun {_ _} h => multiplicativeTowerMap h)
    (fun _ state => ‖state‖)
    (fun _ _ h state =>
      (norm_multiplicativePullback h state).symm)

@[simp]
theorem nativeMultiplicativeCarrierNorm_mk
    (level : ℕ)
    (state : MultiplicativeTowerObject level) :
    nativeMultiplicativeCarrierNorm
        (⟦⟨level, state⟩⟧ :
          NativeMultiplicativeCylinderCarrier) =
      ‖state‖ :=
  rfl

noncomputable instance nativeMultiplicativeCarrierNormInstance :
    Norm NativeMultiplicativeCylinderCarrier where
  norm := nativeMultiplicativeCarrierNorm

@[simp]
theorem norm_nativeMultiplicativeCarrier_mk
    (level : ℕ)
    (state : MultiplicativeTowerObject level) :
    ‖(⟦⟨level, state⟩⟧ :
        NativeMultiplicativeCylinderCarrier)‖ =
      ‖state‖ :=
  nativeMultiplicativeCarrierNorm_mk level state

theorem nativeMultiplicativeCarrierNormedSpaceCore :
    NormedSpace.Core ℝ
      NativeMultiplicativeCylinderCarrier where
  norm_nonneg := by
    intro state
    induction state using DirectLimit.induction with
    | _ level state =>
        simpa only [
          norm_nativeMultiplicativeCarrier_mk] using
          norm_nonneg state
  norm_smul := by
    intro scalar state
    induction state using DirectLimit.induction with
    | _ level state =>
        simpa only [DirectLimit.smul_def,
          norm_nativeMultiplicativeCarrier_mk] using
          norm_smul scalar state
  norm_triangle := by
    intro left right
    induction left, right using DirectLimit.induction₂ with
    | _ level left right =>
        simpa only [DirectLimit.add_def,
          norm_nativeMultiplicativeCarrier_mk] using
          norm_add_le left right
  norm_eq_zero_iff := by
    intro state
    induction state using DirectLimit.induction with
    | _ level state =>
        rw [norm_nativeMultiplicativeCarrier_mk,
          norm_eq_zero]
        constructor
        · intro hzero
          subst state
          exact (DirectLimit.zero_def level).symm
        · intro heq
          have hinj :
              Function.Injective
                (fun value :
                    MultiplicativeTowerObject level =>
                  (⟦⟨level, value⟩⟧ :
                    NativeMultiplicativeCylinderCarrier)) :=
            DirectLimit.mk_injective
              (fun _ _ h =>
                multiplicativeTowerMap h)
              (fun _ _ h =>
                (multiplicativePullbackLinearIsometry h).injective)
              level
          apply hinj
          rw [DirectLimit.zero_def level] at heq
          exact heq

noncomputable instance nativeMultiplicativeCarrierNormedAddCommGroup :
    NormedAddCommGroup
      NativeMultiplicativeCylinderCarrier :=
  NormedAddCommGroup.ofCore
    nativeMultiplicativeCarrierNormedSpaceCore

noncomputable instance nativeMultiplicativeCarrierNormedSpace :
    NormedSpace ℝ
      NativeMultiplicativeCylinderCarrier :=
  NormedSpace.ofCore
    nativeMultiplicativeCarrierNormedSpaceCore

noncomputable instance nativeMultiplicativeCarrierNormedCommRing :
    NormedCommRing
      NativeMultiplicativeCylinderCarrier where
  __ := (inferInstance :
    CommRing NativeMultiplicativeCylinderCarrier)
  __ := nativeMultiplicativeCarrierNormedAddCommGroup
  norm_mul_le := by
    intro left right
    induction left, right using DirectLimit.induction₂ with
    | _ level left right =>
        simpa only [DirectLimit.mul_def,
          norm_nativeMultiplicativeCarrier_mk] using
          norm_mul_le left right

noncomputable instance nativeMultiplicativeCarrierNormedAlgebra :
    NormedAlgebra ℝ
      NativeMultiplicativeCylinderCarrier where
  __ := (inferInstance :
    Algebra ℝ NativeMultiplicativeCylinderCarrier)
  norm_smul_le scalar state :=
    (norm_smul scalar state).le

/-- Every finite multiplicative cylinder embeds isometrically in the carrier. -/
def cylinderToNativeMultiplicativeCarrierIsometry
    (level : ℕ) :
    MultiplicativeTowerObject level →ₗᵢ[ℝ]
      NativeMultiplicativeCylinderCarrier :=
  LinearIsometry.mk
    (cylinderToNativeMultiplicativeCarrier level).toAlgHom.toLinearMap
    (fun state =>
      norm_nativeMultiplicativeCarrier_mk level state)

@[simp]
theorem cylinderToNativeMultiplicativeCarrierIsometry_apply
    (level : ℕ)
    (state : MultiplicativeTowerObject level) :
    cylinderToNativeMultiplicativeCarrierIsometry level state =
      cylinderToNativeMultiplicativeCarrier level state :=
  rfl

/-- Finite-cylinder chirality is an isometry for the sup norm. -/
@[simp]
theorem norm_multiplicativeCylinderConjugate
    {depth : ℕ}
    (state : MultiplicativeCylinder depth) :
    ‖multiplicativeCylinderConjugate state‖ =
      ‖state‖ := by
  rw [Pi.norm_def, Pi.norm_def]
  congr 1
  apply Finset.sup_congr rfl
  intro patch _
  apply Subtype.ext
  exact hatCoeff_norm_star (state patch)

/-- Chirality is isometric on the exact algebraic carrier. -/
@[simp]
theorem nativeMultiplicativeCarrier_norm_star
    (state : NativeMultiplicativeCylinderCarrier) :
    ‖star state‖ = ‖state‖ := by
  induction state using DirectLimit.induction with
  | _ level state =>
      simp only [DirectLimit.star_def,
        norm_nativeMultiplicativeCarrier_mk]
      exact norm_multiplicativeCylinderConjugate state

noncomputable instance nativeMultiplicativeCarrierNormedStarGroup :
    NormedStarGroup
      NativeMultiplicativeCylinderCarrier where
  norm_star_le state := by
    rw [nativeMultiplicativeCarrier_norm_star]

noncomputable instance nativeMultiplicativeCarrierStarModule :
    StarModule ℝ
      NativeMultiplicativeCylinderCarrier :=
  inferInstance

/-! ## Complete native uniform carrier -/

/-- Uniform completion of the exact native multiplicative direct limit. -/
abbrev NativeMultiplicativeUniformCompletion :=
  UniformSpace.Completion
    NativeMultiplicativeCylinderCarrier

/-- The completed carrier is a complete commutative normed real algebra. -/
example :
    NormedCommRing
      NativeMultiplicativeUniformCompletion :=
  inferInstance

example :
    NormedAlgebra ℝ
      NativeMultiplicativeUniformCompletion :=
  inferInstance

example :
    CompleteSpace
      NativeMultiplicativeUniformCompletion :=
  inferInstance

/-- Canonical isometric inclusion of the algebraic carrier. -/
def nativeMultiplicativeCarrierToUniformCompletion :
    NativeMultiplicativeCylinderCarrier →ₗᵢ[ℝ]
      NativeMultiplicativeUniformCompletion :=
  UniformSpace.Completion.toComplₗᵢ

@[simp]
theorem nativeMultiplicativeCarrierToUniformCompletion_apply
    (state : NativeMultiplicativeCylinderCarrier) :
    nativeMultiplicativeCarrierToUniformCompletion state =
      (state : NativeMultiplicativeUniformCompletion) :=
  rfl

/-- Canonical isometric finite-cylinder inclusion in the complete carrier. -/
def cylinderToNativeMultiplicativeUniformCompletion
    (level : ℕ) :
    MultiplicativeTowerObject level →ₗᵢ[ℝ]
      NativeMultiplicativeUniformCompletion :=
  nativeMultiplicativeCarrierToUniformCompletion.comp
    (cylinderToNativeMultiplicativeCarrierIsometry level)

@[simp]
theorem cylinderToNativeMultiplicativeUniformCompletion_apply
    (level : ℕ)
    (state : MultiplicativeTowerObject level) :
    cylinderToNativeMultiplicativeUniformCompletion level state =
      ((cylinderToNativeMultiplicativeCarrier level state :
          NativeMultiplicativeCylinderCarrier) :
        NativeMultiplicativeUniformCompletion) :=
  rfl

/-- Algebraic finite cylinders have dense union in the completed carrier. -/
theorem nativeMultiplicativeCarrier_dense_in_uniformCompletion :
    DenseRange
      (nativeMultiplicativeCarrierToUniformCompletion :
        NativeMultiplicativeCylinderCarrier →
          NativeMultiplicativeUniformCompletion) := by
  have heq :
      (nativeMultiplicativeCarrierToUniformCompletion :
        NativeMultiplicativeCylinderCarrier →
          NativeMultiplicativeUniformCompletion) =
        (UniformSpace.Completion.coe' :
          NativeMultiplicativeCylinderCarrier →
            NativeMultiplicativeUniformCompletion) := by
    funext state
    rfl
  rw [heq]
  exact UniformSpace.Completion.denseRange_coe

/-- The union of the images of all finite legal hierarchy cylinders. -/
def nativeFiniteCylinderImage :
    Set NativeMultiplicativeUniformCompletion :=
  {completedState |
    ∃ (level : ℕ)
      (state : MultiplicativeTowerObject level),
      cylinderToNativeMultiplicativeUniformCompletion
          level state =
        completedState}

/-- Finite legal Hat cylinders themselves have dense union in the completion. -/
theorem nativeFiniteCylinderImage_dense :
    Dense nativeFiniteCylinderImage := by
  apply
    nativeMultiplicativeCarrier_dense_in_uniformCompletion.mono
  intro completedState hstate
  obtain ⟨carrierState, rfl⟩ := hstate
  obtain ⟨level, state, hcarrier⟩ :=
    DirectLimit.exists_eq_mk
      (f := fun _ _ h =>
        multiplicativeTowerMap h)
      carrierState
  subst carrierState
  exact ⟨level, state, rfl⟩

/-- Finite scale refinement remains exact after uniform completion. -/
theorem cylinderToNativeMultiplicativeUniformCompletion_scale
    {source target : ℕ}
    (h : source ≤ target)
    (state : MultiplicativeTowerObject source) :
    cylinderToNativeMultiplicativeUniformCompletion target
        (multiplicativeTowerMap h state) =
      cylinderToNativeMultiplicativeUniformCompletion source
        state := by
  rw [
    cylinderToNativeMultiplicativeUniformCompletion_apply,
    cylinderToNativeMultiplicativeUniformCompletion_apply]
  exact congrArg
    (fun value :
      NativeMultiplicativeCylinderCarrier =>
        (value : NativeMultiplicativeUniformCompletion))
    (cylinderToNativeMultiplicativeCarrier_scale h state)

/-- Completion multiplication is the continuous extension of finite Fold. -/
theorem cylinderToNativeMultiplicativeUniformCompletion_fold
    (level : ℕ)
    (left right : MultiplicativeTowerObject level) :
    cylinderToNativeMultiplicativeUniformCompletion level
        (multiplicativeCylinderFold left right) =
      cylinderToNativeMultiplicativeUniformCompletion level left *
        cylinderToNativeMultiplicativeUniformCompletion level right := by
  rw [
    cylinderToNativeMultiplicativeUniformCompletion_apply,
    cylinderToNativeMultiplicativeUniformCompletion_apply,
    cylinderToNativeMultiplicativeUniformCompletion_apply]
  rw [← UniformSpace.Completion.coe_mul]
  exact congrArg
    (fun value :
      NativeMultiplicativeCylinderCarrier =>
        (value : NativeMultiplicativeUniformCompletion))
    (cylinderToNativeMultiplicativeCarrier_fold
      level left right)

/-! ## Completed Hat chirality -/

/-- The continuous ring extension of Hat chirality to the uniform completion. -/
def completedHatStarRingEnd :
    NativeMultiplicativeUniformCompletion →+*
      NativeMultiplicativeUniformCompletion :=
  UniformSpace.Completion.mapRingHom
    (starRingEnd NativeMultiplicativeCylinderCarrier)
    continuous_star

noncomputable instance nativeMultiplicativeUniformCompletionStar :
    Star NativeMultiplicativeUniformCompletion where
  star := completedHatStarRingEnd

@[simp]
theorem completedHatStar_coe
    (state : NativeMultiplicativeCylinderCarrier) :
    star
        (state :
          NativeMultiplicativeUniformCompletion) =
      ((star state :
          NativeMultiplicativeCylinderCarrier) :
        NativeMultiplicativeUniformCompletion) :=
  UniformSpace.Completion.mapRingHom_coe
    continuous_star state

/-- Completed Hat chirality is continuous. -/
theorem continuous_completedHatStar :
    Continuous
      (star :
        NativeMultiplicativeUniformCompletion →
          NativeMultiplicativeUniformCompletion) := by
  change Continuous
    (UniformSpace.Completion.map
      (star :
        NativeMultiplicativeCylinderCarrier →
          NativeMultiplicativeCylinderCarrier))
  exact UniformSpace.Completion.continuous_map

noncomputable instance nativeMultiplicativeUniformCompletionStarRing :
    StarRing
      NativeMultiplicativeUniformCompletion where
  star_involutive := by
    intro state
    apply UniformSpace.Completion.ext'
      (continuous_completedHatStar.comp
        continuous_completedHatStar)
      continuous_id
      (fun finiteState => by
        change
          star
              (star
                (finiteState :
                  NativeMultiplicativeUniformCompletion)) =
            (finiteState :
              NativeMultiplicativeUniformCompletion)
        rw [completedHatStar_coe,
          completedHatStar_coe,
          star_star])
      state
  star_mul := by
    intro left right
    change
      completedHatStarRingEnd (left * right) =
        completedHatStarRingEnd right *
          completedHatStarRingEnd left
    rw [map_mul, mul_comm]
  star_add := by
    intro left right
    exact map_add completedHatStarRingEnd left right

noncomputable instance nativeMultiplicativeUniformCompletionStarAddMonoid :
    StarAddMonoid
      NativeMultiplicativeUniformCompletion where
  star_add := star_add

/-- Completed chirality remains isometric. -/
@[simp]
theorem nativeMultiplicativeUniformCompletion_norm_star
    (state : NativeMultiplicativeUniformCompletion) :
    ‖star state‖ = ‖state‖ := by
  induction state using UniformSpace.Completion.induction_on with
  | hp =>
      exact isClosed_eq
        (continuous_norm.comp
          continuous_completedHatStar)
        continuous_norm
  | ih state =>
      rw [completedHatStar_coe,
        UniformSpace.Completion.norm_coe,
        UniformSpace.Completion.norm_coe,
        nativeMultiplicativeCarrier_norm_star]

noncomputable instance nativeMultiplicativeUniformCompletionNormedStarGroup :
    NormedStarGroup
      NativeMultiplicativeUniformCompletion where
  norm_star_le state := by
    rw [nativeMultiplicativeUniformCompletion_norm_star]

/-- The completed carrier is a real star algebra. -/
noncomputable instance nativeMultiplicativeUniformCompletionStarModule :
    StarModule ℝ
      NativeMultiplicativeUniformCompletion where
  star_smul scalar state := by
    rw [Algebra.smul_def, Algebra.smul_def,
      star_mul]
    have hscalar :
        star
            (algebraMap ℝ
              NativeMultiplicativeUniformCompletion scalar) =
          algebraMap ℝ
            NativeMultiplicativeUniformCompletion scalar := by
      change
        star
            ((algebraMap ℝ
                NativeMultiplicativeCylinderCarrier scalar :
              NativeMultiplicativeCylinderCarrier) :
              NativeMultiplicativeUniformCompletion) =
          ((algebraMap ℝ
                NativeMultiplicativeCylinderCarrier scalar :
              NativeMultiplicativeCylinderCarrier) :
              NativeMultiplicativeUniformCompletion)
      rw [completedHatStar_coe]
      congr 1
      calc
        star
            (algebraMap ℝ
              NativeMultiplicativeCylinderCarrier scalar) =
          star
            (scalar •
              (1 :
                NativeMultiplicativeCylinderCarrier)) := by
            rw [Algebra.smul_def, mul_one]
        _ =
          scalar •
            star
              (1 :
                NativeMultiplicativeCylinderCarrier) := by
            simpa only [star_trivial] using
              (star_smul scalar
                (1 :
                  NativeMultiplicativeCylinderCarrier))
        _ =
          algebraMap ℝ
            NativeMultiplicativeCylinderCarrier scalar := by
            simp [Algebra.smul_def]
    rw [hscalar]
    simp only [star_trivial]
    rw [mul_comm]

/-- Dense carrier inclusion bundled as a real star-algebra homomorphism. -/
def nativeMultiplicativeCarrierToUniformCompletionStarAlgHom :
    NativeMultiplicativeCylinderCarrier →⋆ₐ[ℝ]
      NativeMultiplicativeUniformCompletion :=
  StarAlgHom.mk
    { toRingHom :=
        UniformSpace.Completion.coeRingHom
      commutes' := fun scalar =>
        (UniformSpace.Completion.algebraMap_def
          NativeMultiplicativeCylinderCarrier
          ℝ scalar).symm }
    (fun state =>
      (completedHatStar_coe state).symm)

/-- Every finite cylinder embeds as a real star-algebra homomorphism. -/
def cylinderToNativeMultiplicativeUniformCompletionStarAlgHom
    (level : ℕ) :
    MultiplicativeTowerObject level →⋆ₐ[ℝ]
      NativeMultiplicativeUniformCompletion :=
  nativeMultiplicativeCarrierToUniformCompletionStarAlgHom.comp
    (cylinderToNativeMultiplicativeCarrier level)

@[simp]
theorem cylinderToNativeMultiplicativeUniformCompletionStarAlgHom_apply
    (level : ℕ)
    (state : MultiplicativeTowerObject level) :
    cylinderToNativeMultiplicativeUniformCompletionStarAlgHom
        level state =
      cylinderToNativeMultiplicativeUniformCompletion
        level state :=
  rfl

/-- Completed Fold is jointly continuous. -/
theorem continuous_nativeMultiplicativeUniformFold :
    Continuous
      (fun pair :
        NativeMultiplicativeUniformCompletion ×
          NativeMultiplicativeUniformCompletion =>
        pair.1 * pair.2) :=
  continuous_mul

/-- Completed chirality agrees with finite-cylinder chirality. -/
theorem cylinderToNativeMultiplicativeUniformCompletion_conjugate
    (level : ℕ)
    (state : MultiplicativeTowerObject level) :
    star
        (cylinderToNativeMultiplicativeUniformCompletion
          level state) =
      cylinderToNativeMultiplicativeUniformCompletion level
        (multiplicativeCylinderConjugate state) := by
  rw [
    cylinderToNativeMultiplicativeUniformCompletion_apply,
    completedHatStar_coe,
    cylinderToNativeMultiplicativeUniformCompletion_apply]
  exact congrArg
    (fun value :
      NativeMultiplicativeCylinderCarrier =>
        (value : NativeMultiplicativeUniformCompletion))
    (map_star
      (cylinderToNativeMultiplicativeCarrier level)
      state)

example :
    StarRing NativeMultiplicativeUniformCompletion :=
  inferInstance

example :
    StarModule ℝ NativeMultiplicativeUniformCompletion :=
  inferInstance

end

end AnalyticEEP
end HatHull
end EEPRH
