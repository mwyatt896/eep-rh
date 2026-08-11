import EEPRH.HatHull.CAPReturnFourierModule
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# The CAP Minkowski lattice and its algebraic torus

Baake--Gähler--Sadun obtain the CAP cut-and-project lattice by applying
the joint Galois embedding

`φ ↦ 1-φ`, `ξ ↦ ξ⁵`

to `ℤ[ξ,φ]`.  Their published complex basis is

`(φ,1-φ), (1,1), (φξ,(1-φ)ξ⁵), (ξ,ξ⁵) ∈ ℂ²`.

This file realizes the four real coordinates of that embedding and proves
that it loses no integral CAP coefficient.  It also records the published
integral basis map, its rank-four lattice subgroup, the algebraic quotient,
and the exact integral alternating pairing behind the normalized dual
module `(2i/√15)ℤ[ξ,φ]`.

The construction below is independent of the Hat hull and of the
pure-point theorem.  In particular, the algebraic quotient is **not**
identified here with the maximal equicontinuous factor of the tiling
dynamical system.  That identification needs the completed CAP hull and
the source's cut-and-project theorem.
-/

namespace EEPRH
namespace HatHull
namespace CAPMinkowskiTorus

open scoped Matrix
open AnalyticEEP
open AnalyticEEP.NativeHatFrequencyModule
open CAPReturnFourierModule

noncomputable section

/-! ## The two complex embeddings as four real coordinates -/

/-- The four-dimensional real Minkowski ambient space. -/
abbrev CAPMinkowskiSpace :=
  Fin 4 → ℝ

/-- Integral coordinates of the `ξ⁰` component of a CAP coefficient. -/
def capRealFrequency (coefficient : CAPCoeff) : HatFrequency :=
  (coefficient.re.re, coefficient.re.im)

/-- Integral coordinates of the `ξ¹` component of a CAP coefficient. -/
def capXiFrequency (coefficient : CAPCoeff) : HatFrequency :=
  (coefficient.im.re, coefficient.im.im)

/--
Real part of the physical embedding

`(a+bη)+(c+dη)ξ ↦ (a+bη₊)+(c+dη₊)ξ`.
-/
def physicalRealEmbedding : CAPCoeff →+ ℝ where
  toFun coefficient :=
    expandingCoordinate (capRealFrequency coefficient) +
      (1 / 2 : ℝ) *
        expandingCoordinate (capXiFrequency coefficient)
  map_zero' := by
    simp [capRealFrequency, capXiFrequency,
      expandingCoordinate]
  map_add' left right := by
    simp [capRealFrequency, capXiFrequency,
      expandingCoordinate]
    ring

/-- Imaginary part of the physical embedding. -/
def physicalImagEmbedding : CAPCoeff →+ ℝ where
  toFun coefficient :=
    (Real.sqrt 3 / 2) *
      expandingCoordinate (capXiFrequency coefficient)
  map_zero' := by
    simp [capXiFrequency, expandingCoordinate]
  map_add' left right := by
    simp [capXiFrequency, expandingCoordinate]
    ring

/--
Real part of the internal/star embedding obtained from
`η ↦ η₋` and `ξ ↦ ξ⁵`.
-/
def internalRealEmbedding : CAPCoeff →+ ℝ where
  toFun coefficient :=
    contractingCoordinate (capRealFrequency coefficient) +
      (1 / 2 : ℝ) *
        contractingCoordinate (capXiFrequency coefficient)
  map_zero' := by
    simp [capRealFrequency, capXiFrequency,
      contractingCoordinate]
  map_add' left right := by
    simp [capRealFrequency, capXiFrequency,
      contractingCoordinate]
    ring

/-- Imaginary part of the internal/star embedding. -/
def internalImagEmbedding : CAPCoeff →+ ℝ where
  toFun coefficient :=
    -(Real.sqrt 3 / 2) *
      contractingCoordinate (capXiFrequency coefficient)
  map_zero' := by
    simp [capXiFrequency, contractingCoordinate]
  map_add' left right := by
    simp [capXiFrequency, contractingCoordinate]
    ring

/--
The BGS Minkowski embedding in real coordinates:

`(Re z, Im z, Re z⋆, Im z⋆)`.
-/
def capMinkowskiEmbedding :
    CAPCoeff →+ CAPMinkowskiSpace where
  toFun coefficient :=
    ![physicalRealEmbedding coefficient,
      physicalImagEmbedding coefficient,
      internalRealEmbedding coefficient,
      internalImagEmbedding coefficient]
  map_zero' := by
    ext index
    fin_cases index <;> simp
  map_add' left right := by
    ext index
    fin_cases index <;> simp

/-- Explicit four-real-coordinate formula for an integral CAP coefficient. -/
theorem capMinkowskiEmbedding_capMk
    (a b c d : ℤ) :
    capMinkowskiEmbedding (capMk a b c d) =
      ![
        (a : ℝ) + (b : ℝ) * etaReal +
          (1 / 2 : ℝ) *
            ((c : ℝ) + (d : ℝ) * etaReal),
        (Real.sqrt 3 / 2) *
          ((c : ℝ) + (d : ℝ) * etaReal),
        (a : ℝ) + (b : ℝ) * etaConjReal +
          (1 / 2 : ℝ) *
            ((c : ℝ) + (d : ℝ) * etaConjReal),
        -(Real.sqrt 3 / 2) *
          ((c : ℝ) + (d : ℝ) * etaConjReal)
      ] := by
  ext index
  fin_cases index <;>
    simp [capMinkowskiEmbedding,
      physicalRealEmbedding, physicalImagEmbedding,
      internalRealEmbedding, internalImagEmbedding,
      capRealFrequency, capXiFrequency,
      expandingCoordinate, contractingCoordinate,
      capMk]

@[simp] theorem capMinkowskiEmbedding_apply_zero
    (coefficient : CAPCoeff) :
    capMinkowskiEmbedding coefficient 0 =
      physicalRealEmbedding coefficient := rfl

@[simp] theorem capMinkowskiEmbedding_apply_one
    (coefficient : CAPCoeff) :
    capMinkowskiEmbedding coefficient 1 =
      physicalImagEmbedding coefficient := rfl

@[simp] theorem capMinkowskiEmbedding_apply_two
    (coefficient : CAPCoeff) :
    capMinkowskiEmbedding coefficient 2 =
      internalRealEmbedding coefficient := rfl

@[simp] theorem capMinkowskiEmbedding_apply_three
    (coefficient : CAPCoeff) :
    capMinkowskiEmbedding coefficient 3 =
      internalImagEmbedding coefficient := rfl

/-- The four-real-coordinate Minkowski embedding loses no CAP coefficient. -/
theorem capMinkowskiEmbedding_injective :
    Function.Injective capMinkowskiEmbedding := by
  suffices hkernel :
      ∀ coefficient : CAPCoeff,
        capMinkowskiEmbedding coefficient = 0 →
          coefficient = 0 by
    intro left right heq
    have hsub :
        capMinkowskiEmbedding (left - right) = 0 := by
      rw [map_sub, heq, sub_self]
    exact sub_eq_zero.mp (hkernel (left - right) hsub)
  intro coefficient hzero
  have hphysicalImag :
      (Real.sqrt 3 / 2) *
          expandingCoordinate
            (capXiFrequency coefficient) = 0 := by
    have hcomponent := congrFun hzero 1
    simpa [capMinkowskiEmbedding,
      physicalImagEmbedding] using hcomponent
  have hinternalImag :
      -(Real.sqrt 3 / 2) *
          contractingCoordinate
            (capXiFrequency coefficient) = 0 := by
    have hcomponent := congrFun hzero 3
    simpa [capMinkowskiEmbedding,
      internalImagEmbedding] using hcomponent
  have hsqrtThree :
      Real.sqrt 3 / 2 ≠ 0 := by
    positivity
  have hxiExp :
      expandingCoordinate
          (capXiFrequency coefficient) = 0 :=
    (mul_eq_zero.mp hphysicalImag).resolve_left
      hsqrtThree
  have hxiCon :
      contractingCoordinate
          (capXiFrequency coefficient) = 0 := by
    apply (mul_eq_zero.mp hinternalImag).resolve_left
    exact neg_ne_zero.mpr hsqrtThree
  have hxiFrequency :
      capXiFrequency coefficient = 0 := by
    apply
      (minkowskiEnergy_eq_zero_iff
        (capXiFrequency coefficient)).mp
    simp [minkowskiEnergy, hxiExp, hxiCon]
  have hphysicalReal :
      expandingCoordinate
          (capRealFrequency coefficient) = 0 := by
    have hcomponent := congrFun hzero 0
    simp only [capMinkowskiEmbedding_apply_zero,
      Pi.zero_apply] at hcomponent
    simpa [physicalRealEmbedding, hxiExp] using
      hcomponent
  have hinternalReal :
      contractingCoordinate
          (capRealFrequency coefficient) = 0 := by
    have hcomponent := congrFun hzero 2
    simp only [capMinkowskiEmbedding_apply_two,
      Pi.zero_apply] at hcomponent
    simpa [internalRealEmbedding, hxiCon] using
      hcomponent
  have hrealFrequency :
      capRealFrequency coefficient = 0 := by
    apply
      (minkowskiEnergy_eq_zero_iff
        (capRealFrequency coefficient)).mp
    simp [minkowskiEnergy, hphysicalReal,
      hinternalReal]
  rcases coefficient with
    ⟨⟨a, b⟩, ⟨c, d⟩⟩
  simp only [capRealFrequency, capXiFrequency,
    Prod.mk_eq_zero] at hrealFrequency hxiFrequency
  rcases hrealFrequency with ⟨rfl, rfl⟩
  rcases hxiFrequency with ⟨rfl, rfl⟩
  rfl

/-! ## The published rank-four basis map -/

/-- Integral coefficient vectors in the published basis order. -/
abbrev CAPPublishedCoordinates :=
  Fin 4 → ℤ

/--
The published basis map

`(m₀,m₁,m₂,m₃) ↦ m₀φ + m₁ + m₂φξ + m₃ξ`.
-/
def publishedCAPCoeff :
    CAPPublishedCoordinates →+ CAPCoeff where
  toFun coordinates :=
    capMk
      (-coordinates 0 + coordinates 1)
      (coordinates 0)
      (-coordinates 2 + coordinates 3)
      (coordinates 2)
  map_zero' := by
    rfl
  map_add' left right := by
    ext <;> simp [capMk] <;> omega

/--
The coordinate definition is exactly the source's published basis formula.
-/
theorem publishedCAPCoeff_eq_basis_sum
    (coordinates : CAPPublishedCoordinates) :
    publishedCAPCoeff coordinates =
      coordinates 0 • capPhi +
        coordinates 1 • 1 +
        coordinates 2 • (capPhi * capXi) +
        coordinates 3 • capXi := by
  have hone :
      (1 : CAPCoeff) = capMk 1 0 0 0 := by
    rfl
  have hphiXi :
      capPhi * capXi =
        capMk 0 0 (-1) 1 := by
    rfl
  rw [hphiXi, capPhi_coordinates,
    capXi_coordinates, hone]
  ext <;> simp [publishedCAPCoeff, capMk]

@[simp] theorem publishedCAPCoeff_re_re
    (coordinates : CAPPublishedCoordinates) :
    (publishedCAPCoeff coordinates).re.re =
      -coordinates 0 + coordinates 1 := by
  rfl

@[simp] theorem publishedCAPCoeff_re_im
    (coordinates : CAPPublishedCoordinates) :
    (publishedCAPCoeff coordinates).re.im =
      coordinates 0 := by
  rfl

@[simp] theorem publishedCAPCoeff_im_re
    (coordinates : CAPPublishedCoordinates) :
    (publishedCAPCoeff coordinates).im.re =
      -coordinates 2 + coordinates 3 := by
  rfl

@[simp] theorem publishedCAPCoeff_im_im
    (coordinates : CAPPublishedCoordinates) :
    (publishedCAPCoeff coordinates).im.im =
      coordinates 2 := by
  rfl

/-- The four published integral basis coordinates are unique. -/
theorem publishedCAPCoeff_injective :
    Function.Injective publishedCAPCoeff := by
  intro left right heq
  have h0 :
      left 0 = right 0 := by
    simpa using congrArg
      (fun coefficient : CAPCoeff =>
        coefficient.re.im) heq
  have h2 :
      left 2 = right 2 := by
    simpa using congrArg
      (fun coefficient : CAPCoeff =>
        coefficient.im.im) heq
  have h1 :
      left 1 = right 1 := by
    have hre := congrArg
      (fun coefficient : CAPCoeff =>
        coefficient.re.re) heq
    simp only [publishedCAPCoeff_re_re] at hre
    omega
  have h3 :
      left 3 = right 3 := by
    have him := congrArg
      (fun coefficient : CAPCoeff =>
        coefficient.im.re) heq
    simp only [publishedCAPCoeff_im_re] at him
    omega
  funext index
  fin_cases index
  · exact h0
  · exact h1
  · exact h2
  · exact h3

/--
Explicit inverse from the native CAP coordinates

`(a,b,c,d)` to the published basis coordinates

`(b,a+b,d,c+d)`.
-/
def publishedCAPCoordinates :
    CAPCoeff →+ CAPPublishedCoordinates where
  toFun coefficient :=
    ![
      coefficient.re.im,
      coefficient.re.re + coefficient.re.im,
      coefficient.im.im,
      coefficient.im.re + coefficient.im.im
    ]
  map_zero' := by
    ext index
    fin_cases index <;> simp
  map_add' left right := by
    ext index
    fin_cases index
    · simp
    · simp
      abel
    · simp
    · simp
      abel

@[simp] theorem publishedCAPCoeff_publishedCAPCoordinates
    (coefficient : CAPCoeff) :
    publishedCAPCoeff
        (publishedCAPCoordinates coefficient) =
      coefficient := by
  rcases coefficient with
    ⟨⟨a, b⟩, ⟨c, d⟩⟩
  ext <;> simp [publishedCAPCoordinates]

@[simp] theorem publishedCAPCoordinates_publishedCAPCoeff
    (coordinates : CAPPublishedCoordinates) :
    publishedCAPCoordinates
        (publishedCAPCoeff coordinates) =
      coordinates := by
  ext index
  fin_cases index <;>
    simp [publishedCAPCoordinates]

/-- The four published BGS generators form an additive basis of `CAPCoeff`. -/
def publishedCAPCoeffAddEquiv :
    CAPPublishedCoordinates ≃+ CAPCoeff where
  toFun := publishedCAPCoeff
  invFun := publishedCAPCoordinates
  left_inv :=
    publishedCAPCoordinates_publishedCAPCoeff
  right_inv :=
    publishedCAPCoeff_publishedCAPCoordinates
  map_add' := map_add publishedCAPCoeff

/-- The published BGS basis spans every integral CAP coefficient. -/
theorem publishedCAPCoeff_surjective :
    Function.Surjective publishedCAPCoeff :=
  publishedCAPCoeffAddEquiv.surjective

/-- The published integral basis followed by the Minkowski embedding. -/
def publishedMinkowskiMap :
    CAPPublishedCoordinates →+
      CAPMinkowskiSpace :=
  capMinkowskiEmbedding.comp publishedCAPCoeff

/-- The published BGS basis really is an integral rank-four embedding. -/
theorem publishedMinkowskiMap_injective :
    Function.Injective publishedMinkowskiMap :=
  capMinkowskiEmbedding_injective.comp
    publishedCAPCoeff_injective

/-- The exact additive subgroup generated by the published BGS basis. -/
def capMinkowskiLattice :
    AddSubgroup CAPMinkowskiSpace :=
  AddMonoidHom.range publishedMinkowskiMap

/--
Because the published basis spans all of `CAPCoeff`, the concrete lattice is
exactly the range of the integral CAP Minkowski embedding.
-/
theorem capMinkowskiLattice_eq_range_capMinkowskiEmbedding :
    capMinkowskiLattice =
      AddMonoidHom.range capMinkowskiEmbedding := by
  ext point
  constructor
  · rintro ⟨coordinates, rfl⟩
    exact ⟨publishedCAPCoeff coordinates, rfl⟩
  · rintro ⟨coefficient, rfl⟩
    exact
      ⟨publishedCAPCoordinates coefficient,
        by
          change
            capMinkowskiEmbedding
                (publishedCAPCoeff
                  (publishedCAPCoordinates coefficient)) =
              capMinkowskiEmbedding coefficient
          rw [publishedCAPCoeff_publishedCAPCoordinates]⟩

theorem mem_capMinkowskiLattice_iff
    (point : CAPMinkowskiSpace) :
    point ∈ capMinkowskiLattice ↔
      ∃ coordinates : CAPPublishedCoordinates,
        point = publishedMinkowskiMap coordinates := by
  constructor
  · rintro ⟨coordinates, rfl⟩
    exact ⟨coordinates, rfl⟩
  · rintro ⟨coordinates, rfl⟩
    exact ⟨coordinates, rfl⟩

/--
The algebraic quotient by the concrete rank-four CAP Minkowski lattice.

The topological MEF identification is deliberately not asserted here.
-/
abbrev CAPAlgebraicTorus :=
  CAPMinkowskiSpace ⧸ capMinkowskiLattice

/-- The canonical algebraic quotient map. -/
def capAlgebraicTorusMk :
    CAPMinkowskiSpace →+ CAPAlgebraicTorus :=
  QuotientAddGroup.mk' capMinkowskiLattice

/-! ## Exact normalized-dual pairing -/

/--
Integral pairing underlying the projected dual
`(2i/√15)ℤ[ξ,φ]`.

For `x=u+vξ` and `y=p+qξ`, this is the `η` coefficient of `pv-qu`.
It is the algebraic value of the full four-dimensional Minkowski dot
product after the physical normalized quarter-turn.
-/
def normalizedDualPairing
    (dual direct : CAPCoeff) : ℤ :=
  (dual.re * direct.im -
      dual.im * direct.re).im

/-- Four-coordinate formula for the normalized CAP dual pairing. -/
@[simp] theorem normalizedDualPairing_capMk
    (e f g h a b c d : ℤ) :
    normalizedDualPairing
        (capMk e f g h)
        (capMk a b c d) =
      e * d + f * c + 3 * f * d -
        (g * b + h * a + 3 * h * b) := by
  simp [normalizedDualPairing, capMk]

theorem normalizedDualPairing_add_direct
    (dual left right : CAPCoeff) :
    normalizedDualPairing dual (left + right) =
      normalizedDualPairing dual left +
        normalizedDualPairing dual right := by
  simp [normalizedDualPairing]
  ring

theorem normalizedDualPairing_add_dual
    (left right direct : CAPCoeff) :
    normalizedDualPairing (left + right) direct =
      normalizedDualPairing left direct +
        normalizedDualPairing right direct := by
  simp [normalizedDualPairing]
  ring

/-- Every normalized Fourier coefficient defines an integral additive form. -/
def normalizedDualIntegralForm
    (dual : CAPCoeff) : CAPCoeff →+ ℤ where
  toFun direct := normalizedDualPairing dual direct
  map_zero' := by simp [normalizedDualPairing]
  map_add' := normalizedDualPairing_add_direct dual

/--
The full four-dimensional real covector whose physical projection is the
normalized Fourier vector `(2i/√15)y`.
-/
def normalizedDualMinkowskiForm
    (dual : CAPCoeff) :
    CAPMinkowskiSpace →+ ℝ where
  toFun point :=
    (2 / Real.sqrt 15) *
      (-physicalImagEmbedding dual * point 0 +
        physicalRealEmbedding dual * point 1 -
        internalImagEmbedding dual * point 2 +
        internalRealEmbedding dual * point 3)
  map_zero' := by simp
  map_add' left right := by
    simp
    ring

/--
The real Minkowski covector evaluates on an embedded direct coefficient as
the cast of the exact integral normalized-dual pairing.
-/
theorem normalizedDualMinkowskiForm_embedding
    (dual direct : CAPCoeff) :
    normalizedDualMinkowskiForm dual
        (capMinkowskiEmbedding direct) =
      (normalizedDualPairing dual direct : ℝ) := by
  rcases dual with ⟨⟨e, f⟩, ⟨g, h⟩⟩
  rcases direct with ⟨⟨a, b⟩, ⟨c, d⟩⟩
  have hsqrtThreeSq :
      (Real.sqrt 3) ^ 2 = 3 := by
    norm_num
  have hsqrtFiveSq :
      (Real.sqrt 5) ^ 2 = 5 := by
    norm_num
  have hsqrtFifteen :
      Real.sqrt 15 =
        Real.sqrt 3 * Real.sqrt 5 := by
    rw [show (15 : ℝ) = 3 * 5 by norm_num,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
  have hsqrtThreeNe :
      Real.sqrt 3 ≠ 0 := by
    positivity
  have hsqrtFiveNe :
      Real.sqrt 5 ≠ 0 := by
    positivity
  change
    normalizedDualMinkowskiForm (capMk e f g h)
        (capMinkowskiEmbedding (capMk a b c d)) =
      (normalizedDualPairing (capMk e f g h)
        (capMk a b c d) : ℝ)
  rw [normalizedDualPairing_capMk]
  simp only [normalizedDualMinkowskiForm,
    AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    capMinkowskiEmbedding_apply_zero,
    capMinkowskiEmbedding_apply_one,
    capMinkowskiEmbedding_apply_two,
    capMinkowskiEmbedding_apply_three,
    physicalRealEmbedding, physicalImagEmbedding,
    internalRealEmbedding, internalImagEmbedding,
    capRealFrequency, capXiFrequency,
    expandingCoordinate, contractingCoordinate,
    etaReal, etaConjReal,
    capMk_re_re, capMk_re_im,
    capMk_im_re, capMk_im_im,
    Int.cast_sub,
    Int.cast_add, Int.cast_mul, Int.cast_ofNat]
  rw [hsqrtFifteen]
  field_simp [hsqrtThreeNe, hsqrtFiveNe]
  ring_nf at hsqrtThreeSq hsqrtFiveSq ⊢

/-- Reduction of a real additive value modulo the unit period. -/
def realModOne :
    ℝ →+ AddCircle (1 : ℝ) :=
  QuotientAddGroup.mk'
    (AddSubgroup.zmultiples (1 : ℝ))

/-- The ambient normalized Fourier character before quotient descent. -/
def normalizedDualAmbientCharacter
    (dual : CAPCoeff) :
    CAPMinkowskiSpace →+
      AddCircle (1 : ℝ) :=
  realModOne.comp
    (normalizedDualMinkowskiForm dual)

/--
Every normalized Fourier character kills the concrete CAP Minkowski
lattice.  This is the exact character-descent statement.
-/
theorem capMinkowskiLattice_le_normalizedDualAmbientCharacter_ker
    (dual : CAPCoeff) :
    capMinkowskiLattice ≤
      (normalizedDualAmbientCharacter dual).ker := by
  intro point hpoint
  rcases hpoint with ⟨coordinates, rfl⟩
  change
    realModOne
      (normalizedDualMinkowskiForm dual
        (publishedMinkowskiMap coordinates)) = 0
  change
    realModOne
      (normalizedDualMinkowskiForm dual
        (capMinkowskiEmbedding
          (publishedCAPCoeff coordinates))) = 0
  rw [normalizedDualMinkowskiForm_embedding]
  apply
    (QuotientAddGroup.eq_zero_iff
      (normalizedDualPairing dual
        (publishedCAPCoeff coordinates) : ℝ)).2
  exact
    ⟨normalizedDualPairing dual
        (publishedCAPCoeff coordinates),
      by simp⟩

/--
The normalized Fourier character descended to the algebraic CAP torus.

This construction uses only the exact BGS lattice and dual pairing.  It
does not identify the quotient with the Hat-hull MEF.
-/
def normalizedDualTorusCharacter
    (dual : CAPCoeff) :
    CAPAlgebraicTorus →+
      AddCircle (1 : ℝ) :=
  QuotientAddGroup.lift capMinkowskiLattice
    (normalizedDualAmbientCharacter dual)
    (capMinkowskiLattice_le_normalizedDualAmbientCharacter_ker
      dual)

@[simp] theorem normalizedDualTorusCharacter_mk
    (dual : CAPCoeff)
    (point : CAPMinkowskiSpace) :
    normalizedDualTorusCharacter dual
        (capAlgebraicTorusMk point) =
      normalizedDualAmbientCharacter dual point := by
  rfl

/--
The physical projection of the dual index used by this pairing is exactly
the already formalized BGS embedding `(2i/√15)y`.
-/
theorem normalizedDual_physical_projection
    (dual : CAPCoeff) :
    normalizedFourierEmbedding dual =
      normalizedFourierScale *
        physicalCAPCoeff dual :=
  rfl

/--
The integral normalized-dual pairing is nondegenerate in its Fourier
index.  Thus distinct algebraic indices cannot define the same integral
form on the CAP coefficient module.
-/
theorem normalizedDualIntegralForm_injective :
    Function.Injective normalizedDualIntegralForm := by
  intro left right heq
  rcases left with ⟨⟨e, f⟩, ⟨g, h⟩⟩
  rcases right with ⟨⟨e', f'⟩, ⟨g', h'⟩⟩
  have hf :
      f = f' := by
    have hvalue := DFunLike.congr_fun heq
      (capMk 0 0 1 0)
    change
      normalizedDualPairing (capMk e f g h)
          (capMk 0 0 1 0) =
        normalizedDualPairing (capMk e' f' g' h')
          (capMk 0 0 1 0) at hvalue
    simpa using hvalue
  have he :
      e = e' := by
    have hvalue := DFunLike.congr_fun heq
      (capMk 0 0 0 1)
    change
      normalizedDualPairing (capMk e f g h)
          (capMk 0 0 0 1) =
        normalizedDualPairing (capMk e' f' g' h')
          (capMk 0 0 0 1) at hvalue
    simp only [normalizedDualPairing_capMk] at hvalue
    omega
  have hh :
      h = h' := by
    have hvalue := DFunLike.congr_fun heq
      (capMk 1 0 0 0)
    change
      normalizedDualPairing (capMk e f g h)
          (capMk 1 0 0 0) =
        normalizedDualPairing (capMk e' f' g' h')
          (capMk 1 0 0 0) at hvalue
    simp only [normalizedDualPairing_capMk] at hvalue
    omega
  have hg :
      g = g' := by
    have hvalue := DFunLike.congr_fun heq
      (capMk 0 1 0 0)
    change
      normalizedDualPairing (capMk e f g h)
          (capMk 0 1 0 0) =
        normalizedDualPairing (capMk e' f' g' h')
          (capMk 0 1 0 0) at hvalue
    simp only [normalizedDualPairing_capMk] at hvalue
    omega
  simp [he, hf, hg, hh]

/--
On every published direct-lattice point, the real normalized Fourier
covector is exactly the real cast of an integer.  This is the concrete
algebraic descent condition for the corresponding torus character.
-/
theorem normalizedDualPairing_published_integral
    (dual : CAPCoeff)
    (coordinates : CAPPublishedCoordinates) :
    normalizedDualMinkowskiForm dual
        (publishedMinkowskiMap coordinates) =
      (normalizedDualPairing dual
        (publishedCAPCoeff coordinates) : ℝ) := by
  exact
    normalizedDualMinkowskiForm_embedding
      dual (publishedCAPCoeff coordinates)

end

end CAPMinkowskiTorus
end HatHull
end EEPRH
