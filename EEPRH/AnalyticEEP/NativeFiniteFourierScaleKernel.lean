import EEPRH.AnalyticEEP.NativeSpectralParameterPlane

/-!
# Finite native Fourier scale kernels

This module supplies an exact finite Fourier/Poisson model on cyclic Hat-scale
approximants.  Its phase values live in the intrinsic spectral parameter plane

`(Hat.Coeff ℝ)[ι] / (ι² + 1)`,

not in Mathlib's complex carrier.  The character

`cos θ + ι sin θ`

therefore retains the independent Hat coordinate `η` even though the finite
characters themselves lie on the phase-only scalar line.

For every positive cycle length `N` we prove:

* exact multiplication and phase-conjugation laws for the native characters;
* exact character orthogonality;
* the Fourier exchange of the delta and constant scale kernels; and
* a finite self-dual Poisson kernel fixed by normalized Fourier transform
  (equivalently, an eigenvector of the raw transform with eigenvalue `√N`).

This is a finite identity only.  It neither assumes nor proves an infinite
theta functional equation, analytic continuation, Gamma, zeta, Xi, or RH.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeFiniteFourierScaleKernel

open scoped BigOperators QuadraticAlgebra
open NativeSpectralParameterPlane

noncomputable section

/-- Embed one real scalar in the phase-independent line of the native plane. -/
def realScalar (value : ℝ) : ParameterPlane :=
  mk4 value 0 0 0

/-- First intrinsic coordinate, bundled as an additive map. -/
def coord00AddHom : ParameterPlane →+ ℝ where
  toFun := coord00
  map_zero' := rfl
  map_add' := fun _ _ => rfl

/-- Second intrinsic coordinate, bundled as an additive map. -/
def coord01AddHom : ParameterPlane →+ ℝ where
  toFun := coord01
  map_zero' := rfl
  map_add' := fun _ _ => rfl

/-- Third intrinsic coordinate, bundled as an additive map. -/
def coord10AddHom : ParameterPlane →+ ℝ where
  toFun := coord10
  map_zero' := rfl
  map_add' := fun _ _ => rfl

/-- Fourth intrinsic coordinate, bundled as an additive map. -/
def coord11AddHom : ParameterPlane →+ ℝ where
  toFun := coord11
  map_zero' := rfl
  map_add' := fun _ _ => rfl

@[simp] theorem coord00AddHom_apply (value : ParameterPlane) :
    coord00AddHom value = coord00 value := rfl

@[simp] theorem coord01AddHom_apply (value : ParameterPlane) :
    coord01AddHom value = coord01 value := rfl

@[simp] theorem coord10AddHom_apply (value : ParameterPlane) :
    coord10AddHom value = coord10 value := rfl

@[simp] theorem coord11AddHom_apply (value : ParameterPlane) :
    coord11AddHom value = coord11 value := rfl

@[simp]
theorem realScalar_zero :
    realScalar 0 = 0 := by
  ext <;> simp [realScalar]

@[simp]
theorem realScalar_one :
    realScalar 1 = 1 := by
  ext <;> simp [realScalar]

@[simp]
theorem realScalar_add
    (left right : ℝ) :
    realScalar (left + right) =
      realScalar left + realScalar right := by
  ext <;> simp [realScalar]

theorem realScalar_natCast
    (value : ℕ) :
    realScalar value = (value : ParameterPlane) := by
  ext <;> simp [realScalar]

@[simp]
theorem realScalar_eq_smul_one
    (value : ℝ) :
    realScalar value =
      value • (1 : ParameterPlane) := by
  ext <;> simp [realScalar]

@[simp]
theorem realScalar_mul
    (left right : ℝ) :
    fold (realScalar left) (realScalar right) =
      realScalar (left * right) := by
  simp [realScalar, fold_mk4_mk4]

@[simp]
theorem phaseConj_realScalar
    (value : ℝ) :
    phaseConj (realScalar value) =
      realScalar value := by
  simp [realScalar]

/-- One angular step on a cycle of length `cycle`. -/
def phaseStep
    (cycle frequency : ℕ) :
    ℝ :=
  2 * Real.pi * frequency / cycle

/-- The phase accumulated at a finite scale position. -/
def phaseAngle
    (cycle frequency position : ℕ) :
    ℝ :=
  phaseStep cycle frequency * position

/--
Native cyclic character in the EEP spectral parameter plane.

Only the phase coordinates are used; both Hat coordinates remain available
to coefficients multiplied by this character.
-/
def phaseCharacter
    (cycle frequency position : ℕ) :
    ParameterPlane :=
  mk4
    (Real.cos (phaseAngle cycle frequency position))
    0
    (Real.sin (phaseAngle cycle frequency position))
    0

@[simp]
theorem phaseCharacter_zero_frequency
    (cycle position : ℕ) :
    phaseCharacter cycle 0 position = 1 := by
  ext <;> simp [phaseCharacter, phaseAngle, phaseStep]

@[simp]
theorem phaseCharacter_zero_position
    (cycle frequency : ℕ) :
    phaseCharacter cycle frequency 0 = 1 := by
  ext <;> simp [phaseCharacter, phaseAngle]

/-- Character multiplication adds frequency before cyclic reduction. -/
theorem phaseCharacter_add_frequency
    (cycle left right position : ℕ) :
    fold
        (phaseCharacter cycle left position)
        (phaseCharacter cycle right position) =
      phaseCharacter cycle (left + right) position := by
  rw [phaseCharacter, phaseCharacter, phaseCharacter,
    fold_mk4_mk4]
  apply ext4
  · simp only [coord00_mk4]
    ring_nf
    rw [← Real.cos_add]
    congr 1
    simp only [phaseAngle, phaseStep]
    push_cast
    ring
  · simp
  · simp only [coord10_mk4]
    rw [show
      Real.cos (phaseAngle cycle left position) *
            Real.sin (phaseAngle cycle right position) -
          0 * 0 +
          Real.sin (phaseAngle cycle left position) *
            Real.cos (phaseAngle cycle right position) -
          0 * 0 =
        Real.sin (phaseAngle cycle left position) *
            Real.cos (phaseAngle cycle right position) +
          Real.cos (phaseAngle cycle left position) *
            Real.sin (phaseAngle cycle right position) by ring]
    rw [← Real.sin_add]
    congr 1
    simp only [phaseAngle, phaseStep]
    push_cast
    ring
  · simp

/-- Phase conjugation reverses the sign of the character's phase coordinate. -/
theorem phaseConj_phaseCharacter
    (cycle frequency position : ℕ) :
    phaseConj (phaseCharacter cycle frequency position) =
      mk4
        (Real.cos (phaseAngle cycle frequency position))
        0
        (-Real.sin (phaseAngle cycle frequency position))
        0 := by
  simp [phaseCharacter]

/-- Every native cyclic character has unit outer phase norm. -/
theorem phaseNorm_phaseCharacter
    (cycle frequency position : ℕ) :
    phaseNorm (phaseCharacter cycle frequency position) =
      Hat.mk 1 0 := by
  rw [phaseCharacter, phaseNorm_mk4]
  ext
  · simpa [pow_two, add_comm] using
      Real.sin_sq_add_cos_sq
        (phaseAngle cycle frequency position)
  · simp

/-- Character times its phase conjugate is exactly one in the native plane. -/
theorem fold_phaseConj_phaseCharacter_self
    (cycle frequency position : ℕ) :
    fold
        (phaseConj (phaseCharacter cycle frequency position))
        (phaseCharacter cycle frequency position) =
      1 := by
  rw [fold_comm]
  rw [fold_phaseConj_eq_hatEmbed_phaseNorm]
  rw [phaseNorm_phaseCharacter]
  ext <;> simp [hatEmbed]

/--
When `left ≤ right`, the product of the left conjugate character and the
right character is the difference-frequency character.
-/
theorem fold_phaseConj_character_eq_sub
    {cycle left right position : ℕ}
    (hle : left ≤ right) :
    fold
        (phaseConj (phaseCharacter cycle left position))
        (phaseCharacter cycle right position) =
      phaseCharacter cycle (right - left) position := by
  rw [phaseConj_phaseCharacter, phaseCharacter,
    phaseCharacter, fold_mk4_mk4]
  apply ext4
  · simp only [coord00_mk4, zero_mul, mul_zero, sub_zero,
      neg_mul]
    rw [show
      Real.cos (phaseAngle cycle left position) *
            Real.cos (phaseAngle cycle right position) -
          -(Real.sin (phaseAngle cycle left position) *
            Real.sin (phaseAngle cycle right position)) +
          0 =
        Real.cos (phaseAngle cycle right position) *
            Real.cos (phaseAngle cycle left position) +
          Real.sin (phaseAngle cycle right position) *
            Real.sin (phaseAngle cycle left position) by ring]
    rw [← Real.cos_sub]
    congr 1
    simp only [phaseAngle, phaseStep]
    push_cast [Nat.cast_sub hle]
    ring
  · simp
  · simp only [coord10_mk4, zero_mul, mul_zero, sub_zero,
      neg_mul, zero_add]
    rw [show
      Real.cos (phaseAngle cycle left position) *
            Real.sin (phaseAngle cycle right position) +
          -(Real.sin (phaseAngle cycle left position) *
            Real.cos (phaseAngle cycle right position)) =
        Real.sin (phaseAngle cycle right position) *
            Real.cos (phaseAngle cycle left position) -
          Real.cos (phaseAngle cycle right position) *
            Real.sin (phaseAngle cycle left position) by ring]
    rw [← Real.sin_sub]
    congr 1
    simp only [phaseAngle, phaseStep]
    push_cast [Nat.cast_sub hle]
    ring
  · simp

/-- Sum one frequency over all positions of a positive finite cycle. -/
def characterSum
    (cycle frequency : ℕ) :
    ParameterPlane :=
  ∑ position : Fin cycle,
    phaseCharacter cycle frequency position.1

/-- The zero-frequency character sum is the cycle size. -/
theorem characterSum_zero
    (cycle : ℕ) :
    characterSum cycle 0 =
      realScalar cycle := by
  ext <;> simp [characterSum, realScalar]

/--
The real angular step of every nonzero reduced frequency lies strictly
between `0` and `2π`.
-/
theorem phaseStep_mem_fundamental
    {cycle frequency : ℕ}
    (hfrequency_pos : 0 < frequency)
    (hfrequency_lt : frequency < cycle) :
    0 < phaseStep cycle frequency ∧
      phaseStep cycle frequency < 2 * Real.pi := by
  have hcycle : 0 < cycle :=
    lt_trans hfrequency_pos hfrequency_lt
  have hpi : 0 < Real.pi := Real.pi_pos
  constructor
  · unfold phaseStep
    positivity
  · unfold phaseStep
    have hratio :
        (frequency : ℝ) / cycle < 1 := by
      rw [div_lt_one (by positivity : (0 : ℝ) < cycle)]
      exact_mod_cast hfrequency_lt
    calc
      2 * Real.pi * frequency / cycle =
          (2 * Real.pi) *
            ((frequency : ℝ) / cycle) := by ring
      _ < (2 * Real.pi) * 1 :=
        mul_lt_mul_of_pos_left hratio
          (by positivity)
      _ = 2 * Real.pi := by ring

/-- A reduced nonzero phase step is not an integral multiple of `2π`. -/
theorem phaseStep_not_period
    {cycle frequency : ℕ}
    (hfrequency_pos : 0 < frequency)
    (hfrequency_lt : frequency < cycle) :
    ∀ multiple : ℤ,
      phaseStep cycle frequency ≠
        multiple * (2 * Real.pi) := by
  obtain ⟨hstep_pos, hstep_lt⟩ :=
    phaseStep_mem_fundamental
      hfrequency_pos hfrequency_lt
  intro multiple heq
  have hcos :
      Real.cos (phaseStep cycle frequency) = 1 := by
    rw [heq]
    exact Real.cos_int_mul_two_pi multiple
  have hzero :
      phaseStep cycle frequency = 0 :=
    (Real.cos_eq_one_iff_of_lt_of_lt
      (by linarith [Real.two_pi_pos])
      hstep_lt).mp hcos
  linarith

/-- The terminal half-angle in the finite trigonometric sum is `frequency·π`. -/
theorem cycle_mul_phaseStep_div_two
    {cycle frequency : ℕ}
    (hcycle : 0 < cycle) :
    (cycle : ℝ) *
          phaseStep cycle frequency / 2 =
      frequency * Real.pi := by
  unfold phaseStep
  have hcycle_ne : (cycle : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hcycle)
  field_simp

/--
The finite sine-sum telescoping identity, proved directly over real
coordinates.  It is included here so that the native Fourier construction
does not import or pass through Mathlib's complex carrier.
-/
theorem sin_mul_sum_sin
    (count : ℕ) (step offset : ℝ) :
    Real.sin (step / 2) *
          ∑ index ∈ Finset.range count,
            Real.sin (step * index + offset) =
      Real.sin (count * step / 2) *
        Real.sin ((count - 1) * step / 2 + offset) := by
  apply mul_left_cancel₀
    (show (-2 : ℝ) ≠ 0 by simp)
  simp_rw [← mul_assoc, Finset.mul_sum]
  calc
    ∑ index ∈ Finset.range count,
        -2 * Real.sin (step / 2) *
          Real.sin (step * index + offset) =
      ∑ index ∈ Finset.range count,
        (Real.cos
            (step * (↑(index + 1) - 1 / 2) + offset) -
          Real.cos
            (-(step * (index - 1 / 2) + offset))) := by
      congr! 1 with index hindex
      rw [Real.cos_sub_cos]
      push_cast
      ring_nf
    _ =
      -2 * Real.sin (count * step / 2) *
        Real.sin ((count - 1) * step / 2 + offset) := by
      simp_rw [Real.cos_neg,
        Finset.sum_range_sub
          (fun index =>
            Real.cos
              (step * (index - 1 / 2) + offset)),
        Real.cos_sub_cos]
      ring_nf

/--
The finite cosine-sum telescoping identity, proved directly over real
coordinates.
-/
theorem sin_mul_sum_cos
    (count : ℕ) (step offset : ℝ) :
    Real.sin (step / 2) *
          ∑ index ∈ Finset.range count,
            Real.cos (step * index + offset) =
      Real.sin (count * step / 2) *
        Real.cos ((count - 1) * step / 2 + offset) := by
  apply mul_left_cancel₀
    (show (2 : ℝ) ≠ 0 by simp)
  simp_rw [← mul_assoc, Finset.mul_sum]
  calc
    ∑ index ∈ Finset.range count,
        2 * Real.sin (step / 2) *
          Real.cos (step * index + offset) =
      ∑ index ∈ Finset.range count,
        (Real.sin
            (step * (↑(index + 1) - 1 / 2) + offset) -
          Real.sin
            (step * (index - 1 / 2) + offset)) := by
      congr! 1 with index hindex
      rw [Real.sin_sub_sin]
      push_cast
      ring_nf
    _ =
      2 * Real.sin (count * step / 2) *
        Real.cos ((count - 1) * step / 2 + offset) := by
      simp_rw [Finset.sum_range_sub
          (fun index =>
            Real.sin
              (step * (index - 1 / 2) + offset)),
        Real.sin_sub_sin]
      ring_nf

/-- The cosine coordinate of a reduced nonzero character sums to zero. -/
theorem sum_cos_phaseAngle_eq_zero
    {cycle frequency : ℕ}
    (hfrequency_pos : 0 < frequency)
    (hfrequency_lt : frequency < cycle) :
    (∑ position ∈ Finset.range cycle,
      Real.cos
        (phaseAngle cycle frequency position)) =
      0 := by
  have hcycle : 0 < cycle :=
    lt_trans hfrequency_pos hfrequency_lt
  obtain ⟨hstep_pos, hstep_lt⟩ :=
    phaseStep_mem_fundamental
      hfrequency_pos hfrequency_lt
  have hhalf_pos :
      0 < phaseStep cycle frequency / 2 := by
    linarith
  have hhalf_lt :
      phaseStep cycle frequency / 2 < Real.pi := by
    linarith
  have hsin_ne :
      Real.sin
          (phaseStep cycle frequency / 2) ≠ 0 :=
    ne_of_gt
      (Real.sin_pos_of_pos_of_lt_pi
        hhalf_pos hhalf_lt)
  have hproduct :=
    sin_mul_sum_cos
      cycle (phaseStep cycle frequency) 0
  have hproduct_zero :
      Real.sin
          (phaseStep cycle frequency / 2) *
        (∑ position ∈ Finset.range cycle,
          Real.cos
            (phaseStep cycle frequency * position + 0)) =
        0 := by
    rw [hproduct,
      cycle_mul_phaseStep_div_two hcycle]
    simp [Real.sin_nat_mul_pi]
  have hsum_zero :=
    (mul_eq_zero.mp hproduct_zero).resolve_left hsin_ne
  simpa [phaseAngle] using hsum_zero

/-- The sine coordinate of a reduced nonzero character sums to zero. -/
theorem sum_sin_phaseAngle_eq_zero
    {cycle frequency : ℕ}
    (hfrequency_pos : 0 < frequency)
    (hfrequency_lt : frequency < cycle) :
    (∑ position ∈ Finset.range cycle,
      Real.sin
        (phaseAngle cycle frequency position)) =
      0 := by
  have hcycle : 0 < cycle :=
    lt_trans hfrequency_pos hfrequency_lt
  obtain ⟨hstep_pos, hstep_lt⟩ :=
    phaseStep_mem_fundamental
      hfrequency_pos hfrequency_lt
  have hhalf_pos :
      0 < phaseStep cycle frequency / 2 := by
    linarith
  have hhalf_lt :
      phaseStep cycle frequency / 2 < Real.pi := by
    linarith
  have hsin_ne :
      Real.sin
          (phaseStep cycle frequency / 2) ≠ 0 :=
    ne_of_gt
      (Real.sin_pos_of_pos_of_lt_pi
        hhalf_pos hhalf_lt)
  have hproduct :=
    sin_mul_sum_sin
      cycle (phaseStep cycle frequency) 0
  have hproduct_zero :
      Real.sin
          (phaseStep cycle frequency / 2) *
        (∑ position ∈ Finset.range cycle,
          Real.sin
            (phaseStep cycle frequency * position + 0)) =
        0 := by
    rw [hproduct,
      cycle_mul_phaseStep_div_two hcycle]
    simp [Real.sin_nat_mul_pi]
  have hsum_zero :=
    (mul_eq_zero.mp hproduct_zero).resolve_left hsin_ne
  simpa [phaseAngle] using hsum_zero

/-- Exact nonzero-frequency character cancellation in the native EEP plane. -/
theorem characterSum_eq_zero
    {cycle frequency : ℕ}
    (hfrequency_pos : 0 < frequency)
    (hfrequency_lt : frequency < cycle) :
    characterSum cycle frequency = 0 := by
  unfold characterSum
  apply ext4
  · change
      coord00AddHom
          (∑ position : Fin cycle,
            phaseCharacter cycle frequency position.1) =
        0
    rw [map_sum]
    simp only [coord00AddHom_apply, phaseCharacter,
      coord00_mk4]
    exact
      (Fin.sum_univ_eq_sum_range
        (fun position =>
          Real.cos
            (phaseAngle cycle frequency position))
        cycle).trans
        (sum_cos_phaseAngle_eq_zero
          hfrequency_pos hfrequency_lt)
  · change
      coord01AddHom
          (∑ position : Fin cycle,
            phaseCharacter cycle frequency position.1) =
        0
    rw [map_sum]
    simp [phaseCharacter]
  · change
      coord10AddHom
          (∑ position : Fin cycle,
            phaseCharacter cycle frequency position.1) =
        0
    rw [map_sum]
    simp only [coord10AddHom_apply, phaseCharacter,
      coord10_mk4]
    exact
      (Fin.sum_univ_eq_sum_range
        (fun position =>
          Real.sin
            (phaseAngle cycle frequency position))
        cycle).trans
        (sum_sin_phaseAngle_eq_zero
          hfrequency_pos hfrequency_lt)
  · change
      coord11AddHom
          (∑ position : Fin cycle,
            phaseCharacter cycle frequency position.1) =
        0
    rw [map_sum]
    simp [phaseCharacter]

/-- Inner character sum on a positive finite cyclic scale approximant. -/
def characterPairing
    {cycle : ℕ}
    (left right : Fin cycle) :
    ParameterPlane :=
  ∑ position : Fin cycle,
    fold
      (phaseConj
        (phaseCharacter cycle left.1 position.1))
      (phaseCharacter cycle right.1 position.1)

/-- Exact finite character orthogonality in the native parameter plane. -/
theorem characterPairing_eq
    {cycle : ℕ}
    (left right : Fin cycle) :
    characterPairing left right =
      if left = right then realScalar cycle else 0 := by
  by_cases heq : left = right
  · subst right
    rw [if_pos rfl]
    apply ext4 <;>
      simp [characterPairing,
        fold_phaseConj_phaseCharacter_self,
        realScalar, coord00, coord01, coord10,
        coord11]
  · rw [if_neg heq]
    rcases lt_or_gt_of_ne
      (show left.1 ≠ right.1 from
        fun hval => heq (Fin.ext hval)) with
      hleft | hright
    · change
        (∑ position : Fin cycle,
          fold
            (phaseConj
              (phaseCharacter cycle left.1 position.1))
            (phaseCharacter cycle right.1 position.1)) =
          0
      rw [show
          (∑ position : Fin cycle,
            fold
              (phaseConj
                (phaseCharacter cycle left.1 position.1))
              (phaseCharacter cycle right.1 position.1)) =
            characterSum cycle (right.1 - left.1) by
          apply Finset.sum_congr rfl
          intro position hposition
          exact
            fold_phaseConj_character_eq_sub
              (Nat.le_of_lt hleft)]
      exact characterSum_eq_zero
        (Nat.sub_pos_of_lt hleft)
        (lt_of_le_of_lt
          (Nat.sub_le right.1 left.1)
          right.2)
    · change
        (∑ position : Fin cycle,
          fold
            (phaseConj
              (phaseCharacter cycle left.1 position.1))
            (phaseCharacter cycle right.1 position.1)) =
          0
      have hterm :
          ∀ position : Fin cycle,
            fold
                (phaseConj
                  (phaseCharacter cycle left.1 position.1))
                (phaseCharacter cycle right.1 position.1) =
              phaseConj
                (phaseCharacter cycle
                  (left.1 - right.1) position.1) := by
        intro position
        have hforward :=
          fold_phaseConj_character_eq_sub
            (cycle := cycle)
            (left := right.1)
            (right := left.1)
            (position := position.1)
            (Nat.le_of_lt hright)
        have hconj := congrArg phaseConj hforward
        simpa [phaseConj_fold, fold_comm] using hconj
      rw [show
          (∑ position : Fin cycle,
            fold
              (phaseConj
                (phaseCharacter cycle left.1 position.1))
              (phaseCharacter cycle right.1 position.1)) =
            phaseConj
              (characterSum cycle
                (left.1 - right.1)) by
          change
            _ =
              (starRingEnd ParameterPlane)
                (characterSum cycle
                  (left.1 - right.1))
          unfold characterSum
          rw [map_sum]
          apply Finset.sum_congr rfl
          intro position hposition
          exact hterm position]
      rw [characterSum_eq_zero
        (Nat.sub_pos_of_lt hright)
        (lt_of_le_of_lt
          (Nat.sub_le left.1 right.1)
          left.2)]
      exact star_zero ParameterPlane

/-- Raw finite Fourier transform on a cyclic native scale approximant. -/
def fourierRaw
    {cycle : ℕ}
    (state : Fin cycle → ParameterPlane) :
    Fin cycle → ParameterPlane :=
  fun frequency =>
    ∑ position : Fin cycle,
      fold
        (phaseConj
          (phaseCharacter cycle
            frequency.1 position.1))
        (state position)

/-- Raw Fourier is additive. -/
theorem fourierRaw_add
    {cycle : ℕ}
    (left right : Fin cycle → ParameterPlane) :
    fourierRaw (fun index => left index + right index) =
      fun frequency =>
        fourierRaw left frequency +
          fourierRaw right frequency := by
  funext frequency
  simp [fourierRaw, fold, mul_add,
    Finset.sum_add_distrib]

/-- Raw Fourier commutes with real scalar multiplication. -/
theorem fourierRaw_smul
    {cycle : ℕ}
    (scalar : ℝ)
    (state : Fin cycle → ParameterPlane) :
    fourierRaw (fun index => scalar • state index) =
      fun frequency =>
        scalar • fourierRaw state frequency := by
  funext frequency
  simp [fourierRaw, fold, Finset.smul_sum]

/-- The distinguished zero scale index on every positive cycle. -/
def zeroIndex
    {cycle : ℕ}
    (hcycle : 0 < cycle) :
    Fin cycle :=
  ⟨0, hcycle⟩

/-- Delta kernel at the neutral scale. -/
def deltaKernel
    {cycle : ℕ}
    (hcycle : 0 < cycle) :
    Fin cycle → ParameterPlane :=
  fun index =>
    if index = zeroIndex hcycle then 1 else 0

/-- Constant unit kernel on the finite scale cycle. -/
def constantKernel
    {cycle : ℕ} :
    Fin cycle → ParameterPlane :=
  fun _ => 1

/-- Fourier sends the neutral-scale delta kernel to the constant kernel. -/
theorem fourierRaw_deltaKernel
    {cycle : ℕ}
    (hcycle : 0 < cycle) :
    fourierRaw (deltaKernel hcycle) =
      constantKernel := by
  funext frequency
  rw [fourierRaw]
  rw [Finset.sum_eq_single (zeroIndex hcycle)]
  · simp [deltaKernel, constantKernel, zeroIndex,
      phaseConj]
  · intro position hposition hne
    simp [deltaKernel, hne]
  · intro hmissing
    simp at hmissing

/--
Fourier sends the constant kernel to `cycle` times the neutral-scale delta.
-/
theorem fourierRaw_constantKernel
    {cycle : ℕ}
    (hcycle : 0 < cycle) :
    fourierRaw
        (constantKernel :
          Fin cycle → ParameterPlane) =
      fun frequency =>
        (cycle : ℝ) •
          deltaKernel hcycle frequency := by
  funext frequency
  change
    (∑ position : Fin cycle,
      fold
        (phaseConj
          (phaseCharacter cycle
            frequency.1 position.1))
        1) =
      (cycle : ℝ) •
        (if frequency = zeroIndex hcycle
          then 1 else 0)
  have hpair :=
    characterPairing_eq
      frequency (zeroIndex hcycle)
  change
    (∑ position : Fin cycle,
      fold
        (phaseConj
          (phaseCharacter cycle
            frequency.1 position.1))
        (phaseCharacter cycle
          (zeroIndex hcycle).1 position.1)) =
      if frequency = zeroIndex hcycle
        then realScalar cycle else 0
    at hpair
  change
    (∑ position : Fin cycle,
      fold
        (phaseConj
          (phaseCharacter cycle
            frequency.1 position.1))
        (phaseCharacter cycle 0 position.1)) =
      if frequency = zeroIndex hcycle
        then realScalar cycle else 0
    at hpair
  simp only [phaseCharacter_zero_frequency] at hpair
  rw [hpair]
  by_cases heq : frequency = zeroIndex hcycle
  · subst frequency
    apply ext4 <;>
      simp [zeroIndex, realScalar,
        coord00, coord01, coord10, coord11]
  · simp [heq]

/--
The finite native Poisson kernel: a balanced superposition of the neutral
scale delta and constant phase channels.
-/
def nativeScaleKernel
    {cycle : ℕ}
    (hcycle : 0 < cycle) :
    Fin cycle → ParameterPlane :=
  fun index =>
    Real.sqrt cycle • deltaKernel hcycle index +
      constantKernel index

/--
Exact finite Poisson/reflection identity.

The raw native Fourier transform scales the balanced kernel by `√cycle`;
equivalently, the normalized transform fixes it exactly.
-/
theorem fourierRaw_nativeScaleKernel
    {cycle : ℕ}
    (hcycle : 0 < cycle) :
    fourierRaw
        (nativeScaleKernel
          (cycle := cycle) hcycle) =
      fun index : Fin cycle =>
        Real.sqrt cycle •
          (Real.sqrt cycle •
              deltaKernel (cycle := cycle) hcycle index +
            constantKernel (cycle := cycle) index) := by
  rw [show
      nativeScaleKernel (cycle := cycle) hcycle =
        fun index =>
          Real.sqrt cycle •
              deltaKernel (cycle := cycle) hcycle index +
            constantKernel (cycle := cycle) index by
      rfl]
  rw [fourierRaw_add, fourierRaw_smul,
    fourierRaw_deltaKernel hcycle,
    fourierRaw_constantKernel hcycle]
  funext index
  have hsqrt :
      Real.sqrt cycle * Real.sqrt cycle =
        (cycle : ℝ) := by
    exact
      Real.mul_self_sqrt
        (by exact_mod_cast (Nat.zero_le cycle))
  rw [show
      Real.sqrt cycle •
          (Real.sqrt cycle •
            deltaKernel hcycle index +
              constantKernel index) =
        (cycle : ℝ) • deltaKernel hcycle index +
          Real.sqrt cycle • constantKernel index by
      rw [smul_add, smul_smul, hsqrt]]
  abel

/-!
## Exact boundary

The construction proves a finite cyclic Fourier theory and a genuine finite
self-dual scale kernel.  Passing to an infinite Hat-scale limit would still
require a compatible family of cycle embeddings, tightness/convergence of the
normalized kernels, and identification of the limiting transform.  None of
those infinite assertions is assumed here.
-/

end

end NativeFiniteFourierScaleKernel
end AnalyticEEP
end HatHull
end EEPRH
