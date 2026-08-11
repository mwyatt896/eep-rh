import EEPRH.AnalyticEEP.NativeSpectralEulerHalfPlane

/-!
# Native phase rational arithmetic and the theta neutral reservoir

The faithful EEP phase carrier was intentionally introduced first as a
complete normed commutative ring.  This file supplies the rational operations
needed by the reciprocal-theta Mellin split without importing an external
complex field.

For a native phase

`z = x + yι`, with `ι² = -1`,

the explicit inverse is

`z⁻¹ = (x - yι) / (x² + y²)`.

The construction is total (it returns zero at zero), while the two-sided
inverse laws are proved under the exact nonzero hypothesis.

At the intrinsic spectral parameter `s = σ + τι`, the neutral channel in the
standard half-normalized theta Mellin split is

`R(s) = 1 / (s (s - 1))`.

Before the outer factor `1/2` is applied, the raw theta remainder contributes
`2 R(s)`.  Thus the sign and normalization used here are fixed by the native
theta split, rather than chosen afterward.  We prove

* exact invariance under `s ↦ 1 - s`;
* cancellation `s (s - 1) R(s) = 1` away from `s = 0, 1`;
* the corresponding factor `2` for the unhalved theta reservoir; and
* faithful transport of all key identities through the four-coordinate EEP
  embedding and its native Fold.

No classical complex number, Gamma, zeta, Xi, analytic-continuation, or
Riemann-hypothesis API is imported or used.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativePhaseRationalReservoir

open scoped QuadraticAlgebra
open NativeSpectralEulerHalfPlane
open NativeSpectralParameterPlane

noncomputable section

/-! ## Explicit rational arithmetic in the native phase carrier -/

/-- The positive quadratic denominator `x² + y²` of a native phase. -/
def nativePhaseNormSq (value : PhaseScalar) : ℝ :=
  phaseRe value ^ 2 + phaseIm value ^ 2

@[simp]
theorem nativePhaseNormSq_mk
    (x y : ℝ) :
    nativePhaseNormSq (phaseMk x y) = x ^ 2 + y ^ 2 :=
  rfl

/--
Explicit native phase inverse.  Real division makes this definition total:
the value at zero is zero.
-/
def nativePhaseInverse (value : PhaseScalar) : PhaseScalar :=
  phaseMk
    (phaseRe value / nativePhaseNormSq value)
    (-phaseIm value / nativePhaseNormSq value)

@[simp]
theorem nativePhaseInverse_mk
    (x y : ℝ) :
    nativePhaseInverse (phaseMk x y) =
      phaseMk
        (x / (x ^ 2 + y ^ 2))
        (-y / (x ^ 2 + y ^ 2)) :=
  rfl

@[simp]
theorem nativePhaseInverse_zero :
    nativePhaseInverse 0 = 0 := by
  simp [nativePhaseInverse, nativePhaseNormSq]

/-- A native phase is zero exactly when both real coordinates vanish. -/
theorem phaseMk_ne_zero_iff
    (x y : ℝ) :
    phaseMk x y ≠ 0 ↔ x ≠ 0 ∨ y ≠ 0 := by
  constructor
  · intro h
    by_cases hx : x = 0
    · right
      intro hy
      subst x
      subst y
      exact h phaseMk_zero
    · exact Or.inl hx
  · rintro (hx | hy) hzero
    · apply hx
      have := congrArg phaseRe hzero
      simpa using this
    · apply hy
      have := congrArg phaseIm hzero
      simpa using this

/-- The quadratic inverse denominator is positive away from zero. -/
theorem nativePhaseNormSq_pos
    {value : PhaseScalar}
    (hvalue : value ≠ 0) :
    0 < nativePhaseNormSq value := by
  have hcoords :
      phaseRe value ≠ 0 ∨ phaseIm value ≠ 0 := by
    apply (phaseMk_ne_zero_iff _ _).1
    intro hzero
    apply hvalue
    rw [eq_phaseMk_coordinates value, hzero]
  unfold nativePhaseNormSq
  rcases hcoords with hre | him
  · nlinarith [sq_pos_of_ne_zero hre]
  · nlinarith [sq_pos_of_ne_zero him]

/-- Explicit inverse is a right inverse for every nonzero native phase. -/
theorem mul_nativePhaseInverse
    {value : PhaseScalar}
    (hvalue : value ≠ 0) :
    value * nativePhaseInverse value = 1 := by
  rw [eq_phaseMk_coordinates value]
  simp only [nativePhaseInverse_mk, phaseMk_mul]
  have hden :
      phaseRe value ^ 2 + phaseIm value ^ 2 ≠ 0 :=
    ne_of_gt (nativePhaseNormSq_pos hvalue)
  change
    phaseMk
        (phaseRe value *
              (phaseRe value /
                (phaseRe value ^ 2 + phaseIm value ^ 2)) -
            phaseIm value *
              (-phaseIm value /
                (phaseRe value ^ 2 + phaseIm value ^ 2)))
        (phaseRe value *
              (-phaseIm value /
                (phaseRe value ^ 2 + phaseIm value ^ 2)) +
            phaseIm value *
              (phaseRe value /
                (phaseRe value ^ 2 + phaseIm value ^ 2))) =
      phaseMk 1 0
  congr 1 <;> field_simp [hden] <;> ring

/-- Explicit inverse is also a left inverse for every nonzero native phase. -/
theorem nativePhaseInverse_mul
    {value : PhaseScalar}
    (hvalue : value ≠ 0) :
    nativePhaseInverse value * value = 1 := by
  rw [mul_comm]
  exact mul_nativePhaseInverse hvalue

/-!
The explicit inverse upgrades the native phase ring to a genuine field.
The existing `ℓ¹` norm remains the analytic norm: it is submultiplicative and
complete, but is intentionally not advertised as a `NormedField` norm because
the `ℓ¹` norm does not satisfy the stronger identity
`‖z⁻¹‖ = ‖z‖⁻¹` away from the coordinate axes.
-/
noncomputable instance phaseScalarInv : Inv PhaseScalar :=
  ⟨nativePhaseInverse⟩

instance phaseScalarNontrivial : Nontrivial PhaseScalar :=
  ⟨⟨0, 1, by
    intro h
    have hre := congrArg phaseRe h
    simpa using hre⟩⟩

noncomputable instance phaseScalarField : Field PhaseScalar where
  mul_inv_cancel := fun value hvalue =>
    mul_nativePhaseInverse hvalue
  inv_zero := nativePhaseInverse_zero
  nnqsmul := _
  nnqsmul_def := fun _ _ => rfl
  qsmul := _
  qsmul_def := fun _ _ => rfl

@[simp]
theorem phaseScalar_inv_eq
    (value : PhaseScalar) :
    value⁻¹ = nativePhaseInverse value :=
  rfl

@[simp]
theorem phaseScalar_div_eq
    (left right : PhaseScalar) :
    left / right = left * nativePhaseInverse right :=
  rfl

/-- Inversion commutes with native phase conjugation. -/
theorem nativePhaseInverse_conj
    (value : PhaseScalar) :
    nativePhaseInverse (phaseConjScalar value) =
      phaseConjScalar (nativePhaseInverse value) := by
  rw [eq_phaseMk_coordinates value]
  simp [nativePhaseInverse, nativePhaseNormSq]
  congr 1 <;> ring

/-! ## Native `s`, its reflected parameter, and its two pole inverses -/

/-- Intrinsic native spectral parameter `s = σ + τι`. -/
def nativeS (σ τ : ℝ) : PhaseScalar :=
  phaseMk σ τ

/-- Native critical reflection `1 - s`. -/
def nativeOneSubS (σ τ : ℝ) : PhaseScalar :=
  1 - nativeS σ τ

/-- Native pole factor `s - 1`. -/
def nativeSSubOne (σ τ : ℝ) : PhaseScalar :=
  nativeS σ τ - 1

/-- Native rational value `1 / s`. -/
def nativeInvS (σ τ : ℝ) : PhaseScalar :=
  nativePhaseInverse (nativeS σ τ)

/-- Native rational value `1 / (s - 1)`. -/
def nativeInvSSubOne (σ τ : ℝ) : PhaseScalar :=
  nativePhaseInverse (nativeSSubOne σ τ)

@[simp]
theorem nativeOneSubS_coordinates
    (σ τ : ℝ) :
    nativeOneSubS σ τ = phaseMk (1 - σ) (-τ) := by
  rw [nativeOneSubS, nativeS, sub_eq_add_neg,
    show (1 : PhaseScalar) = phaseMk 1 0 from phaseMk_one.symm,
    phaseMk_neg, phaseMk_add]
  congr 1 <;> ring

@[simp]
theorem nativeSSubOne_coordinates
    (σ τ : ℝ) :
    nativeSSubOne σ τ = phaseMk (σ - 1) τ := by
  rw [nativeSSubOne, nativeS, sub_eq_add_neg,
    show (1 : PhaseScalar) = phaseMk 1 0 from phaseMk_one.symm,
    phaseMk_neg, phaseMk_add]
  congr 1 <;> ring

/-- Critical reflection is literally the intrinsic parameter `1 - s`. -/
theorem nativeOneSubS_eq_reflectedS
    (σ τ : ℝ) :
    nativeOneSubS σ τ = nativeS (1 - σ) (-τ) := by
  rw [nativeOneSubS_coordinates]
  rfl

@[simp]
theorem nativeInvS_coordinates
    (σ τ : ℝ) :
    nativeInvS σ τ =
      phaseMk
        (σ / (σ ^ 2 + τ ^ 2))
        (-τ / (σ ^ 2 + τ ^ 2)) :=
  rfl

@[simp]
theorem nativeInvSSubOne_coordinates
    (σ τ : ℝ) :
    nativeInvSSubOne σ τ =
      phaseMk
        ((σ - 1) / ((σ - 1) ^ 2 + τ ^ 2))
        (-τ / ((σ - 1) ^ 2 + τ ^ 2)) := by
  rw [nativeInvSSubOne, nativeSSubOne_coordinates,
    nativePhaseInverse_mk]

/-- The intrinsic parameter is nonzero exactly off the pole `s = 0`. -/
theorem nativeS_ne_zero_iff
    (σ τ : ℝ) :
    nativeS σ τ ≠ 0 ↔ σ ≠ 0 ∨ τ ≠ 0 :=
  phaseMk_ne_zero_iff σ τ

/-- The second pole factor is nonzero exactly off `s = 1`. -/
theorem nativeSSubOne_ne_zero_iff
    (σ τ : ℝ) :
    nativeSSubOne σ τ ≠ 0 ↔ σ ≠ 1 ∨ τ ≠ 0 := by
  rw [nativeSSubOne_coordinates, phaseMk_ne_zero_iff]
  constructor
  · rintro (h | h)
    · exact Or.inl (sub_ne_zero.mp h)
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl (sub_ne_zero.mpr h)
    · exact Or.inr h

theorem nativeS_mul_nativeInvS
    {σ τ : ℝ}
    (hzero : σ ≠ 0 ∨ τ ≠ 0) :
    nativeS σ τ * nativeInvS σ τ = 1 :=
  mul_nativePhaseInverse ((nativeS_ne_zero_iff σ τ).2 hzero)

theorem nativeInvS_mul_nativeS
    {σ τ : ℝ}
    (hzero : σ ≠ 0 ∨ τ ≠ 0) :
    nativeInvS σ τ * nativeS σ τ = 1 :=
  nativePhaseInverse_mul ((nativeS_ne_zero_iff σ τ).2 hzero)

theorem nativeSSubOne_mul_nativeInvSSubOne
    {σ τ : ℝ}
    (hone : σ ≠ 1 ∨ τ ≠ 0) :
    nativeSSubOne σ τ * nativeInvSSubOne σ τ = 1 :=
  mul_nativePhaseInverse ((nativeSSubOne_ne_zero_iff σ τ).2 hone)

theorem nativeInvSSubOne_mul_nativeSSubOne
    {σ τ : ℝ}
    (hone : σ ≠ 1 ∨ τ ≠ 0) :
    nativeInvSSubOne σ τ * nativeSSubOne σ τ = 1 :=
  nativePhaseInverse_mul ((nativeSSubOne_ne_zero_iff σ τ).2 hone)

/-! ## The half-normalized theta neutral reservoir -/

/--
The native neutral reservoir in the half-normalized theta Mellin split:

`R(s) = 1 / (s (s - 1))`.

The raw, unhalved theta integral contributes `2 * R(s)`.
-/
def nativeThetaNeutralReservoir (σ τ : ℝ) : PhaseScalar :=
  nativeInvS σ τ * nativeInvSSubOne σ τ

/-- The unhalved reservoir appearing before the outer factor `1/2`. -/
def nativeThetaRawNeutralReservoir (σ τ : ℝ) : PhaseScalar :=
  (2 : PhaseScalar) * nativeThetaNeutralReservoir σ τ

/-- The reservoir is literally the native rational function `1 / (s(s-1))`. -/
theorem nativeThetaNeutralReservoir_eq_one_div
    (σ τ : ℝ) :
    nativeThetaNeutralReservoir σ τ =
      1 / (nativeS σ τ * nativeSSubOne σ τ) := by
  unfold nativeThetaNeutralReservoir nativeInvS
    nativeInvSSubOne
  rw [one_div, mul_inv_rev]
  change
    nativePhaseInverse (nativeS σ τ) *
        nativePhaseInverse (nativeSSubOne σ τ) =
      nativePhaseInverse (nativeSSubOne σ τ) *
        nativePhaseInverse (nativeS σ τ)
  exact mul_comm _ _

/--
Before the outer half-normalization, the theta neutral channel is exactly
`2 / (s(s-1))`.
-/
theorem nativeThetaRawNeutralReservoir_eq_two_mul_one_div
    (σ τ : ℝ) :
    nativeThetaRawNeutralReservoir σ τ =
      (2 : PhaseScalar) *
        (1 / (nativeS σ τ * nativeSSubOne σ τ)) := by
  rw [nativeThetaRawNeutralReservoir,
    nativeThetaNeutralReservoir_eq_one_div]

/--
The native pole product is fixed by critical reflection
`(σ, τ) ↦ (1 - σ, -τ)`.
-/
theorem nativePoleProduct_reflect
    (σ τ : ℝ) :
    nativeS (1 - σ) (-τ) *
        nativeSSubOne (1 - σ) (-τ) =
      nativeS σ τ * nativeSSubOne σ τ := by
  simp only [nativeS, nativeSSubOne_coordinates, phaseMk_mul]
  congr 1 <;> ring

/-- The normalized neutral reservoir is invariant under critical reflection. -/
theorem nativeThetaNeutralReservoir_reflect
    (σ τ : ℝ) :
    nativeThetaNeutralReservoir (1 - σ) (-τ) =
      nativeThetaNeutralReservoir σ τ := by
  unfold nativeThetaNeutralReservoir nativeInvS
    nativeInvSSubOne
  simp only [nativeS, nativeSSubOne_coordinates,
    nativePhaseInverse_mk, phaseMk_mul]
  congr 1 <;> field_simp <;> ring

/-- The raw factor-two reservoir has the same critical reflection symmetry. -/
theorem nativeThetaRawNeutralReservoir_reflect
    (σ τ : ℝ) :
    nativeThetaRawNeutralReservoir (1 - σ) (-τ) =
      nativeThetaRawNeutralReservoir σ τ := by
  rw [nativeThetaRawNeutralReservoir,
    nativeThetaRawNeutralReservoir,
    nativeThetaNeutralReservoir_reflect]

/--
Multiplying the normalized reservoir by the two pole factors cancels it
exactly away from `s = 0, 1`.
-/
theorem nativePoleProduct_mul_neutralReservoir
    {σ τ : ℝ}
    (hzero : σ ≠ 0 ∨ τ ≠ 0)
    (hone : σ ≠ 1 ∨ τ ≠ 0) :
    (nativeS σ τ * nativeSSubOne σ τ) *
        nativeThetaNeutralReservoir σ τ = 1 := by
  unfold nativeThetaNeutralReservoir
  calc
    (nativeS σ τ * nativeSSubOne σ τ) *
        (nativeInvS σ τ * nativeInvSSubOne σ τ) =
      (nativeS σ τ * nativeInvS σ τ) *
        (nativeSSubOne σ τ *
          nativeInvSSubOne σ τ) := by ring
    _ = 1 := by
      rw [nativeS_mul_nativeInvS hzero,
        nativeSSubOne_mul_nativeInvSSubOne hone]
      simp

/-- The unhalved theta reservoir cancels to the exact scalar `2`. -/
theorem nativePoleProduct_mul_rawNeutralReservoir
    {σ τ : ℝ}
    (hzero : σ ≠ 0 ∨ τ ≠ 0)
    (hone : σ ≠ 1 ∨ τ ≠ 0) :
    (nativeS σ τ * nativeSSubOne σ τ) *
        nativeThetaRawNeutralReservoir σ τ =
      (2 : PhaseScalar) := by
  unfold nativeThetaRawNeutralReservoir
  rw [← mul_assoc, mul_comm
      (nativeS σ τ * nativeSSubOne σ τ) 2,
    mul_assoc, nativePoleProduct_mul_neutralReservoir hzero hone]
  simp

/-! ## Faithful EEP/Fold transport -/

/-- The native spectral parameter in the four-coordinate EEP carrier. -/
def nativeSCell (σ τ : ℝ) : ParameterPlane :=
  phaseToEEP (nativeS σ τ)

/-- The native reciprocal `1/s` in the four-coordinate EEP carrier. -/
def nativeInvSCell (σ τ : ℝ) : ParameterPlane :=
  phaseToEEP (nativeInvS σ τ)

/-- The second pole factor in the four-coordinate EEP carrier. -/
def nativeSSubOneCell (σ τ : ℝ) : ParameterPlane :=
  phaseToEEP (nativeSSubOne σ τ)

/-- The reciprocal `1/(s-1)` in the four-coordinate EEP carrier. -/
def nativeInvSSubOneCell (σ τ : ℝ) : ParameterPlane :=
  phaseToEEP (nativeInvSSubOne σ τ)

/-- The normalized theta reservoir in the four-coordinate EEP carrier. -/
def nativeThetaNeutralReservoirCell
    (σ τ : ℝ) : ParameterPlane :=
  phaseToEEP (nativeThetaNeutralReservoir σ τ)

/-- Native Fold cancels `s` against its rational inverse. -/
theorem fold_nativeSCell_nativeInvSCell
    {σ τ : ℝ}
    (hzero : σ ≠ 0 ∨ τ ≠ 0) :
    fold (nativeSCell σ τ) (nativeInvSCell σ τ) = 1 := by
  rw [nativeSCell, nativeInvSCell,
    ← phaseToEEP_mul,
    nativeS_mul_nativeInvS hzero,
    phaseToEEP_one]

/-- Native Fold cancels `s-1` against its rational inverse. -/
theorem fold_nativeSSubOneCell_nativeInvSSubOneCell
    {σ τ : ℝ}
    (hone : σ ≠ 1 ∨ τ ≠ 0) :
    fold (nativeSSubOneCell σ τ)
        (nativeInvSSubOneCell σ τ) = 1 := by
  rw [nativeSSubOneCell, nativeInvSSubOneCell,
    ← phaseToEEP_mul,
    nativeSSubOne_mul_nativeInvSSubOne hone,
    phaseToEEP_one]

/-- The normalized reservoir remains reflection invariant after EEP transport. -/
theorem nativeThetaNeutralReservoirCell_reflect
    (σ τ : ℝ) :
    nativeThetaNeutralReservoirCell (1 - σ) (-τ) =
      nativeThetaNeutralReservoirCell σ τ := by
  rw [nativeThetaNeutralReservoirCell,
    nativeThetaNeutralReservoirCell,
    nativeThetaNeutralReservoir_reflect]

/--
The nested EEP Fold of the pole product with the normalized reservoir is the
EEP unit.
-/
theorem fold_poleProductCell_neutralReservoirCell
    {σ τ : ℝ}
    (hzero : σ ≠ 0 ∨ τ ≠ 0)
    (hone : σ ≠ 1 ∨ τ ≠ 0) :
    fold
        (fold (nativeSCell σ τ) (nativeSSubOneCell σ τ))
        (nativeThetaNeutralReservoirCell σ τ) =
      1 := by
  rw [nativeSCell, nativeSSubOneCell,
    nativeThetaNeutralReservoirCell,
    ← phaseToEEP_mul, ← phaseToEEP_mul,
    nativePoleProduct_mul_neutralReservoir hzero hone,
    phaseToEEP_one]

/-- Conjugation of the reservoir is parameter reflection across `τ = 0`. -/
theorem phaseConj_nativeThetaNeutralReservoir
    (σ τ : ℝ) :
    phaseConjScalar (nativeThetaNeutralReservoir σ τ) =
      nativeThetaNeutralReservoir σ (-τ) := by
  unfold nativeThetaNeutralReservoir nativeInvS
    nativeInvSSubOne
  rw [phaseConjScalar_mul,
    ← nativePhaseInverse_conj,
    ← nativePhaseInverse_conj]
  congr 1
  simp [nativeS, phaseConjScalar_mk]

/-- EEP phase conjugation acts on the transported reservoir as expected. -/
theorem phaseConj_nativeThetaNeutralReservoirCell
    (σ τ : ℝ) :
    phaseConj (nativeThetaNeutralReservoirCell σ τ) =
      nativeThetaNeutralReservoirCell σ (-τ) := by
  rw [nativeThetaNeutralReservoirCell,
    nativeThetaNeutralReservoirCell,
    ← phaseToEEP_conj,
    phaseConj_nativeThetaNeutralReservoir]

end

end NativePhaseRationalReservoir
end AnalyticEEP
end HatHull
end EEPRH
