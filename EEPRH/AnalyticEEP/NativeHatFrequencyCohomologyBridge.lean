import EEPRH.AnalyticEEP.NativeHatThetaOrbitChannels
import EEPRH.HatHull.APBridge

/-!
# The Hat PF frequency module inside intrinsic Hat cohomology

The algebraic frequency module used by the native Hat theta construction is
`Z[η]`, represented by pairs `(a,b)` with inflation

`(a,b) ↦ (-b,a+3b)`.

This file proves that this is not merely an unrelated rank-two recurrence.
The pair `(a,b)` is exactly the Hat coefficient `a+bη`, and the canonical
physical `Hat.encode` map embeds it injectively into the published rank-four
Hat `H¹` carrier.  Under this embedding, frequency inflation is literally the
published cohomological substitution.

Consequently the diagonal orbit channels

`inflateFrequency^[n] (m,0)`

are genuine substitution orbits in the intrinsic Hat cohomology carrier.
After the exact Anderson--Putnam basis change, the same orbit intertwines the
published cellular substitution matrix.

This is the strongest source-derived bridge available from the current
formal data.  It identifies an integral rank-two isotropic cohomology
polarization.  It does **not** identify that polarization with the
dynamical/Fourier spectrum of the collared Hat hull; such a statement still
requires return-vector or pattern-equivariant character data.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeHatFrequencyCohomologyBridge

open scoped BigOperators Matrix QuadraticAlgebra
open NativeHatFrequencyModule
open NativeHatThetaOrbitChannels

noncomputable section

/-! ## The quadratic coefficient behind one frequency -/

/-- Interpret integral PF-frequency coordinates as the native Hat number. -/
def frequencyCoeff
    (frequency : HatFrequency) :
    Hat.Coeff ℤ :=
  Hat.mk frequency.1 frequency.2

@[simp]
theorem frequencyCoeff_re
    (frequency : HatFrequency) :
    (frequencyCoeff frequency).re = frequency.1 :=
  rfl

@[simp]
theorem frequencyCoeff_im
    (frequency : HatFrequency) :
    (frequencyCoeff frequency).im = frequency.2 :=
  rfl

/--
The pair model and the additive group of integral Hat coefficients are
canonically equivalent.
-/
def frequencyCoeffAddEquiv :
    HatFrequency ≃+ Hat.Coeff ℤ where
  toFun := frequencyCoeff
  invFun := fun coefficient =>
    (coefficient.re, coefficient.im)
  left_inv frequency := by
    rcases frequency with ⟨a, b⟩
    rfl
  right_inv coefficient := by
    rcases coefficient with ⟨a, b⟩
    rfl
  map_add' left right := by
    ext <;> simp [frequencyCoeff]

/--
Frequency inflation is exactly multiplication by the Hat PF unit `η`.
-/
theorem frequencyCoeff_inflate
    (frequency : HatFrequency) :
    frequencyCoeff (inflateFrequency frequency) =
      (Hat.eta : Hat.Coeff ℤ) *
        frequencyCoeff frequency := by
  rcases frequency with ⟨a, b⟩
  ext <;>
    simp [frequencyCoeff, inflateFrequency, Hat.eta,
      Hat.mk]

/-! ## The intrinsic cohomology embedding -/

/--
Canonical physical embedding of one integral PF frequency into the published
rank-four Hat cohomology carrier.
-/
def cohomologyFrequency
    (frequency : HatFrequency) :
    Hat.H1 ℤ :=
  Hat.encode (frequencyCoeff frequency)

/-- Explicit coordinates of the frequency cohomology class. -/
theorem cohomologyFrequency_eq
    (frequency : HatFrequency) :
    cohomologyFrequency frequency =
      ![
        -2 * frequency.2,
        -4 * frequency.2,
        frequency.1 - frequency.2,
        2 * frequency.1 + frequency.2
      ] := by
  rcases frequency with ⟨a, b⟩
  funext index
  fin_cases index <;>
    simp [cohomologyFrequency, frequencyCoeff,
      Hat.encode, Hat.hatAct, Hat.position, Hat.subst] <;>
    ring

/-- The cohomological frequency embedding is additive. -/
def cohomologyFrequencyAddMonoidHom :
    HatFrequency →+ Hat.H1 ℤ where
  toFun := cohomologyFrequency
  map_zero' := by
    funext index
    fin_cases index <;>
      simp [cohomologyFrequency_eq]
  map_add' left right := by
    rw [cohomologyFrequency_eq,
      cohomologyFrequency_eq,
      cohomologyFrequency_eq]
    funext index
    fin_cases index <;> simp <;> ring

/-- The physical cohomology class remembers both integral coordinates. -/
theorem cohomologyFrequency_injective :
    Function.Injective cohomologyFrequency := by
  rintro ⟨a, b⟩ ⟨c, d⟩ heq
  have hzero := congrFun heq 0
  have htwo := congrFun heq 2
  simp [cohomologyFrequency_eq] at hzero htwo
  apply Prod.ext <;> dsimp
  · omega
  · omega

/-- Acting by `η` on any `H¹` class is the published substitution. -/
theorem hatAct_eta
    (cohomologyClass : Hat.H1 ℤ) :
    Hat.hatAct (Hat.eta : Hat.Coeff ℤ) cohomologyClass =
      Hat.subst cohomologyClass := by
  funext index
  fin_cases index <;>
    simp [Hat.hatAct, Hat.eta, Hat.subst]

/--
Exact intertwining of the algebraic PF-frequency action and intrinsic Hat
cohomological substitution.
-/
theorem cohomologyFrequency_inflate
    (frequency : HatFrequency) :
    cohomologyFrequency
        (inflateFrequency frequency) =
      Hat.subst (cohomologyFrequency frequency) := by
  rw [cohomologyFrequency, frequencyCoeff_inflate,
    Hat.encode, Hat.hatAct_mul, hatAct_eta]
  rfl

/-- The embedded rank-two carrier is invariant under Hat substitution. -/
def frequencyCohomologyCarrier :
    AddSubgroup (Hat.H1 ℤ) :=
  AddMonoidHom.range cohomologyFrequencyAddMonoidHom

theorem subst_mem_frequencyCohomologyCarrier
    {cohomologyClass : Hat.H1 ℤ}
    (hclass :
      cohomologyClass ∈ frequencyCohomologyCarrier) :
    Hat.subst cohomologyClass ∈
      frequencyCohomologyCarrier := by
  rcases hclass with ⟨frequency, rfl⟩
  exact
    ⟨inflateFrequency frequency,
      cohomologyFrequency_inflate frequency⟩

/--
The rank-two PF-frequency carrier is one isotropic polarization of Hat
cohomology.
-/
theorem beta_cohomologyFrequency
    (left right : HatFrequency) :
    Hat.beta
        (cohomologyFrequency left)
        (cohomologyFrequency right) =
      0 := by
  simp [cohomologyFrequency, Hat.encode,
    Hat.beta_hatAct_left, Hat.beta_hatAct_right]

/-! ## Every theta orbit channel is a cohomology substitution orbit -/

/-- General iteration of the exact cohomology intertwiner. -/
theorem cohomologyFrequency_iterate
    (depth : ℕ)
    (frequency : HatFrequency) :
    cohomologyFrequency
        ((inflateFrequency^[depth]) frequency) =
      (Hat.subst^[depth])
        (cohomologyFrequency frequency) := by
  induction depth with
  | zero =>
      simp
  | succ depth ih =>
      simp only [Function.iterate_succ_apply']
      rw [cohomologyFrequency_inflate, ih]

/--
The marked diagonal PF channel is exactly the published Hat substitution
orbit of the embedded ordinary mode.
-/
theorem cohomology_diagonalOrbitFrequency
    (depth : ℕ)
    (mode : ℤ) :
    cohomologyFrequency
        (diagonalOrbitFrequency depth mode) =
      (Hat.subst^[depth])
        (cohomologyFrequency (mode, 0)) := by
  exact
    cohomologyFrequency_iterate depth (mode, 0)

/-! ## Direct Anderson--Putnam cellular coordinates -/

/-- Cast the integral physical class into the deterministic AP coefficient ring. -/
def apDeterministicFrequency
    (frequency : HatFrequency) :
    APBridge.H1K :=
  fun index =>
    (cohomologyFrequency frequency index : APBridge.K)

/--
The deterministic AP substitution acts on the cast frequency class by the
same integral PF-frequency inflation.
-/
theorem apDeterministicFrequency_inflate
    (frequency : HatFrequency) :
    APBridge.deterministicSubstitution *ᵥ
        apDeterministicFrequency frequency =
      apDeterministicFrequency
        (inflateFrequency frequency) := by
  rw [APBridge.deterministic_mulVec_eq_subst]
  rcases frequency with ⟨a, b⟩
  funext index
  fin_cases index <;>
    simp [apDeterministicFrequency,
      cohomologyFrequency, frequencyCoeff,
      inflateFrequency, Hat.encode, Hat.hatAct,
      Hat.position, Hat.subst] <;>
    ring

/-- The same class in the source-published AP cohomology basis. -/
def apPublishedFrequency
    (frequency : HatFrequency) :
    APBridge.H1K :=
  APBridge.basisChange *ᵥ
    apDeterministicFrequency frequency

/--
After the proved AP basis change, the published cellular substitution still
advances exactly one PF-frequency step.
-/
theorem apPublishedFrequency_inflate
    (frequency : HatFrequency) :
    APBridge.publishedSubstitution *ᵥ
        apPublishedFrequency frequency =
      apPublishedFrequency
        (inflateFrequency frequency) := by
  unfold apPublishedFrequency
  calc
    APBridge.publishedSubstitution *ᵥ
        (APBridge.basisChange *ᵥ
          apDeterministicFrequency frequency) =
      (APBridge.publishedSubstitution *
          APBridge.basisChange) *ᵥ
        apDeterministicFrequency frequency := by
          rw [Matrix.mulVec_mulVec]
    _ =
      (APBridge.basisChange *
          APBridge.deterministicSubstitution) *ᵥ
        apDeterministicFrequency frequency := by
          rw [APBridge.substitution_intertwines]
    _ =
      APBridge.basisChange *ᵥ
        (APBridge.deterministicSubstitution *ᵥ
          apDeterministicFrequency frequency) := by
          rw [Matrix.mulVec_mulVec]
    _ =
      APBridge.basisChange *ᵥ
        apDeterministicFrequency
          (inflateFrequency frequency) := by
          rw [apDeterministicFrequency_inflate]

end

end NativeHatFrequencyCohomologyBridge
end AnalyticEEP
end HatHull
end EEPRH
