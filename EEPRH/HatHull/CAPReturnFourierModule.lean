import EEPRH.AnalyticEEP.NativeHatFrequencyCohomologyBridge

/-!
# The CAP return and normalized Fourier modules

Baake--Gähler--Sadun identify the return module of the self-similar CAP
representative of the Hat hull as

`t₀ ℤ[ξ,φ]`,

where

`t₀ = 3φ + 2 - ξ = φ²(1+ξ)(φ-ξ)`,

`ξ²-ξ+1=0`, and `φ²-φ-1=0`.  The Hat inflation unit used elsewhere in
the native EEP development is `η=φ²=φ+1`, so

`ℤ[ξ,φ] = ℤ[ξ,η]`.

This file realizes that biquadratic module as the nested exact quadratic
algebra

`AP.XiCoeff (Hat.Coeff ℤ)`.

Thus an element has four integral coordinates

`(a+bη) + (c+dη)ξ`.

It enters the published generator `t₀` literally, proves its factorization,
defines the principal return module, and proves exact invariance under Hat
inflation and deflation.

The paper also computes, after removing the chosen return-module scale, the
dual module

`(2i/√15) ℤ[ξ,φ]`.

We record both its normalized integral carrier and its physical complex
realization.  This is exact algebraic dual-module data.  We do **not** claim
here that it is the dynamical spectrum of the completed Hat hull: that
additional statement uses the published overlap-coincidence/pure-point
theorem and the cut-and-project realization, neither of which is presently
represented by a topological Hat-hull type in this repository.
-/

namespace EEPRH
namespace HatHull
namespace CAPReturnFourierModule

open scoped QuadraticAlgebra Matrix
open AnalyticEEP
open AnalyticEEP.NativeHatFrequencyModule
open AnalyticEEP.NativeHatFrequencyCohomologyBridge

noncomputable section

/-! ## The exact biquadratic CAP coefficient carrier -/

/--
Integral CAP coefficients

`(a+bη) + (c+dη)ξ ∈ ℤ[ξ,η]=ℤ[ξ,φ]`.
-/
abbrev CAPCoeff :=
  AP.XiCoeff (Hat.Coeff ℤ)

/-- Four integral coordinates, grouped by the `1,ξ` polarization. -/
abbrev CAPCoordinates :=
  HatFrequency × HatFrequency

/-- Exact four-coordinate constructor. -/
def capMk (a b c d : ℤ) : CAPCoeff :=
  ⟨Hat.mk a b, Hat.mk c d⟩

@[simp] theorem capMk_re_re (a b c d : ℤ) :
    (capMk a b c d).re.re = a := rfl

@[simp] theorem capMk_re_im (a b c d : ℤ) :
    (capMk a b c d).re.im = b := rfl

@[simp] theorem capMk_im_re (a b c d : ℤ) :
    (capMk a b c d).im.re = c := rfl

@[simp] theorem capMk_im_im (a b c d : ℤ) :
    (capMk a b c d).im.im = d := rfl

/-- The primitive sixth-root coordinate. -/
def capXi : CAPCoeff :=
  AP.xi

/-- The native Hat inflation coordinate `η=φ²`. -/
def capEta : CAPCoeff :=
  ⟨Hat.eta, 0⟩

/-- The golden coordinate `φ=η-1`. -/
def capPhi : CAPCoeff :=
  capEta - 1

/-- The algebraic inverse of the Hat inflation unit. -/
def capEtaInv : CAPCoeff :=
  ⟨Hat.etaInv, 0⟩

@[simp] theorem capXi_coordinates :
    capXi = capMk 0 0 1 0 := by
  rfl

@[simp] theorem capEta_coordinates :
    capEta = capMk 0 1 0 0 := by
  rfl

@[simp] theorem capPhi_coordinates :
    capPhi = capMk (-1) 1 0 0 := by
  ext <;> simp [capPhi, capEta, capMk]

/-- `ξ²-ξ+1=0` in the CAP coefficient carrier. -/
theorem capXi_relation :
    capXi ^ 2 - capXi + 1 = 0 := by
  exact AP.xi_relation

/-- `η²-3η+1=0` in the CAP coefficient carrier. -/
theorem capEta_relation :
    capEta ^ 2 - 3 * capEta + 1 = 0 := by
  ext <;> simp [capEta, pow_two, Hat.eta_relation]

/-- `φ²=φ+1`. -/
theorem capPhi_sq :
    capPhi ^ 2 = capPhi + 1 := by
  ext <;> simp [capPhi, capEta, pow_two]

/-- The Hat inflation unit is exactly the square of the golden unit. -/
theorem capEta_eq_capPhi_sq :
    capEta = capPhi ^ 2 := by
  rw [capPhi_sq]
  simp [capPhi]

/-- Conversely, `φ=η-1`. -/
theorem capPhi_eq_capEta_sub_one :
    capPhi = capEta - 1 :=
  rfl

/-- Conversely, `η=φ+1`. -/
theorem capEta_eq_capPhi_add_one :
    capEta = capPhi + 1 := by
  simp [capPhi]

/--
The `ξ,φ` and `ξ,η` generators define the same integral subring.

This is the exact formal content of `ℤ[ξ,φ]=ℤ[ξ,η]`.
-/
theorem cap_phi_eta_generatedSubrings_eq :
    Subring.closure ({capXi, capPhi} : Set CAPCoeff) =
      Subring.closure ({capXi, capEta} : Set CAPCoeff) := by
  apply le_antisymm
  · apply Subring.closure_le.2
    intro value hvalue
    rcases hvalue with (rfl | hvalue)
    · exact Subring.subset_closure (by simp)
    · have hphi : capPhi =
          capEta - 1 := capPhi_eq_capEta_sub_one
      rw [Set.mem_singleton_iff.mp hvalue, hphi]
      exact
        (Subring.closure ({capXi, capEta} : Set CAPCoeff)).sub_mem
          (Subring.subset_closure (by simp))
          (Subring.closure ({capXi, capEta} : Set CAPCoeff)).one_mem
  · apply Subring.closure_le.2
    intro value hvalue
    rcases hvalue with (rfl | hvalue)
    · exact Subring.subset_closure (by simp)
    · have heta : capEta =
          capPhi + 1 := capEta_eq_capPhi_add_one
      rw [Set.mem_singleton_iff.mp hvalue, heta]
      exact
        (Subring.closure ({capXi, capPhi} : Set CAPCoeff)).add_mem
          (Subring.subset_closure (by simp))
          (Subring.closure ({capXi, capPhi} : Set CAPCoeff)).one_mem

/-- Coordinate equivalence with two copies of the native Hat frequency. -/
def capCoordinateAddEquiv :
    CAPCoordinates ≃+ CAPCoeff where
  toFun coordinates :=
    ⟨frequencyCoeff coordinates.1,
      frequencyCoeff coordinates.2⟩
  invFun coefficient :=
    ((coefficient.re.re, coefficient.re.im),
      (coefficient.im.re, coefficient.im.im))
  left_inv coordinates := by
    rcases coordinates with ⟨⟨a, b⟩, ⟨c, d⟩⟩
    rfl
  right_inv coefficient := by
    rcases coefficient with ⟨⟨a, b⟩, ⟨c, d⟩⟩
    rfl
  map_add' left right := by
    ext <;> simp [frequencyCoeff]

/-! ## Published return generator and principal return module -/

/-- Published CAP return-module generator `t₀=3φ+2-ξ`. -/
def t0 : CAPCoeff :=
  3 * capPhi + 2 - capXi

/-- Exact native four-coordinate form of the published generator. -/
theorem t0_coordinates :
    t0 = capMk (-1) 3 (-1) 0 := by
  ext <;> simp [t0, capPhi, capEta, capXi, capMk]

/--
Published factorization

`t₀=φ²(1+ξ)(φ-ξ)=η(1+ξ)(φ-ξ)`.
-/
theorem t0_factorization :
    t0 =
      capEta * (1 + capXi) * (capPhi - capXi) := by
  ext <;>
    simp [t0, capPhi, capEta, capXi]

/-- Additive multiplication by the return generator. -/
def t0Mul : CAPCoeff →+ CAPCoeff where
  toFun coefficient := t0 * coefficient
  map_zero' := by simp
  map_add' left right := by ring

/-- The exact principal CAP return module `t₀ ℤ[ξ,φ]`. -/
def capReturnModule : AddSubgroup CAPCoeff :=
  AddMonoidHom.range t0Mul

theorem mem_capReturnModule_iff
    (vector : CAPCoeff) :
    vector ∈ capReturnModule ↔
      ∃ coefficient : CAPCoeff,
        vector = t0 * coefficient := by
  constructor
  · rintro ⟨coefficient, rfl⟩
    exact ⟨coefficient, rfl⟩
  · rintro ⟨coefficient, rfl⟩
    exact ⟨coefficient, rfl⟩

/-- The published generator belongs to its return module. -/
theorem t0_mem_capReturnModule :
    t0 ∈ capReturnModule := by
  exact ⟨1, by simp [t0Mul]⟩

/-- The four published module generators are literal return-module members. -/
theorem published_return_generators_mem :
    capPhi * t0 ∈ capReturnModule ∧
      t0 ∈ capReturnModule ∧
      capPhi * capXi * t0 ∈ capReturnModule ∧
      capXi * t0 ∈ capReturnModule := by
  constructor
  · exact ⟨capPhi, by simp [t0Mul, mul_comm]⟩
  constructor
  · exact t0_mem_capReturnModule
  constructor
  · exact
      ⟨capPhi * capXi,
        by simp [t0Mul, mul_comm]⟩
  · exact ⟨capXi, by simp [t0Mul, mul_comm]⟩

/-! ## Exact inflation and deflation covariance -/

/-- CAP inflation: multiplication by `η=φ²`. -/
def capInflate : CAPCoeff →+ CAPCoeff where
  toFun coefficient := capEta * coefficient
  map_zero' := by simp
  map_add' left right := by ring

/-- CAP deflation: multiplication by `η⁻¹=3-η`. -/
def capDeflate : CAPCoeff →+ CAPCoeff where
  toFun coefficient := capEtaInv * coefficient
  map_zero' := by simp
  map_add' left right := by ring

@[simp] theorem capEta_mul_capEtaInv :
    capEta * capEtaInv = 1 := by
  ext <;> simp [capEta, capEtaInv, Hat.eta_mul_etaInv]

@[simp] theorem capEtaInv_mul_capEta :
    capEtaInv * capEta = 1 := by
  rw [mul_comm, capEta_mul_capEtaInv]

@[simp] theorem capDeflate_capInflate
    (coefficient : CAPCoeff) :
    capDeflate (capInflate coefficient) = coefficient := by
  change capEtaInv * (capEta * coefficient) = coefficient
  rw [← mul_assoc, capEtaInv_mul_capEta, one_mul]

@[simp] theorem capInflate_capDeflate
    (coefficient : CAPCoeff) :
    capInflate (capDeflate coefficient) = coefficient := by
  change capEta * (capEtaInv * coefficient) = coefficient
  rw [← mul_assoc, capEta_mul_capEtaInv, one_mul]

/-- The principal CAP return module is invariant under inflation. -/
theorem capInflate_mem_capReturnModule
    {vector : CAPCoeff}
    (hvector : vector ∈ capReturnModule) :
    capInflate vector ∈ capReturnModule := by
  rcases hvector with ⟨coefficient, rfl⟩
  exact
    ⟨capInflate coefficient,
      by simp [t0Mul, capInflate,
        mul_comm, mul_left_comm, mul_assoc]⟩

/-- The principal CAP return module is invariant under deflation. -/
theorem capDeflate_mem_capReturnModule
    {vector : CAPCoeff}
    (hvector : vector ∈ capReturnModule) :
    capDeflate vector ∈ capReturnModule := by
  rcases hvector with ⟨coefficient, rfl⟩
  exact
    ⟨capDeflate coefficient,
      by simp [t0Mul, capDeflate,
        mul_comm, mul_left_comm]⟩

/-! ## The native frequency polarization inside the CAP module -/

/--
The native rank-two Hat frequency embeds as the `ξ⁰` polarization of the
rank-four CAP carrier.
-/
def frequencyToCAP :
    HatFrequency →+ CAPCoeff where
  toFun frequency :=
    ⟨frequencyCoeff frequency, 0⟩
  map_zero' := by
    ext <;> simp [frequencyCoeff]
  map_add' left right := by
    ext <;> simp [frequencyCoeff]

@[simp] theorem frequencyToCAP_coordinates
    (frequency : HatFrequency) :
    frequencyToCAP frequency =
      capMk frequency.1 frequency.2 0 0 := by
  rfl

/-- The CAP embedding loses no native frequency coordinate. -/
theorem frequencyToCAP_injective :
    Function.Injective frequencyToCAP := by
  intro left right heq
  have hre : (frequencyToCAP left).re =
      (frequencyToCAP right).re :=
    congrArg QuadraticAlgebra.re heq
  exact frequencyCoeffAddEquiv.injective hre

/--
Native frequency inflation is exactly CAP multiplication by `η`.
-/
theorem frequencyToCAP_inflate
    (frequency : HatFrequency) :
    frequencyToCAP (inflateFrequency frequency) =
      capInflate (frequencyToCAP frequency) := by
  apply QuadraticAlgebra.ext
  · simpa [frequencyToCAP, capInflate, capEta] using
      frequencyCoeff_inflate frequency
  · simp [frequencyToCAP, capInflate, capEta]

/--
The CAP and Anderson--Putnam realizations advance in the same substitution
step.  This bundles the exact algebraic square without identifying it with
the topological dynamical spectrum.
-/
theorem frequencyToCAP_substitution_covariance
    (frequency : HatFrequency) :
    (frequencyToCAP (inflateFrequency frequency),
      cohomologyFrequency (inflateFrequency frequency)) =
    (capInflate (frequencyToCAP frequency),
      Hat.subst (cohomologyFrequency frequency)) := by
  rw [frequencyToCAP_inflate,
    cohomologyFrequency_inflate]

/--
The same covariance in the source-published AP basis.
-/
theorem frequencyToCAP_publishedAP_covariance
    (frequency : HatFrequency) :
    frequencyToCAP (inflateFrequency frequency) =
        capInflate (frequencyToCAP frequency) ∧
      APBridge.publishedSubstitution *ᵥ
          apPublishedFrequency frequency =
        apPublishedFrequency
          (inflateFrequency frequency) := by
  exact
    ⟨frequencyToCAP_inflate frequency,
      apPublishedFrequency_inflate frequency⟩

/-! ## Normalized dual/Fourier module -/

/--
Normalized integral Fourier carrier.

The published physical module is the image of this carrier after multiplying
by `2i/√15`.  Defining it as the range of the coordinate equivalence makes
the rank-four integral provenance explicit rather than silently replacing it
by an unrelated copy of `ℤ⁴`.
-/
def normalizedCAPFourierModule :
    AddSubgroup CAPCoeff :=
  AddMonoidHom.range capCoordinateAddEquiv.toAddMonoidHom

theorem normalizedCAPFourierModule_eq_top :
    normalizedCAPFourierModule = ⊤ := by
  apply top_unique
  intro coefficient _
  exact
    ⟨capCoordinateAddEquiv.symm coefficient,
      capCoordinateAddEquiv.apply_symm_apply coefficient⟩

theorem frequencyToCAP_mem_normalizedFourierModule
    (frequency : HatFrequency) :
    frequencyToCAP frequency ∈
      normalizedCAPFourierModule := by
  rw [normalizedCAPFourierModule_eq_top]
  trivial

/-- Physical positive real embedding of one Hat coefficient. -/
def physicalHatCoeff : Hat.Coeff ℤ →+ ℂ where
  toFun coefficient :=
    (coefficient.re : ℂ) +
      (coefficient.im : ℂ) *
        (AnalyticEEP.etaReal : ℂ)
  map_zero' := by simp
  map_add' left right := by
    simp
    ring

/-- Physical primitive sixth root `ξ=(1+i√3)/2`. -/
def physicalXi : ℂ :=
  ((1 / 2 : ℝ) : ℂ) +
    (((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I)

/-- Direct-space complex realization of an integral CAP coefficient. -/
def physicalCAPCoeff : CAPCoeff →+ ℂ where
  toFun coefficient :=
    physicalHatCoeff coefficient.re +
      physicalHatCoeff coefficient.im * physicalXi
  map_zero' := by simp
  map_add' left right := by
    simp
    ring

/-- Published normalized dual scale and quarter-turn `2i/√15`. -/
def normalizedFourierScale : ℂ :=
  (2 * Complex.I) / (Real.sqrt 15 : ℂ)

/-- Physical realization of the normalized CAP Fourier module. -/
def normalizedFourierEmbedding : CAPCoeff →+ ℂ where
  toFun coefficient :=
    normalizedFourierScale *
      physicalCAPCoeff coefficient
  map_zero' := by simp
  map_add' left right := by
    simp
    ring

/--
The exact algebraic image `(2i/√15) ℤ[ξ,φ]` computed in the source.
-/
def physicalNormalizedCAPFourierModule :
    AddSubgroup ℂ :=
  AddMonoidHom.range normalizedFourierEmbedding

theorem normalizedFourierEmbedding_mem
    (coefficient : CAPCoeff) :
    normalizedFourierEmbedding coefficient ∈
      physicalNormalizedCAPFourierModule :=
  ⟨coefficient, rfl⟩

theorem frequencyFourier_mem
    (frequency : HatFrequency) :
    normalizedFourierEmbedding
        (frequencyToCAP frequency) ∈
      physicalNormalizedCAPFourierModule :=
  normalizedFourierEmbedding_mem _

/-- Physical evaluation sends the CAP inflation coordinate to `η₊`. -/
theorem physicalCAPCoeff_capEta :
    physicalCAPCoeff capEta =
      (AnalyticEEP.etaReal : ℂ) := by
  simp [physicalCAPCoeff, physicalHatCoeff,
    capEta]

/-- Physical Hat evaluation intertwines multiplication by `η`. -/
theorem physicalHatCoeff_eta_mul
    (coefficient : Hat.Coeff ℤ) :
    physicalHatCoeff
        ((Hat.eta : Hat.Coeff ℤ) * coefficient) =
      (AnalyticEEP.etaReal : ℂ) *
        physicalHatCoeff coefficient := by
  rcases coefficient with ⟨a, b⟩
  apply Complex.ext
  · simp [physicalHatCoeff, Hat.eta,
      AnalyticEEP.etaReal]
    have hsqrt : (Real.sqrt 5) ^ 2 = (5 : ℝ) := by
      norm_num
    have hsqrt_b :=
      congrArg (fun value : ℝ => value * (b : ℝ)) hsqrt
    ring_nf at hsqrt_b ⊢
    linarith
  · simp [physicalHatCoeff, Hat.eta,
      AnalyticEEP.etaReal]

/-- Physical CAP evaluation intertwines CAP inflation and `η₊` scaling. -/
theorem physicalCAPCoeff_inflate
    (coefficient : CAPCoeff) :
    physicalCAPCoeff (capInflate coefficient) =
      (AnalyticEEP.etaReal : ℂ) *
        physicalCAPCoeff coefficient := by
  rcases coefficient with ⟨realPart, xiPart⟩
  simp only [physicalCAPCoeff, capInflate,
    AddMonoidHom.coe_mk, ZeroHom.coe_mk, capEta,
    QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
    mul_zero, zero_mul, add_zero]
  rw [physicalHatCoeff_eta_mul,
    physicalHatCoeff_eta_mul]
  ring

/-- Exact physical covariance of the normalized dual module. -/
theorem normalizedFourierEmbedding_inflate
    (coefficient : CAPCoeff) :
    normalizedFourierEmbedding
        (capInflate coefficient) =
      (AnalyticEEP.etaReal : ℂ) *
        normalizedFourierEmbedding coefficient := by
  change
    normalizedFourierScale *
        physicalCAPCoeff (capInflate coefficient) =
      (AnalyticEEP.etaReal : ℂ) *
        (normalizedFourierScale *
          physicalCAPCoeff coefficient)
  rw [physicalCAPCoeff_inflate]
  ring

/--
The embedded native frequency therefore has exact physical Fourier
inflation covariance.
-/
theorem frequencyFourier_inflate
    (frequency : HatFrequency) :
    normalizedFourierEmbedding
        (frequencyToCAP
          (inflateFrequency frequency)) =
      (AnalyticEEP.etaReal : ℂ) *
        normalizedFourierEmbedding
          (frequencyToCAP frequency) := by
  rw [frequencyToCAP_inflate,
    normalizedFourierEmbedding_inflate]

end

end CAPReturnFourierModule
end HatHull
end EEPRH
