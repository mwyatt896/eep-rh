import EEPRH.HatHull.HierarchyMetric
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# The complete Hat hierarchy-series ring

The native hierarchy coordinate is a binary formal series: one `ZMod 2`
coefficient is introduced at each legal Hat inflation depth.  This file
packages the already constructed inverse-limit carrier as a complete
commutative ring and proves that its transported multiplication is exactly
the existing native Hat Fold.

The use of `PowerSeries` below supplies audited algebraic laws for the same
coefficient stream.  It is not a projection to classical complex
coordinates; coefficients remain native binary hierarchy residues and the
carrier remains the quotient of legal completed Hat branches.
-/

namespace EEPRH
namespace HatHull

open scoped PowerSeries

/-- Binary streams and binary formal power series are the same data. -/
noncomputable def coefficientStreamEquivPowerSeries :
    (ℕ → ZMod 2) ≃ PowerSeries (ZMod 2) where
  toFun := PowerSeries.mk
  invFun := fun series index =>
    PowerSeries.coeff index series
  left_inv coefficients := by
    funext index
    exact PowerSeries.coeff_mk index coefficients
  right_inv series := by
    apply PowerSeries.ext
    intro index
    exact PowerSeries.coeff_mk index
      (fun degree => PowerSeries.coeff degree series)

/-- The completed legal Hat hierarchy quotient as a formal-series carrier. -/
noncomputable def completeEEPEquivPowerSeries :
    HatCompleteEEP ≃ PowerSeries (ZMod 2) :=
  completeEEPEquivCoefficientStream.trans
    coefficientStreamEquivPowerSeries

/--
The commutative ring laws transported to the completed legal Hat carrier.
Operations are subsequently identified with native finite-prefix operations.
-/
noncomputable instance hatCompleteEEPCommRing :
    CommRing HatCompleteEEP :=
  Equiv.commRing completeEEPEquivPowerSeries

/-- The transported equivalence is a ring equivalence. -/
noncomputable def completeEEPRingEquivPowerSeries :
    HatCompleteEEP ≃+* PowerSeries (ZMod 2) :=
  Equiv.ringEquiv completeEEPEquivPowerSeries

@[simp]
theorem coeff_completeEEPRingEquivPowerSeries
    (index : ℕ)
    (value : HatCompleteEEP) :
    PowerSeries.coeff index
        (completeEEPRingEquivPowerSeries value) =
      completeEEPEquivCoefficientStream value index := by
  unfold completeEEPRingEquivPowerSeries
  rw [Equiv.ringEquiv_apply]
  change
    PowerSeries.coeff index
        (PowerSeries.mk
          (completeEEPEquivCoefficientStream value)) =
      completeEEPEquivCoefficientStream value index
  exact
    PowerSeries.coeff_mk index
      (completeEEPEquivCoefficientStream value)

@[simp]
theorem coefficientStream_zero :
    completeEEPEquivCoefficientStream
        (0 : HatCompleteEEP) =
      0 := by
  funext index
  rw [← coeff_completeEEPRingEquivPowerSeries]
  simp

@[simp]
theorem coefficientStream_one
    (index : ℕ) :
    completeEEPEquivCoefficientStream
        (1 : HatCompleteEEP) index =
      if index = 0 then 1 else 0 := by
  rw [← coeff_completeEEPRingEquivPowerSeries]
  simp [PowerSeries.coeff_one]

@[simp]
theorem coefficientStream_add
    (left right : HatCompleteEEP)
    (index : ℕ) :
    completeEEPEquivCoefficientStream
        (left + right) index =
      completeEEPEquivCoefficientStream left index +
        completeEEPEquivCoefficientStream right index := by
  rw [← coeff_completeEEPRingEquivPowerSeries]
  rw [← coeff_completeEEPRingEquivPowerSeries]
  rw [← coeff_completeEEPRingEquivPowerSeries]
  simp

/-- One coefficient of pointwise semantic Fold is native Cauchy convolution. -/
theorem hierarchyCoefficient_opState
    (left right :
      hierarchySeriesArithmetic.SemanticState)
    (degree : ℕ) :
    hierarchyCoefficient
        (hierarchySeriesArithmetic.opState left right)
        degree =
      ∑ index : Fin (degree + 1),
        hierarchyCoefficient left index.1 *
          hierarchyCoefficient right
            (degree - index.1) := by
  unfold hierarchyCoefficient
  change
    seriesMul
        (left.value (degree + 1))
        (right.value (degree + 1))
        ⟨degree, Nat.lt_add_one degree⟩ =
      _
  unfold seriesMul
  apply Finset.sum_congr rfl
  intro index hindex
  have hleft :=
    (hierarchyCoefficient_eq_value left index.2).symm
  have hright :=
    (hierarchyCoefficient_eq_value right
      (lt_of_le_of_lt
        (Nat.sub_le degree index.1)
        (Nat.lt_add_one degree))).symm
  unfold hierarchyCoefficient at hleft hright
  exact congrArg₂ (· * ·) hleft hright

/-- Native completed Fold has the expected stream convolution coefficients. -/
theorem coefficientStream_fold
    (left right : HatCompleteEEP)
    (degree : ℕ) :
    completeEEPEquivCoefficientStream
        (left.fold right) degree =
      ∑ index : Fin (degree + 1),
        completeEEPEquivCoefficientStream left index.1 *
          completeEEPEquivCoefficientStream right
            (degree - index.1) := by
  change
    hierarchyCoefficient
        (left.fold right).semantic degree =
      _
  rw [HatCompleteEEP.semantic_fold]
  exact
    hierarchyCoefficient_opState
      left.semantic right.semantic degree

/--
The multiplication supplied by the complete commutative-ring laws is exactly
the already constructed native Hat Fold.
-/
theorem HatCompleteEEP.fold_eq_mul
    (left right : HatCompleteEEP) :
    left.fold right = left * right := by
  apply completeEEPEquivCoefficientStream.injective
  funext degree
  rw [coefficientStream_fold]
  rw [← coeff_completeEEPRingEquivPowerSeries]
  rw [map_mul, PowerSeries.coeff_mul]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [Finset.sum_fin_eq_sum_range]
  simp only [coeff_completeEEPRingEquivPowerSeries,
    Nat.succ_eq_add_one]
  apply Finset.sum_congr rfl
  intro index hindex
  have hle : index ≤ degree := by
    exact Nat.lt_succ_iff.mp
      (by simpa [Nat.succ_eq_add_one] using
        Finset.mem_range.mp hindex)
  simp [hle]

/-- Addition preserves every finite hierarchy observation. -/
theorem HatCompleteEEP.SameAtDepth.add
    {depth : ℕ}
    {left left' right right' : HatCompleteEEP}
    (hleft : left.SameAtDepth depth left')
    (hright : right.SameAtDepth depth right') :
    (left + right).SameAtDepth depth
      (left' + right') := by
  rw [HatCompleteEEP.sameAtDepth_iff_coefficients] at hleft hright ⊢
  intro index hindex
  simp only [coefficientStream_add]
  rw [hleft index hindex, hright index hindex]

/-- Ring multiplication preserves every finite hierarchy observation. -/
theorem HatCompleteEEP.SameAtDepth.mul
    {depth : ℕ}
    {left left' right right' : HatCompleteEEP}
    (hleft : left.SameAtDepth depth left')
    (hright : right.SameAtDepth depth right') :
    (left * right).SameAtDepth depth
      (left' * right') := by
  rw [← HatCompleteEEP.fold_eq_mul]
  rw [← HatCompleteEEP.fold_eq_mul]
  exact hleft.fold hright

/-- Addition preserves intrinsic hierarchy convergence. -/
theorem HatCompleteEEP.hierarchyConvergesTo_add
    {leftSequence rightSequence : ℕ → HatCompleteEEP}
    {leftLimit rightLimit : HatCompleteEEP}
    (hleft : HierarchyConvergesTo leftSequence leftLimit)
    (hright : HierarchyConvergesTo rightSequence rightLimit) :
    HierarchyConvergesTo
      (fun index => leftSequence index + rightSequence index)
      (leftLimit + rightLimit) := by
  intro depth
  obtain ⟨leftCutoff, hleftCutoff⟩ := hleft depth
  obtain ⟨rightCutoff, hrightCutoff⟩ := hright depth
  refine ⟨max leftCutoff rightCutoff, ?_⟩
  intro index hindex
  exact
    SameAtDepth.add
      (hleftCutoff index
        (le_trans (Nat.le_max_left _ _) hindex))
      (hrightCutoff index
        (le_trans (Nat.le_max_right _ _) hindex))

/-- Multiplication preserves intrinsic hierarchy convergence. -/
theorem HatCompleteEEP.hierarchyConvergesTo_mul
    {leftSequence rightSequence : ℕ → HatCompleteEEP}
    {leftLimit rightLimit : HatCompleteEEP}
    (hleft : HierarchyConvergesTo leftSequence leftLimit)
    (hright : HierarchyConvergesTo rightSequence rightLimit) :
    HierarchyConvergesTo
      (fun index => leftSequence index * rightSequence index)
      (leftLimit * rightLimit) := by
  simpa only [HatCompleteEEP.fold_eq_mul] using
    HatCompleteEEP.hierarchyConvergesTo_fold
      hleft hright

/-- Every algebraic sum has a legal global Hat hierarchy representative. -/
theorem HatCompleteEEP.add_has_legal_representative
    (left right : HatCompleteEEP) :
    ∃ branch : hierarchySystem.Branch,
      HatCompleteEEP.ofBranch branch = left + right :=
  HatCompleteEEP.exists_legal_representative (left + right)

/-- Every ring product has a legal global Hat hierarchy representative. -/
theorem HatCompleteEEP.mul_has_legal_representative
    (left right : HatCompleteEEP) :
    ∃ branch : hierarchySystem.Branch,
      HatCompleteEEP.ofBranch branch = left * right :=
  HatCompleteEEP.exists_legal_representative (left * right)

end HatHull
end EEPRH
