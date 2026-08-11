import EEPRH.AnalyticEEP.NativePadicSourceFoldCommonSubcarrier

/-!
# An all-depth carry-free monomial subcarrier

The global ternary-to-binary route map is not multiplicative on arbitrary
canonical p-adic Hat branches.  It is multiplicative on a useful all-depth
subcarrier: scalar powers of `3`.

The canonical ternary expansion of `3^a` has one nonzero digit at scalar
position `a`.  Because scalar and Hat coordinates are interleaved, route
forgetting sends it to the binary source-series monomial in degree `2*a`.
Multiplication adds exponents on both sides, so no carry is ever created.

This is a multiplicative monoid (with an optional absorbing zero), not an
additive subring.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP

open EulerPatchSystem

noncomputable section

namespace PadicSourceMonomial

/-- The scalar native cell carrying the ternary monomial `3^exponent`. -/
def monomialCell (exponent : ℕ) : NativeEuler.IntegralCarrier :=
  NativeEuler.naturalCell (3 ^ exponent)

/-- Its canonical all-depth p-adic Hat hierarchy branch. -/
def monomialPadicBranch (exponent : ℕ) :
    padicHierarchySystem.Branch :=
  NativeEuler.integralBranch (monomialCell exponent)

/-- The corresponding binary source-series monomial in interleaved degree
`2 * exponent`. -/
def sourceMonomialValue
    (depth exponent : ℕ) :
    SeriesValue depth :=
  fun index => if index.1 = 2 * exponent then 1 else 0

theorem sourceMonomialValue_restrict
    {inner outer exponent : ℕ}
    (hio : inner ≤ outer) :
    restrictSeries hio (sourceMonomialValue outer exponent) =
      sourceMonomialValue inner exponent := by
  funext index
  simp [restrictSeries, sourceMonomialValue]

/-- The coherent source hierarchy branch of one binary monomial. -/
def sourceMonomialBranch (exponent : ℕ) :
    hierarchySystem.Branch where
  patch depth := encodeSeries (sourceMonomialValue depth exponent)
  projective hio := by
    rw [encode_restrict, sourceMonomialValue_restrict]

private theorem scalarDigits_pow_visible
    {depth exponent : ℕ}
    (hvisible : exponent ≤ depth) :
    scalarDigits depth
        ((3 ^ exponent : ℕ) :
          ZMod (Hat.modulus 3 depth)) =
      List.replicate exponent 0 ++ [1] ++
        List.replicate (depth - exponent) 0 := by
  unfold scalarDigits
  rw [ZMod.val_natCast]
  unfold Hat.modulus
  have hpow :
      3 ^ exponent < 3 ^ (depth + 1) := by
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  rw [Nat.mod_eq_of_lt hpow]
  have hdigits :
      Nat.digits 3 (3 ^ exponent) =
        List.replicate exponent 0 ++ [1] := by
    simpa [Nat.digits_of_lt 3 1 (by decide) (by decide)] using
      (Nat.digits_base_pow_mul
        (b := 3) (k := exponent) (m := 1)
        (by decide) (by decide))
  rw [Nat.digitsAppend, hdigits]
  simp only [List.length_append, List.length_replicate,
    List.length_singleton]
  rw [show depth + 1 - (exponent + 1) =
      depth - exponent by omega]

private theorem scalarDigits_pow_invisible
    {depth exponent : ℕ}
    (hinvisible : depth < exponent) :
    scalarDigits depth
        ((3 ^ exponent : ℕ) :
          ZMod (Hat.modulus 3 depth)) =
      List.replicate (depth + 1) 0 := by
  unfold scalarDigits
  rw [ZMod.val_natCast]
  unfold Hat.modulus
  have hdvd : 3 ^ (depth + 1) ∣ 3 ^ exponent :=
    pow_dvd_pow 3 (by omega)
  rw [Nat.mod_eq_zero_of_dvd hdvd]
  simp [Nat.digitsAppend]

private theorem monomialDigits_getD
    {depth exponent : ℕ}
    (_hvisible : exponent ≤ depth)
    (index : Fin (depth + 1)) :
    (List.replicate exponent 0 ++ [1] ++
        List.replicate (depth - exponent) 0).getD index.1 0 =
      if index.1 = exponent then 1 else 0 := by
  rw [List.append_assoc]
  by_cases hlt : index.1 < exponent
  · have hlt' :
        index.1 < (List.replicate exponent 0).length := by
      simpa using hlt
    rw [List.getD_append _ _ _ _ hlt']
    rw [List.getD_replicate (x := (0 : ℕ)) (y := 0) hlt]
    simp [Nat.ne_of_lt hlt]
  · have hge : exponent ≤ index.1 := Nat.le_of_not_gt hlt
    rw [List.getD_append_right]
    · simp only [List.length_replicate]
      by_cases heq : index.1 = exponent
      · rw [heq]
        simp
      · have hpos : 0 < index.1 - exponent := Nat.sub_pos_of_lt
          (lt_of_le_of_ne hge (Ne.symm heq))
        obtain ⟨offset, hoffset⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
        rw [hoffset]
        simp
        exact heq
    · simp
      exact hge

private theorem scalarDigit_pow
    (depth exponent : ℕ)
    (index : Fin (depth + 1)) :
    scalarDigit depth
        ((3 ^ exponent : ℕ) :
          ZMod (Hat.modulus 3 depth))
        index =
      if index.1 = exponent then 1 else 0 := by
  have hnat :
    (scalarDigits depth
      ((3 ^ exponent : ℕ) :
        ZMod (Hat.modulus 3 depth))).getD index.1 0 =
      if index.1 = exponent then (1 : ℕ) else 0 := by
    by_cases hvisible : exponent ≤ depth
    · rw [scalarDigits_pow_visible hvisible]
      exact monomialDigits_getD hvisible index
    · have hinvisible : depth < exponent := Nat.lt_of_not_ge hvisible
      rw [scalarDigits_pow_invisible hinvisible]
      have hne : index.1 ≠ exponent := by omega
      rw [List.getD_replicate (x := 0) (y := 0) index.2]
      simp [hne]
  apply Fin.ext
  by_cases heq : index.1 = exponent
  · simpa [scalarDigit, heq] using hnat
  · simpa [scalarDigit, heq] using hnat

@[simp] private theorem scalarDigit_zero
    (depth : ℕ)
    (index : Fin (depth + 1)) :
    scalarDigit depth (0 : ZMod (Hat.modulus 3 depth)) index = 0 := by
  apply Fin.ext
  simp [scalarDigit, scalarDigits, Nat.digitsAppend]

private theorem monomial_route_patch
    (depth exponent : ℕ) :
    (padicBranchToSourceBranch
        (monomialPadicBranch exponent)).patch depth =
      (sourceMonomialBranch exponent).patch depth := by
  apply Subtype.ext
  funext index
  simp [monomialPadicBranch, monomialCell,
    NativeEuler.integralBranch, NativeEuler.integralState,
    NativeEuler.naturalCell, NativeEuler.integralScalar,
    padicBranchToSourceBranch, padicPatchToSourcePatch,
    forgetPadicHierarchyPatch, padicStateToHierarchyBranch,
    encodePrecision, encodePrecisionPath, padicHierarchyDepth,
    sourceMonomialBranch, sourceMonomialValue,
    encodeSeries, encodedStep, precisionCoordinate, hatTritStep,
    EulerPatchSystem.legalProject, hierarchySystem, restrictPrefix,
    map_ofNat]
  let raw : Fin (padicHierarchyDepth depth) :=
    ⟨index.1,
      lt_of_lt_of_le index.2
        (sourceDepth_le_padicHierarchyDepth depth)⟩
  have hroute :
      (scalarDigit depth
        (if raw.modNat = 0 then
          ((3 ^ exponent : ℕ) :
            ZMod (Hat.modulus 3 depth))
        else 0)
        raw.divNat).1 =
        (if index.1 = 2 * exponent then
          (1 : ZMod 2) else 0).val := by
    by_cases hside : raw.modNat = 0
    · rw [if_pos hside, scalarDigit_pow]
      have hdecomp : index.1 = 2 * (raw.1 / 2) := by
        have hadd := Nat.mod_add_div raw.1 2
        have hraw : raw.1 = index.1 := rfl
        have hmod : raw.1 % 2 = 0 := by
          have := congrArg Fin.val hside
          exact this
        omega
      by_cases hdigit : raw.1 / 2 = exponent
      · have hindex : index.1 = 2 * exponent := by omega
        have hdigit' : raw.divNat.1 = exponent := by
          exact hdigit
        rw [if_pos hdigit', if_pos hindex]
        exact ZMod.val_one 2
      · have hindex : index.1 ≠ 2 * exponent := by
          intro hindex
          omega
        have hdigit' : raw.divNat.1 ≠ exponent := by
          exact hdigit
        simp [hdigit', hindex]
    · rw [if_neg hside, scalarDigit_zero]
      have hmod : raw.1 % 2 = 1 := by
        have hlt := Nat.mod_lt raw.1 (by decide : 0 < 2)
        have hne : raw.1 % 2 ≠ 0 := by
          intro hzero
          apply hside
          apply Fin.ext
          exact hzero
        omega
      have hindex : index.1 ≠ 2 * exponent := by
        intro hindex
        have hraw : raw.1 = index.1 := rfl
        omega
      simp [hindex]
  have hpowcast :
      (((3 ^ exponent : ℕ) :
        ZMod (Hat.modulus 3 depth))) =
        (3 : ZMod (Hat.modulus 3 depth)) ^ exponent := by
    norm_num
  rw [hpowcast] at hroute
  rw [← hroute]
  congr 4

/-- Route forgetting identifies every canonical ternary monomial branch with
the binary source monomial in interleaved degree `2 * exponent`. -/
theorem monomial_route
    (exponent : ℕ) :
    padicBranchToSourceBranch (monomialPadicBranch exponent) =
      sourceMonomialBranch exponent := by
  apply hierarchyBranch_ext
  funext depth
  exact monomial_route_patch depth exponent

/-- Canonical integral Fold adds ternary monomial exponents. -/
theorem monomialCell_fold
    (left right : ℕ) :
    NativeEuler.integralFold
        (monomialCell left) (monomialCell right) =
      monomialCell (left + right) := by
  unfold monomialCell
  calc
    NativeEuler.integralFold
        (NativeEuler.naturalCell (3 ^ left))
        (NativeEuler.naturalCell (3 ^ right)) =
      NativeEuler.naturalCell (3 ^ left * 3 ^ right) :=
        (NativeEuler.naturalCell_mul _ _).symm
    _ = NativeEuler.naturalCell (3 ^ (left + right)) := by
      rw [Nat.pow_add]

/-- Canonical p-adic hierarchy Fold is closed on the monomial branches. -/
theorem monomialPadicBranch_fold
    (left right : ℕ) :
    hierarchyPadicArithmetic.foldBranch
        (monomialPadicBranch left)
        (monomialPadicBranch right) =
      monomialPadicBranch (left + right) := by
  unfold monomialPadicBranch
  rw [← NativeEuler.integralBranch_fold]
  exact congrArg NativeEuler.integralBranch
    (monomialCell_fold left right)

private theorem seriesMul_sourceMonomialValue
    (depth left right : ℕ) :
    seriesMul
        (sourceMonomialValue depth left)
        (sourceMonomialValue depth right) =
      sourceMonomialValue depth (left + right) := by
  funext degree
  by_cases hdegree : degree.1 = 2 * (left + right)
  · have hleft : 2 * left < degree.1 + 1 := by omega
    let index : Fin (degree.1 + 1) := ⟨2 * left, hleft⟩
    unfold seriesMul
    rw [Finset.sum_eq_single index]
    · have hright : degree.1 - index.1 = 2 * right := by
        dsimp [index]
        omega
      simp [sourceMonomialValue, index, hdegree]
      omega
    · intro other _ hne
      have hother : other.1 ≠ 2 * left := by
        intro heq
        apply hne
        apply Fin.ext
        exact heq
      simp [sourceMonomialValue, hother]
    · simp
  · unfold seriesMul
    rw [Finset.sum_eq_zero]
    · simp [sourceMonomialValue, hdegree]
    · intro index _
      by_cases hleft : index.1 = 2 * left
      · have hright : degree.1 - index.1 ≠ 2 * right := by
          intro hright
          have hle : index.1 ≤ degree.1 :=
            Nat.le_of_lt_succ index.2
          omega
        simp [sourceMonomialValue, hleft]
        intro hbad
        apply hright
        simpa [hleft] using hbad
      · simp [sourceMonomialValue, hleft]

/-- Independent binary source-series Fold adds the same exponents. -/
theorem sourceMonomialBranch_fold
    (left right : ℕ) :
    hierarchySeriesArithmetic.foldBranch
        (sourceMonomialBranch left)
        (sourceMonomialBranch right) =
      sourceMonomialBranch (left + right) := by
  apply hierarchyBranch_ext
  funext depth
  change
    hierarchyFold depth
        (encodeSeries (sourceMonomialValue depth left))
        (encodeSeries (sourceMonomialValue depth right)) =
      encodeSeries
        (sourceMonomialValue depth (left + right))
  unfold hierarchyFold
  rw [decode_encode, decode_encode,
    seriesMul_sourceMonomialValue]

/--
The route-forgetting Fold square commutes at every depth on all ternary
monomials.
-/
theorem monomial_route_fold
    (left right : ℕ) :
    padicBranchToSourceBranch
        (hierarchyPadicArithmetic.foldBranch
          (monomialPadicBranch left)
          (monomialPadicBranch right)) =
      hierarchySeriesArithmetic.foldBranch
        (padicBranchToSourceBranch (monomialPadicBranch left))
        (padicBranchToSourceBranch (monomialPadicBranch right)) := by
  rw [monomialPadicBranch_fold, monomial_route,
    monomial_route, monomial_route, sourceMonomialBranch_fold]

/-- The carry-free monomial carrier is not additively closed: the sum of
its unit with itself would require `2`, which is not a power of `3`. -/
theorem two_not_power_three :
    ¬ ∃ exponent : ℕ, 3 ^ exponent = 2 := by
  rintro ⟨exponent, hpower⟩
  cases exponent with
  | zero => norm_num at hpower
  | succ exponent =>
      have hdvd : 3 ∣ 3 ^ (exponent + 1) := by
        exact dvd_pow_self 3 (by omega)
      rw [hpower] at hdvd
      norm_num at hdvd

end PadicSourceMonomial

end

end AnalyticEEP
end HatHull
end EEPRH
