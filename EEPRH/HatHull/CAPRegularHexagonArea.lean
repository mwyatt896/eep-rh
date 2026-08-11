import EEPRH.HatHull.CAPWindowMeasureRigidity
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The exact planar area of the CAP regular-hexagon candidate

This file turns the regular-polygon area expression in
`CAPRegularHexagonCandidate` into a theorem about actual two-dimensional
Lebesgue measure.  The proof uses three pairwise-disjoint closed vertical
regions: a central rectangle and the two triangular caps.
-/

namespace EEPRH
namespace HatHull
namespace CAPRegularHexagonArea

open Set
open MeasureTheory
open CAPCutAndProjectDensity
open CAPDensityAlgebra
open CAPRegularHexagonCandidate
open CAPTotalInternalWindow

noncomputable section

/-! ## Three exact vertical regions -/

def capLeftHexRegion : Set CAPProjectionPlane :=
  {point |
    point.1 ∈ Set.Icc (-capPhiReal) (-capPhiReal / 2) ∧
      point.2 ∈
        Set.Icc
          (-(Real.sqrt 3 * (capPhiReal + point.1)))
          (Real.sqrt 3 * (capPhiReal + point.1))}

def capMiddleHexRegion : Set CAPProjectionPlane :=
  {point |
    point.1 ∈ Set.Ioc (-capPhiReal / 2) (capPhiReal / 2) ∧
      point.2 ∈
        Set.Icc (-capHexagonApothem) capHexagonApothem}

def capRightHexRegion : Set CAPProjectionPlane :=
  {point |
    point.1 ∈ Set.Ioc (capPhiReal / 2) capPhiReal ∧
      point.2 ∈
        Set.Icc
          (-(Real.sqrt 3 * (capPhiReal - point.1)))
          (Real.sqrt 3 * (capPhiReal - point.1))}

def capHexRegionDecomposition : Set CAPProjectionPlane :=
  capLeftHexRegion ∪ capMiddleHexRegion ∪ capRightHexRegion

/-! ## A closed-region version of the vertical-section formula -/

/--
Adding either or both endpoint graphs to a vertical region does not change
its planar volume.  This closed version is convenient for an exact point-set
decomposition of the hexagon.
-/
theorem volume_closedRegion_eq_lintegral
    {f g : ℝ → ℝ}
    {s : Set ℝ}
    (hf : Measurable f)
    (hg : Measurable g)
    (hs : MeasurableSet s) :
    volume
        {point : ℝ × ℝ |
          point.1 ∈ s ∧
            point.2 ∈ Set.Icc (f point.1) (g point.1)} =
      ∫⁻ x in s, ENNReal.ofReal (g x - f x) := by
  rw [Measure.volume_eq_prod,
    Measure.prod_apply
      (measurableSet_region_between_cc hf hg hs)]
  rw [← lintegral_indicator hs]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ s
  · have hsection :
        Prod.mk x ⁻¹'
            {point : ℝ × ℝ |
              point.1 ∈ s ∧
                point.2 ∈ Set.Icc
                  (f point.1) (g point.1)} =
          Set.Icc (f x) (g x) := by
      ext y
      simp [hx]
    rw [hsection, Real.volume_Icc]
    simp [hx]
  · have hsection :
        Prod.mk x ⁻¹'
            {point : ℝ × ℝ |
              point.1 ∈ s ∧
                point.2 ∈ Set.Icc
                  (f point.1) (g point.1)} =
          ∅ := by
      ext y
      simp [hx]
    rw [hsection]
    simp [hx]

theorem volume_closedRegion_eq_integral
    {f g : ℝ → ℝ}
    {s : Set ℝ}
    (hf : Measurable f)
    (hg : Measurable g)
    (hs : MeasurableSet s)
    (hfInt : IntegrableOn f s)
    (hgInt : IntegrableOn g s)
    (hfg : ∀ x ∈ s, f x ≤ g x) :
    volume
        {point : ℝ × ℝ |
          point.1 ∈ s ∧
            point.2 ∈ Set.Icc (f point.1) (g point.1)} =
      ENNReal.ofReal
        (∫ x in s, g x - f x) := by
  rw [volume_closedRegion_eq_lintegral hf hg hs]
  symm
  calc
    ENNReal.ofReal (∫ x in s, g x - f x) =
        (volume.prod volume)
          (regionBetween f g s) := by
      symm
      exact
        volume_regionBetween_eq_integral
          hfInt hgInt hs hfg
    _ =
        ∫⁻ x in s,
          ENNReal.ofReal (g x - f x) :=
      volume_regionBetween_eq_lintegral'
        hf hg hs

/-! ## Exact volumes of the three pieces -/

theorem volume_capLeftHexRegion :
    volume capLeftHexRegion =
      ENNReal.ofReal
        (Real.sqrt 3 * capPhiReal ^ 2 / 4) := by
  let f : ℝ → ℝ :=
    fun x => -(Real.sqrt 3 * (capPhiReal + x))
  let g : ℝ → ℝ :=
    fun x => Real.sqrt 3 * (capPhiReal + x)
  have hle : -capPhiReal ≤ -capPhiReal / 2 := by
    nlinarith [capPhiReal_pos]
  have hfContinuous : Continuous f := by
    dsimp [f]
    fun_prop
  have hgContinuous : Continuous g := by
    dsimp [g]
    fun_prop
  have hfInt :
      IntegrableOn f
        (Set.Icc (-capPhiReal) (-capPhiReal / 2)) :=
    hfContinuous.continuousOn.integrableOn_compact isCompact_Icc
  have hgInt :
      IntegrableOn g
        (Set.Icc (-capPhiReal) (-capPhiReal / 2)) :=
    hgContinuous.continuousOn.integrableOn_compact isCompact_Icc
  rw [show capLeftHexRegion =
      {point : ℝ × ℝ |
        point.1 ∈
            Set.Icc (-capPhiReal) (-capPhiReal / 2) ∧
          point.2 ∈ Set.Icc (f point.1) (g point.1)} by
      rfl]
  rw [volume_closedRegion_eq_integral
    hfContinuous.measurable hgContinuous.measurable
    measurableSet_Icc hfInt hgInt
    (by
      intro x hx
      dsimp [f, g]
      have : 0 ≤ capPhiReal + x := by
        linarith [hx.1]
      exact neg_le_self <|
        mul_nonneg (Real.sqrt_nonneg 3) this)]
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hle]
  dsimp [f, g]
  apply congrArg ENNReal.ofReal
  calc
    (∫ x in -capPhiReal..-capPhiReal / 2,
        Real.sqrt 3 * (capPhiReal + x) -
          -(Real.sqrt 3 * (capPhiReal + x))) =
        ∫ x in -capPhiReal..-capPhiReal / 2,
          (2 * Real.sqrt 3) *
            (capPhiReal + x) := by
      apply intervalIntegral.integral_congr
      intro x hx
      ring
    _ =
        (2 * Real.sqrt 3) *
          ∫ x in -capPhiReal..-capPhiReal / 2,
            (capPhiReal + x) := by
      rw [intervalIntegral.integral_const_mul]
    _ = Real.sqrt 3 * capPhiReal ^ 2 / 4 := by
      rw [intervalIntegral.integral_add
          intervalIntegrable_const
          intervalIntegral.intervalIntegrable_id,
        intervalIntegral.integral_const,
        integral_id]
      ring

theorem volume_capMiddleHexRegion :
    volume capMiddleHexRegion =
      ENNReal.ofReal
        (Real.sqrt 3 * capPhiReal ^ 2) := by
  let f : ℝ → ℝ :=
    fun _ => -capHexagonApothem
  let g : ℝ → ℝ :=
    fun _ => capHexagonApothem
  have hle : -capPhiReal / 2 ≤ capPhiReal / 2 := by
    nlinarith [capPhiReal_pos]
  have hfContinuous : Continuous f := by
    dsimp [f]
    fun_prop
  have hgContinuous : Continuous g := by
    dsimp [g]
    fun_prop
  have hfInt :
      IntegrableOn f
        (Set.Ioc (-capPhiReal / 2) (capPhiReal / 2)) :=
    (hfContinuous.continuousOn.integrableOn_compact
      isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
  have hgInt :
      IntegrableOn g
        (Set.Ioc (-capPhiReal / 2) (capPhiReal / 2)) :=
    (hgContinuous.continuousOn.integrableOn_compact
      isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
  rw [show capMiddleHexRegion =
      {point : ℝ × ℝ |
        point.1 ∈
            Set.Ioc (-capPhiReal / 2) (capPhiReal / 2) ∧
          point.2 ∈ Set.Icc (f point.1) (g point.1)} by
      rfl]
  rw [volume_closedRegion_eq_integral
    hfContinuous.measurable hgContinuous.measurable
    measurableSet_Ioc hfInt hgInt
    (by
      intro x hx
      dsimp [f, g, capHexagonApothem]
      exact neg_le_self <|
        div_nonneg
          (mul_nonneg
            (Real.sqrt_nonneg 3)
            capPhiReal_pos.le)
          (by norm_num))]
  rw [← intervalIntegral.integral_of_le hle]
  dsimp [f, g, capHexagonApothem]
  apply congrArg ENNReal.ofReal
  rw [intervalIntegral.integral_const]
  ring

theorem volume_capRightHexRegion :
    volume capRightHexRegion =
      ENNReal.ofReal
        (Real.sqrt 3 * capPhiReal ^ 2 / 4) := by
  let f : ℝ → ℝ :=
    fun x => -(Real.sqrt 3 * (capPhiReal - x))
  let g : ℝ → ℝ :=
    fun x => Real.sqrt 3 * (capPhiReal - x)
  have hle : capPhiReal / 2 ≤ capPhiReal := by
    nlinarith [capPhiReal_pos]
  have hfContinuous : Continuous f := by
    dsimp [f]
    fun_prop
  have hgContinuous : Continuous g := by
    dsimp [g]
    fun_prop
  have hfInt :
      IntegrableOn f
        (Set.Ioc (capPhiReal / 2) capPhiReal) :=
    (hfContinuous.continuousOn.integrableOn_compact
      isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
  have hgInt :
      IntegrableOn g
        (Set.Ioc (capPhiReal / 2) capPhiReal) :=
    (hgContinuous.continuousOn.integrableOn_compact
      isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
  rw [show capRightHexRegion =
      {point : ℝ × ℝ |
        point.1 ∈ Set.Ioc (capPhiReal / 2) capPhiReal ∧
          point.2 ∈ Set.Icc (f point.1) (g point.1)} by
      rfl]
  rw [volume_closedRegion_eq_integral
    hfContinuous.measurable hgContinuous.measurable
    measurableSet_Ioc hfInt hgInt
    (by
      intro x hx
      dsimp [f, g]
      have : 0 ≤ capPhiReal - x := by
        linarith [hx.2]
      exact neg_le_self <|
        mul_nonneg (Real.sqrt_nonneg 3) this)]
  rw [← intervalIntegral.integral_of_le hle]
  dsimp [f, g]
  apply congrArg ENNReal.ofReal
  calc
    (∫ x in capPhiReal / 2..capPhiReal,
        Real.sqrt 3 * (capPhiReal - x) -
          -(Real.sqrt 3 * (capPhiReal - x))) =
        ∫ x in capPhiReal / 2..capPhiReal,
          (2 * Real.sqrt 3) *
            (capPhiReal - x) := by
      apply intervalIntegral.integral_congr
      intro x hx
      ring
    _ =
        (2 * Real.sqrt 3) *
          ∫ x in capPhiReal / 2..capPhiReal,
            (capPhiReal - x) := by
      rw [intervalIntegral.integral_const_mul]
    _ = Real.sqrt 3 * capPhiReal ^ 2 / 4 := by
      rw [intervalIntegral.integral_sub
          intervalIntegrable_const
          intervalIntegral.intervalIntegrable_id,
        intervalIntegral.integral_const,
        integral_id]
      ring

/-! ## Point-set decomposition -/

theorem capRegularHexagonCandidate_eq_regionDecomposition :
    capRegularHexagonCandidate = capHexRegionDecomposition := by
  ext point
  rw [mem_capRegularHexagonCandidate_iff]
  rcases point with ⟨x, y⟩
  simp only [capHexRegionDecomposition, capLeftHexRegion,
    capMiddleHexRegion, capRightHexRegion, mem_union, mem_setOf_eq,
    mem_Icc, mem_Ioc]
  dsimp [capHexagonApothem, capHexagonDiagonalBound]
  have hsqrtPos : 0 < Real.sqrt 3 := by positivity
  constructor
  · rintro ⟨hyLower, hyUpper, hpLower, hpUpper, hmLower, hmUpper⟩
    have hxLowerScaled :
        Real.sqrt 3 * (-capPhiReal) ≤ Real.sqrt 3 * x := by
      nlinarith
    have hxUpperScaled :
        Real.sqrt 3 * x ≤ Real.sqrt 3 * capPhiReal := by
      nlinarith
    have hxLower : -capPhiReal ≤ x :=
      le_of_mul_le_mul_left hxLowerScaled hsqrtPos
    have hxUpper : x ≤ capPhiReal :=
      le_of_mul_le_mul_left hxUpperScaled hsqrtPos
    by_cases hxLeft : x ≤ -capPhiReal / 2
    · exact Or.inl <| Or.inl <|
        ⟨⟨hxLower, hxLeft⟩, by
          constructor <;> nlinarith⟩
    ·
      by_cases hxMiddle : x ≤ capPhiReal / 2
      · exact Or.inl <| Or.inr <|
          ⟨⟨lt_of_not_ge hxLeft, hxMiddle⟩,
            ⟨hyLower, hyUpper⟩⟩
      · exact Or.inr <|
          ⟨⟨lt_of_not_ge hxMiddle, hxUpper⟩, by
            constructor <;> nlinarith⟩
  · rintro ((hleft | hmiddle) | hright)
    · rcases hleft with
        ⟨⟨hxLower, hxUpper⟩, hyLower, hyUpper⟩
      constructor
      · nlinarith
      constructor
      · nlinarith
      constructor
      · nlinarith
      constructor
      · nlinarith
      constructor <;> nlinarith
    · rcases hmiddle with
        ⟨⟨hxLower, hxUpper⟩, hyLower, hyUpper⟩
      constructor
      · exact hyLower
      constructor
      · exact hyUpper
      constructor
      · nlinarith
      constructor
      · nlinarith
      constructor <;> nlinarith
    · rcases hright with
        ⟨⟨hxLower, hxUpper⟩, hyLower, hyUpper⟩
      constructor
      · nlinarith
      constructor
      · nlinarith
      constructor
      · nlinarith
      constructor
      · nlinarith
      constructor <;> nlinarith

/-! ## Measurability, disjointness, and total area -/

theorem measurableSet_capLeftHexRegion :
    MeasurableSet capLeftHexRegion := by
  simpa [capLeftHexRegion] using
    measurableSet_region_between_cc
      (f := fun x : ℝ =>
        -(Real.sqrt 3 * (capPhiReal + x)))
      (g := fun x : ℝ =>
        Real.sqrt 3 * (capPhiReal + x))
      (s := Set.Icc (-capPhiReal) (-capPhiReal / 2))
      (by fun_prop)
      (by fun_prop)
      measurableSet_Icc

theorem measurableSet_capMiddleHexRegion :
    MeasurableSet capMiddleHexRegion := by
  simpa [capMiddleHexRegion] using
    measurableSet_region_between_cc
      (f := fun _ : ℝ => -capHexagonApothem)
      (g := fun _ : ℝ => capHexagonApothem)
      (s := Set.Ioc (-capPhiReal / 2) (capPhiReal / 2))
      (by fun_prop)
      (by fun_prop)
      measurableSet_Ioc

theorem measurableSet_capRightHexRegion :
    MeasurableSet capRightHexRegion := by
  simpa [capRightHexRegion] using
    measurableSet_region_between_cc
      (f := fun x : ℝ =>
        -(Real.sqrt 3 * (capPhiReal - x)))
      (g := fun x : ℝ =>
        Real.sqrt 3 * (capPhiReal - x))
      (s := Set.Ioc (capPhiReal / 2) capPhiReal)
      (by fun_prop)
      (by fun_prop)
      measurableSet_Ioc

theorem disjoint_capLeftHexRegion_capMiddleHexRegion :
    Disjoint capLeftHexRegion capMiddleHexRegion := by
  rw [Set.disjoint_left]
  intro point hleft hmiddle
  rcases hleft with ⟨hxLeft, hyLeft⟩
  rcases hmiddle with ⟨hxMiddle, hyMiddle⟩
  exact (not_lt_of_ge hxLeft.2) hxMiddle.1

theorem disjoint_capLeftHexRegion_capRightHexRegion :
    Disjoint capLeftHexRegion capRightHexRegion := by
  rw [Set.disjoint_left]
  intro point hleft hright
  rcases hleft with ⟨hxLeft, hyLeft⟩
  rcases hright with ⟨hxRight, hyRight⟩
  have hphi := capPhiReal_pos
  linarith [hxLeft.2, hxRight.1]

theorem disjoint_capMiddleHexRegion_capRightHexRegion :
    Disjoint capMiddleHexRegion capRightHexRegion := by
  rw [Set.disjoint_left]
  intro point hmiddle hright
  rcases hmiddle with ⟨hxMiddle, hyMiddle⟩
  rcases hright with ⟨hxRight, hyRight⟩
  exact (not_lt_of_ge hxMiddle.2) hxRight.1

/--
Actual planar Lebesgue measure of the exact six-half-plane candidate.
-/
theorem volume_capRegularHexagonCandidate :
    volume capRegularHexagonCandidate =
      ENNReal.ofReal capRegularHexagonCandidateAreaExpression := by
  rw [capRegularHexagonCandidate_eq_regionDecomposition,
    capHexRegionDecomposition]
  rw [measure_union
      (Disjoint.union_left
        disjoint_capLeftHexRegion_capRightHexRegion
        disjoint_capMiddleHexRegion_capRightHexRegion)
      measurableSet_capRightHexRegion,
    measure_union
      disjoint_capLeftHexRegion_capMiddleHexRegion
      measurableSet_capMiddleHexRegion,
    volume_capLeftHexRegion,
    volume_capMiddleHexRegion,
    volume_capRightHexRegion]
  have hsmall :
      0 ≤ Real.sqrt 3 * capPhiReal ^ 2 / 4 := by
    positivity
  have hmiddle :
      0 ≤ Real.sqrt 3 * capPhiReal ^ 2 := by
    positivity
  rw [← ENNReal.ofReal_add hsmall hmiddle,
    ← ENNReal.ofReal_add (add_nonneg hsmall hmiddle) hsmall]
  apply congrArg ENNReal.ofReal
  rw [capRegularHexagonCandidateAreaExpression]
  ring

/-- Real-valued form of the exact candidate-area theorem. -/
theorem volumeReal_capRegularHexagonCandidate :
    volume.real capRegularHexagonCandidate =
      capRegularHexagonCandidateAreaExpression := by
  have harea :
      0 ≤ capRegularHexagonCandidateAreaExpression := by
    rw [capRegularHexagonCandidateAreaExpression]
    positivity
  rw [Measure.real, volume_capRegularHexagonCandidate,
    ENNReal.toReal_ofReal harea]

/--
The final total-window identification now needs only the two genuinely
attractor-side statements: upper inclusion in the candidate and equality
with the source-derived area value.
-/
theorem capTotalInternalWindow_eq_regularHexagon_of_subset_of_source_area
    (hsubset :
      (capTotalInternalWindow :
          Set CAPProjectionPlane) ⊆
        capRegularHexagonCandidate)
    (hvolume :
      volume
          (capTotalInternalWindow :
            Set CAPProjectionPlane) =
        ENNReal.ofReal
          capRegularHexagonCandidateAreaExpression) :
    (capTotalInternalWindow :
        Set CAPProjectionPlane) =
      capRegularHexagonCandidate :=
  CAPWindowMeasureRigidity.capTotalInternalWindow_eq_regularHexagon_of_subset_of_volume_eq
    hsubset
    (hvolume.trans volume_capRegularHexagonCandidate.symm)

end
end CAPRegularHexagonArea
end HatHull
end EEPRH
