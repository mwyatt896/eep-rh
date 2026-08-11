import EEPRH.AnalyticEEP.AnalyticDirectLimit
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# The bounded native Archimedean Hat heat ray

The continuous-time parameter in `NativeHeatSemigroup` is useful for the
semigroup law, but the Hat hierarchy itself supplies a more intrinsic
discrete scale.  One legal inflation multiplies area by the exact
Perron--Frobenius scale `areaScale`; hence the reciprocal

`hierarchyDamping = areaScale⁻¹`

is the canonical damping assigned to one deflation step.

At a fixed refined Hat cylinder, this module defines

`nativeScaleHeat n f =
  coarseProjection f + hierarchyDamping ^ n • detail f`.

It proves:

* exact semigroup composition in the integer inflation parameter;
* exact coarse/detail and energy laws;
* convergence, and therefore the Cauchy property, of every bounded native
  heat ray;
* summability of the detail tail; and
* the exact resolvent equation for its completed discrete heat potential.

The construction is native to the proved Hat PF scale, legal hierarchy
refinement, and positive Hat energy.  It uses no complex scalar, Gamma
function, zeta function, Xi function, or spectral determinant.  The final
resolvent is a rigorous bounded completion interface for a future
Archimedean factor; it is not itself `GammaEEP`.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP

noncomputable section

/-! ## The intrinsic inflation damping ratio -/

/-- Reciprocal area damping associated with one legal Hat deflation. -/
def hierarchyDamping : ℝ :=
  areaScale⁻¹

/-- The Hat area scale is strictly greater than one. -/
theorem one_lt_areaScale :
    1 < areaScale := by
  rw [areaScale_eq]
  nlinarith [Real.sqrt_nonneg (5 : ℝ)]

/-- The intrinsic hierarchy damping is strictly positive. -/
theorem hierarchyDamping_pos :
    0 < hierarchyDamping := by
  exact inv_pos.mpr areaScale_pos

/-- One hierarchy damping step is a strict contraction. -/
theorem hierarchyDamping_lt_one :
    hierarchyDamping < 1 := by
  exact inv_lt_one_of_one_lt₀ one_lt_areaScale

theorem hierarchyDamping_nonneg :
    0 ≤ hierarchyDamping :=
  hierarchyDamping_pos.le

theorem hierarchyDamping_le_one :
    hierarchyDamping ≤ 1 :=
  hierarchyDamping_lt_one.le

/-- Powers of the native Hat damping converge to zero. -/
theorem hierarchyDamping_pow_tendsto_zero :
    Filter.Tendsto
      (fun step : ℕ => hierarchyDamping ^ step)
      Filter.atTop (nhds 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one
    hierarchyDamping_nonneg hierarchyDamping_lt_one

/-! ## Discrete native Hat heat -/

/--
The Hat-native heat state after `step` legal inflation/deflation scales.
-/
def nativeScaleHeat
    {depth : ℕ}
    (step : ℕ)
    (state : RefinedCylinderSpace depth) :
    RefinedCylinderSpace depth :=
  coarseProjection state +
    hierarchyDamping ^ step • detail state

/-- Scale zero is the original refined Hat state. -/
@[simp]
theorem nativeScaleHeat_zero
    {depth : ℕ}
    (state : RefinedCylinderSpace depth) :
    nativeScaleHeat 0 state = state := by
  rw [nativeScaleHeat, pow_zero, one_smul]
  exact coarse_add_detail state

/-- PF coarsening is constant along the native heat ray. -/
@[simp]
theorem average_nativeScaleHeat
    {depth : ℕ}
    (step : ℕ)
    (state : RefinedCylinderSpace depth) :
    average (nativeScaleHeat step state) =
      average state := by
  simp [nativeScaleHeat, average_add, average_smul,
    average_coarseProjection, average_detail]

/-- The coarse channel is fixed along the native heat ray. -/
@[simp]
theorem coarseProjection_nativeScaleHeat
    {depth : ℕ}
    (step : ℕ)
    (state : RefinedCylinderSpace depth) :
    coarseProjection (nativeScaleHeat step state) =
      coarseProjection state := by
  unfold coarseProjection
  rw [average_nativeScaleHeat]

/-- The detail channel is multiplied by the exact hierarchy damping power. -/
@[simp]
theorem detail_nativeScaleHeat
    {depth : ℕ}
    (step : ℕ)
    (state : RefinedCylinderSpace depth) :
    detail (nativeScaleHeat step state) =
      hierarchyDamping ^ step • detail state := by
  unfold detail
  rw [coarseProjection_nativeScaleHeat]
  unfold nativeScaleHeat
  abel

/-- The native integer-scale heat maps compose exactly. -/
theorem nativeScaleHeat_add
    {depth : ℕ}
    (first second : ℕ)
    (state : RefinedCylinderSpace depth) :
    nativeScaleHeat (first + second) state =
      nativeScaleHeat first
        (nativeScaleHeat second state) := by
  calc
    nativeScaleHeat (first + second) state =
        coarseProjection state +
          hierarchyDamping ^ (first + second) •
            detail state := rfl
    _ =
        coarseProjection state +
          hierarchyDamping ^ first •
            (hierarchyDamping ^ second • detail state) := by
      rw [pow_add, smul_smul]
    _ =
        coarseProjection (nativeScaleHeat second state) +
          hierarchyDamping ^ first •
            detail (nativeScaleHeat second state) := by
      rw [coarseProjection_nativeScaleHeat,
        detail_nativeScaleHeat]
    _ =
        nativeScaleHeat first
          (nativeScaleHeat second state) := rfl

/-- Legal PF-normalized refinements are fixed points of native scale heat. -/
@[simp]
theorem nativeScaleHeat_normalizedRefine
    {depth : ℕ}
    (step : ℕ)
    (state : CylinderSpace depth) :
    nativeScaleHeat step (normalizedRefine state) =
      normalizedRefine state := by
  have hdetail :
      detail (normalizedRefine state) = 0 := by
    unfold detail
    rw [coarseProjection_normalizedRefine]
    simp
  rw [nativeScaleHeat,
    coarseProjection_normalizedRefine, hdetail]
  simp

/-- Chirality commutes with every native discrete heat scale. -/
theorem refinedReflect_nativeScaleHeat
    {depth : ℕ}
    (step : ℕ)
    (state : RefinedCylinderSpace depth) :
    refinedReflect (nativeScaleHeat step state) =
      nativeScaleHeat step (refinedReflect state) := by
  unfold nativeScaleHeat
  rw [refinedReflect_add, refinedReflect_smul,
    refinedReflect_coarseProjection,
    refinedReflect_detail]

/-! ## Exact energy and convergence laws -/

/-- Exact energy ledger of the native integer-scale heat ray. -/
theorem refinedCylinderEnergy_nativeScaleHeat
    {depth : ℕ}
    (step : ℕ)
    (state : RefinedCylinderSpace depth) :
    refinedCylinderEnergy (nativeScaleHeat step state) =
      refinedCylinderEnergy (coarseProjection state) +
        (hierarchyDamping ^ step) ^ 2 *
          refinedCylinderEnergy (detail state) := by
  unfold nativeScaleHeat
  have horth :
      refinedCylinderPairing
          (coarseProjection state)
          (hierarchyDamping ^ step • detail state) = 0 := by
    rw [refinedCylinderPairing_smul_right,
      coarseProjection_orthogonal_detail]
    ring
  simp only [refinedCylinderEnergy_eq_pairing,
    refinedCylinderPairing_add_left,
    refinedCylinderPairing_add_right,
    horth,
    refinedCylinderPairing_comm
      (hierarchyDamping ^ step • detail state)
      (coarseProjection state)]
  rw [refinedCylinderPairing_smul_left,
    refinedCylinderPairing_smul_right]
  ring

/-- Native scale heat cannot increase intrinsic Hat energy. -/
theorem refinedCylinderEnergy_nativeScaleHeat_le
    {depth : ℕ}
    (step : ℕ)
    (state : RefinedCylinderSpace depth) :
    refinedCylinderEnergy (nativeScaleHeat step state) ≤
      refinedCylinderEnergy state := by
  have hdampNonneg :
      0 ≤ hierarchyDamping ^ step :=
    pow_nonneg hierarchyDamping_nonneg step
  have hdampLe :
      hierarchyDamping ^ step ≤ 1 :=
    pow_le_one₀ hierarchyDamping_nonneg
      hierarchyDamping_le_one
  have hdampSq :
      (hierarchyDamping ^ step) ^ 2 ≤ 1 := by
    nlinarith
  have hdetail :
      0 ≤ refinedCylinderEnergy (detail state) :=
    refinedCylinderEnergy_nonneg _
  rw [refinedCylinderEnergy_nativeScaleHeat]
  rw [refinedCylinderEnergy_coarse_add_detail state]
  nlinarith

/-- Difference between a heat sample and its completed coarse state. -/
theorem nativeScaleHeat_sub_coarse
    {depth : ℕ}
    (step : ℕ)
    (state : RefinedCylinderSpace depth) :
    nativeScaleHeat step state -
        coarseProjection state =
      hierarchyDamping ^ step • detail state := by
  unfold nativeScaleHeat
  abel

/-- Every bounded native heat ray converges to its PF-coarse state. -/
theorem nativeScaleHeat_tendsto_coarse
    {depth : ℕ}
    (state : RefinedCylinderSpace depth) :
    Filter.Tendsto
      (fun step : ℕ => nativeScaleHeat step state)
      Filter.atTop
      (nhds (coarseProjection state)) := by
  have hdetail :
      Filter.Tendsto
        (fun step : ℕ =>
          hierarchyDamping ^ step • detail state)
        Filter.atTop
        (nhds ((0 : ℝ) • detail state)) :=
    hierarchyDamping_pow_tendsto_zero.smul_const
      (detail state)
  simpa [nativeScaleHeat] using
    tendsto_const_nhds.add hdetail

/-- Every bounded native heat ray is Cauchy. -/
theorem nativeScaleHeat_cauchy
    {depth : ℕ}
    (state : RefinedCylinderSpace depth) :
    CauchySeq
      (fun step : ℕ => nativeScaleHeat step state) :=
  (nativeScaleHeat_tendsto_coarse state).cauchySeq

/-- The intrinsic energy ledger converges to the coarse-channel energy. -/
theorem nativeScaleHeat_energy_tendsto_coarse
    {depth : ℕ}
    (state : RefinedCylinderSpace depth) :
    Filter.Tendsto
      (fun step : ℕ =>
        refinedCylinderEnergy
          (nativeScaleHeat step state))
      Filter.atTop
      (nhds
        (refinedCylinderEnergy
          (coarseProjection state))) := by
  have hdetail :
      Filter.Tendsto
        (fun step : ℕ =>
          (hierarchyDamping ^ step) ^ 2 *
            refinedCylinderEnergy (detail state))
        Filter.atTop
        (nhds 0) := by
    simpa using
      (hierarchyDamping_pow_tendsto_zero.pow 2).mul_const
        (refinedCylinderEnergy (detail state))
  simpa only [refinedCylinderEnergy_nativeScaleHeat,
    add_zero] using
    tendsto_const_nhds.add hdetail

/-! ## The completed discrete heat potential -/

/--
The native detail tail whose `n`th term is the detail surviving after
`n` hierarchy damping steps.
-/
def nativeHeatTail
    {depth : ℕ}
    (state : RefinedCylinderSpace depth)
    (step : ℕ) :
    RefinedCylinderSpace depth :=
  hierarchyDamping ^ step • detail state

/-- The native detail tail is summable in every finite refined cylinder. -/
theorem nativeHeatTail_summable
    {depth : ℕ}
    (state : RefinedCylinderSpace depth) :
    Summable (nativeHeatTail state) := by
  exact
    (summable_geometric_of_norm_lt_one
      (by
        rw [Real.norm_eq_abs,
          abs_of_nonneg hierarchyDamping_nonneg]
        exact hierarchyDamping_lt_one)).smul_const
      (detail state)

/--
Completed discrete Hat heat potential.  This is the intrinsic geometric
resolvent at one bounded PF-refined cylinder.
-/
def nativeHeatPotential
    {depth : ℕ}
    (state : RefinedCylinderSpace depth) :
    RefinedCylinderSpace depth :=
  ∑' step : ℕ, nativeHeatTail state step

/-- Exact closed form of the completed native heat potential. -/
theorem nativeHeatPotential_eq
    {depth : ℕ}
    (state : RefinedCylinderSpace depth) :
    nativeHeatPotential state =
      (1 - hierarchyDamping)⁻¹ • detail state := by
  unfold nativeHeatPotential nativeHeatTail
  exact
    ((hasSum_geometric_of_lt_one
      hierarchyDamping_nonneg hierarchyDamping_lt_one).smul_const
      (detail state)).tsum_eq

/--
Resolvent law: applying the native one-step defect operator to the completed
heat potential recovers exactly the original Hat detail.
-/
theorem one_sub_damping_smul_nativeHeatPotential
    {depth : ℕ}
    (state : RefinedCylinderSpace depth) :
    (1 - hierarchyDamping) •
        nativeHeatPotential state =
      detail state := by
  rw [nativeHeatPotential_eq, smul_smul]
  have hne :
      1 - hierarchyDamping ≠ 0 := by
    linarith [hierarchyDamping_lt_one]
  rw [mul_inv_cancel₀ hne, one_smul]

/-! ## Transport to the actual analytic cylinder tower -/

/--
The PF-coarse part of an actual next-level Hat cylinder, transported through
the exact legal-prefix/child-slot decomposition.
-/
def towerCoarseProjection
    (depth : ℕ)
    (state : CylinderSpace depth.succ.succ) :
    CylinderSpace depth.succ.succ :=
  refinedToNextLinearEquiv depth
    (coarseProjection
      ((refinedToNextLinearEquiv depth).symm state))

/--
The native scale heat ray on an actual next-level cylinder in the analytic
Hat tower.
-/
def towerNativeScaleHeat
    (depth step : ℕ)
    (state : CylinderSpace depth.succ.succ) :
    CylinderSpace depth.succ.succ :=
  refinedToNextLinearEquiv depth
    (nativeScaleHeat step
      ((refinedToNextLinearEquiv depth).symm state))

/-- Scale zero is also the identity on an actual hierarchy cylinder. -/
@[simp]
theorem towerNativeScaleHeat_zero
    (depth : ℕ)
    (state : CylinderSpace depth.succ.succ) :
    towerNativeScaleHeat depth 0 state = state := by
  unfold towerNativeScaleHeat
  rw [nativeScaleHeat_zero,
    (refinedToNextLinearEquiv depth).apply_symm_apply]

/-- Exact integer semigroup law after transport to the actual cylinder tower. -/
theorem towerNativeScaleHeat_add
    (depth first second : ℕ)
    (state : CylinderSpace depth.succ.succ) :
    towerNativeScaleHeat depth (first + second) state =
      towerNativeScaleHeat depth first
        (towerNativeScaleHeat depth second state) := by
  unfold towerNativeScaleHeat
  rw [nativeScaleHeat_add]
  rw [(refinedToNextLinearEquiv depth).symm_apply_apply]

/-- Actual cylinder energy has the same exact native heat ledger. -/
theorem cylinderEnergy_towerNativeScaleHeat
    (depth step : ℕ)
    (state : CylinderSpace depth.succ.succ) :
    cylinderEnergy
        (towerNativeScaleHeat depth step state) =
      refinedCylinderEnergy
          (coarseProjection
            ((refinedToNextLinearEquiv depth).symm state)) +
        (hierarchyDamping ^ step) ^ 2 *
          refinedCylinderEnergy
            (detail
              ((refinedToNextLinearEquiv depth).symm state)) := by
  rw [towerNativeScaleHeat,
    cylinderEnergy_refinedToNext,
    refinedCylinderEnergy_nativeScaleHeat]

/--
Every native heat ray in the actual finite cylinder tower converges to its
transported PF-coarse state.
-/
theorem towerNativeScaleHeat_tendsto_coarse
    (depth : ℕ)
    (state : CylinderSpace depth.succ.succ) :
    Filter.Tendsto
      (fun step : ℕ =>
        towerNativeScaleHeat depth step state)
      Filter.atTop
      (nhds (towerCoarseProjection depth state)) := by
  have hcontinuous :
      Continuous
    (refinedToNextLinearEquiv depth :
          RefinedCylinderSpace depth.succ →
            CylinderSpace depth.succ.succ) :=
    LinearMap.continuous_of_finiteDimensional
      (refinedToNextLinearEquiv depth).toLinearMap
  exact
    (hcontinuous.tendsto
      (coarseProjection
        ((refinedToNextLinearEquiv depth).symm state))).comp
      (nativeScaleHeat_tendsto_coarse
        ((refinedToNextLinearEquiv depth).symm state))

/-- Actual finite-cylinder native heat rays are Cauchy. -/
theorem towerNativeScaleHeat_cauchy
    (depth : ℕ)
    (state : CylinderSpace depth.succ.succ) :
    CauchySeq
      (fun step : ℕ =>
        towerNativeScaleHeat depth step state) :=
  (towerNativeScaleHeat_tendsto_coarse depth state).cauchySeq

end

end AnalyticEEP
end HatHull
end EEPRH
