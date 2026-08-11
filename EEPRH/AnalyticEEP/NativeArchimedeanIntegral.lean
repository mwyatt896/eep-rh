import EEPRH.AnalyticEEP.NativeArchimedeanCompletion
import Mathlib.MeasureTheory.Integral.ExpDecay

/-!
# Bounded Bochner integration of the native Hat heat trajectory

The intrinsic finite-cylinder heat flow splits into a stationary
Perron--Frobenius coarse channel and the decaying trajectory

`heatDamping t • detail state`.

This module integrates that trajectory directly as a real Bochner integral.
It proves both the exact finite-time formula

`∫ t in 0..T, exp(-t) • detail = (1 - exp(-T)) • detail`

and the exact completed formula

`∫ t in (0,∞), exp(-t) • detail = detail`.

Consequently the completed heat integral is an intrinsic right inverse for
the bounded Hat detail generator.  It is killed by PF coarsening and commutes
with chirality.  The construction is transported to the actual legal
cylinder tower as well.

No complex scalar, Gamma function, zeta function, Xi function, or spectral
determinant is imported or used.  This closes the bounded
integral/completion interface; it does not define `GammaEEP`, since no
Mellin-weighted family or Gamma functional equation has yet been
constructed.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP

open Real Set Filter MeasureTheory intervalIntegral
open scoped Topology

noncomputable section

/-! ## Scalar decay integral, proved without a Gamma dependency -/

/-- Exact finite integral of the scalar Hat heat damping. -/
theorem intervalIntegral_heatDamping
    (horizon : ℝ) :
    (∫ time : ℝ in 0..horizon,
      heatDamping time) =
      1 - Real.exp (-horizon) := by
  unfold heatDamping
  rw [intervalIntegral.integral_deriv_eq_sub'
    (fun time : ℝ => -Real.exp (-time))]
  · simp
    ring
  · funext time
    simpa using
      ((hasDerivAt_id time).neg.exp.neg).deriv
  · intro time htime
    fun_prop
  · fun_prop

/-- The scalar Hat heat damping is integrable on nonnegative scale time. -/
theorem heatDamping_integrableOn_Ioi_zero :
    IntegrableOn heatDamping (Ioi 0) := by
  change
    IntegrableOn
      (fun time : ℝ => Real.exp (-time))
      (Ioi 0)
  convert
    (exp_neg_integrableOn_Ioi 0
      (b := 1) (by norm_num)) using 1
  funext time
  congr 1
  ring

/--
The full nonnegative-time mass of the scalar Hat heat damping is one.
-/
theorem integral_heatDamping_Ioi_zero :
    (∫ time : ℝ in Ioi 0,
      heatDamping time) = 1 := by
  have himproper :=
    MeasureTheory.intervalIntegral_tendsto_integral_Ioi
      (f := heatDamping)
      0 heatDamping_integrableOn_Ioi_zero tendsto_id
  have hfinite :
      Tendsto
        (fun horizon : ℝ =>
          ∫ time : ℝ in 0..horizon,
            heatDamping time)
        atTop (nhds 1) := by
    have hdecay :
        Tendsto
          (fun horizon : ℝ =>
            Real.exp (-horizon))
          atTop (nhds 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero
    have hclosed :
        Tendsto
          (fun horizon : ℝ =>
            (1 : ℝ) - Real.exp (-horizon))
          atTop (nhds 1) := by
      simpa using
        (tendsto_const_nhds.sub hdecay :
          Tendsto
            (fun horizon : ℝ =>
              (1 : ℝ) - Real.exp (-horizon))
            atTop (nhds ((1 : ℝ) - 0)))
    exact hclosed.congr
      (fun horizon =>
        (intervalIntegral_heatDamping horizon).symm)
  exact tendsto_nhds_unique himproper hfinite

/-! ## Vector-valued native Hat heat trajectory -/

/--
Decaying detail component of the intrinsic Hat heat flow.
-/
def hatDetailTrajectory
    {depth : ℕ}
    (state : RefinedCylinderSpace depth)
    (time : ℝ) :
    RefinedCylinderSpace depth :=
  heatDamping time • detail state

/-- The native Hat detail trajectory is continuous in scale time. -/
theorem continuous_hatDetailTrajectory
    {depth : ℕ}
    (state : RefinedCylinderSpace depth) :
    Continuous (hatDetailTrajectory state) := by
  unfold hatDetailTrajectory heatDamping
  fun_prop

/-- Every bounded native Hat detail trajectory is Bochner integrable. -/
theorem hatDetailTrajectory_integrableOn_Ioi_zero
    {depth : ℕ}
    (state : RefinedCylinderSpace depth) :
    IntegrableOn
      (hatDetailTrajectory state) (Ioi 0) := by
  exact
    heatDamping_integrableOn_Ioi_zero.smul_const
      (detail state)

/-- Finite-time Bochner integral of one native Hat detail trajectory. -/
def finiteNativeHeatIntegral
    {depth : ℕ}
    (horizon : ℝ)
    (state : RefinedCylinderSpace depth) :
    RefinedCylinderSpace depth :=
  ∫ time : ℝ in 0..horizon,
    hatDetailTrajectory state time

/-- Exact finite-time native Hat heat integral. -/
theorem finiteNativeHeatIntegral_eq
    {depth : ℕ}
    (horizon : ℝ)
    (state : RefinedCylinderSpace depth) :
    finiteNativeHeatIntegral horizon state =
      (1 - Real.exp (-horizon)) • detail state := by
  unfold finiteNativeHeatIntegral
    hatDetailTrajectory
  rw [intervalIntegral.integral_smul_const]
  rw [intervalIntegral_heatDamping]

/--
Finite-time integral of the full heat flow: a linear coarse drift plus the
bounded completed detail contribution.
-/
theorem intervalIntegral_hatHeat
    {depth : ℕ}
    (horizon : ℝ)
    (state : RefinedCylinderSpace depth) :
    (∫ time : ℝ in 0..horizon,
      hatHeat time state) =
      horizon • coarseProjection state +
        finiteNativeHeatIntegral horizon state := by
  have hcoarse :
      IntervalIntegrable
        (fun _ : ℝ => coarseProjection state)
        volume 0 horizon :=
    continuous_const.intervalIntegrable 0 horizon
  have hdetail :
      IntervalIntegrable
        (hatDetailTrajectory state)
        volume 0 horizon :=
    (continuous_hatDetailTrajectory state).intervalIntegrable
      0 horizon
  unfold hatHeat
  change
    (∫ time : ℝ in 0..horizon,
      (fun _ : ℝ => coarseProjection state) time +
        hatDetailTrajectory state time) =
      _
  rw [intervalIntegral.integral_add hcoarse hdetail]
  rw [intervalIntegral.integral_const]
  simp [finiteNativeHeatIntegral]

/--
Completed nonnegative-time Bochner integral of the native detail trajectory.
-/
def completedNativeHeatIntegral
    {depth : ℕ}
    (state : RefinedCylinderSpace depth) :
    RefinedCylinderSpace depth :=
  ∫ time : ℝ in Ioi 0,
    hatDetailTrajectory state time

/--
The completed native heat integral recovers exactly the original Hat detail.
-/
theorem completedNativeHeatIntegral_eq_detail
    {depth : ℕ}
    (state : RefinedCylinderSpace depth) :
    completedNativeHeatIntegral state =
      detail state := by
  unfold completedNativeHeatIntegral
    hatDetailTrajectory
  rw [_root_.integral_smul_const]
  rw [integral_heatDamping_Ioi_zero, one_smul]

/-- Finite native heat integrals converge to the completed Bochner integral. -/
theorem finiteNativeHeatIntegral_tendsto_completed
    {depth : ℕ}
    (state : RefinedCylinderSpace depth) :
    Tendsto
      (fun horizon : ℝ =>
        finiteNativeHeatIntegral horizon state)
      atTop
      (nhds (completedNativeHeatIntegral state)) := by
  rw [completedNativeHeatIntegral_eq_detail]
  have hscalar :
      Tendsto
        (fun horizon : ℝ =>
          (1 : ℝ) - Real.exp (-horizon))
        atTop (nhds 1) := by
    simpa using
      (tendsto_const_nhds.sub
        Real.tendsto_exp_neg_atTop_nhds_zero :
        Tendsto
          (fun horizon : ℝ =>
            (1 : ℝ) - Real.exp (-horizon))
          atTop (nhds ((1 : ℝ) - 0)))
  have hvector :=
    hscalar.smul_const (detail state)
  simpa only [finiteNativeHeatIntegral_eq,
    one_smul] using hvector

/-! ## Coarsening and chirality covariance -/

/-- PF coarsening kills every finite-time detail integral. -/
theorem average_finiteNativeHeatIntegral
    {depth : ℕ}
    (horizon : ℝ)
    (state : RefinedCylinderSpace depth) :
    average (finiteNativeHeatIntegral horizon state) =
      0 := by
  rw [finiteNativeHeatIntegral_eq,
    average_smul, average_detail]
  simp

/-- PF coarsening kills the completed detail integral. -/
theorem average_completedNativeHeatIntegral
    {depth : ℕ}
    (state : RefinedCylinderSpace depth) :
    average (completedNativeHeatIntegral state) =
      0 := by
  rw [completedNativeHeatIntegral_eq_detail,
    average_detail]

/-- Finite native heat integration commutes with Hat chirality. -/
theorem refinedReflect_finiteNativeHeatIntegral
    {depth : ℕ}
    (horizon : ℝ)
    (state : RefinedCylinderSpace depth) :
    refinedReflect
        (finiteNativeHeatIntegral horizon state) =
      finiteNativeHeatIntegral horizon
        (refinedReflect state) := by
  rw [finiteNativeHeatIntegral_eq,
    finiteNativeHeatIntegral_eq,
    refinedReflect_smul,
    refinedReflect_detail]

/-- Completed native heat integration commutes with Hat chirality. -/
theorem refinedReflect_completedNativeHeatIntegral
    {depth : ℕ}
    (state : RefinedCylinderSpace depth) :
    refinedReflect
        (completedNativeHeatIntegral state) =
      completedNativeHeatIntegral
        (refinedReflect state) := by
  rw [completedNativeHeatIntegral_eq_detail,
    completedNativeHeatIntegral_eq_detail,
    refinedReflect_detail]

/-! ## Transport to the actual legal-cylinder tower -/

/-- Completed native heat integral on one actual next-level cylinder. -/
def towerCompletedNativeHeatIntegral
    (depth : ℕ)
    (state : CylinderSpace depth.succ.succ) :
    CylinderSpace depth.succ.succ :=
  refinedToNextLinearEquiv depth
    (completedNativeHeatIntegral
      ((refinedToNextLinearEquiv depth).symm state))

/-- The actual-tower integral is exactly the transported Hat detail. -/
theorem towerCompletedNativeHeatIntegral_eq
    (depth : ℕ)
    (state : CylinderSpace depth.succ.succ) :
    towerCompletedNativeHeatIntegral depth state =
      refinedToNextLinearEquiv depth
        (detail
          ((refinedToNextLinearEquiv depth).symm state)) := by
  unfold towerCompletedNativeHeatIntegral
  rw [completedNativeHeatIntegral_eq_detail]

/-- Actual PF tower coarsening kills the completed native heat integral. -/
theorem towerAverage_completedNativeHeatIntegral
    (depth : ℕ)
    (state : CylinderSpace depth.succ.succ) :
    towerAverage depth
        (towerCompletedNativeHeatIntegral depth state) =
      0 := by
  change
    average
      ((refinedToNextLinearEquiv depth).symm
        (towerCompletedNativeHeatIntegral depth state)) =
      0
  rw [towerCompletedNativeHeatIntegral_eq]
  rw [(refinedToNextLinearEquiv depth).symm_apply_apply]
  exact
    average_detail
      ((refinedToNextLinearEquiv depth).symm state)

end

end AnalyticEEP
end HatHull
end EEPRH
