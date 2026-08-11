import EEPRH.AnalyticEEP.NativeScaleOperator

/-!
# A non-circular self-dual native Hat scale kernel

This module constructs an actual infinite, square-summable state on the
two-sided legal Hat hierarchy.  It is independent of any Gamma, zeta, Xi,
Poisson, or desired functional-equation input.

The construction uses a bi-infinite all-`H` hierarchy with one marked legal
`H → H` child slot.  Moving the marker through integral hierarchy scales
gives an injective copy of `ℤ` inside the genuine two-sided Hat state space.
Geometrically decaying coefficients on that orbit define a convergent Hilbert
series.  The resulting kernel family has:

* an exact native scale-translation law;
* an exact reflection law under `n ↦ -n`; and
* a central kernel fixed by that reflection.

The final section deliberately types the stronger analytic bridge that would
identify this native kernel with a Poisson/theta transform.  No inhabitant of
that bridge is assumed.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP

open scoped Classical lp

noncomputable section

/-! ## A genuine integral orbit of legal Hat hierarchies -/

/-- A nonstationary but still legal `H → H` marker step. -/
def markedHStep : HierarchyStep :=
  ⟨MetaTile.H, ⟨1, by decide⟩⟩

@[simp]
theorem markedHStep_parent :
    markedHStep.parent = MetaTile.H :=
  rfl

@[simp]
theorem markedHStep_child :
    markedHStep.child = MetaTile.H :=
  rfl

/-- Legal all-`H` step sequence with one marked child slot. -/
def markedScaleStep
    (center scale : ℤ) :
    HierarchyStep :=
  if scale = center then markedHStep else stationaryHStep

@[simp]
theorem markedScaleStep_parent
    (center scale : ℤ) :
    (markedScaleStep center scale).parent = MetaTile.H := by
  unfold markedScaleStep
  split <;> simp

@[simp]
theorem markedScaleStep_child
    (center scale : ℤ) :
    (markedScaleStep center scale).child = MetaTile.H := by
  unfold markedScaleStep
  split <;> simp

/--
A legal two-sided all-`H` hierarchy with one distinguished canonical child
slot at `center`.
-/
def markedScaleHierarchy
  (center : ℤ) :
    TwoSidedHierarchy where
  step scale := markedScaleStep center scale
  compatible scale := by
    simp

@[simp]
theorem markedScaleHierarchy_step
    (center scale : ℤ) :
    (markedScaleHierarchy center).step scale =
      markedScaleStep center scale :=
  rfl

/-- Distinct marker locations give distinct legal two-sided hierarchies. -/
theorem markedScaleHierarchy_injective :
    Function.Injective markedScaleHierarchy := by
  intro left right heq
  by_contra hne
  have hstep :=
    congrFun
      (congrArg TwoSidedHierarchy.step heq)
      left
  change
    markedScaleStep left left =
      markedScaleStep right left at hstep
  have hmarked :
      markedHStep = stationaryHStep := by
    simpa [markedScaleStep, hne] using hstep
  have hslot :=
    congrArg
      (fun step : HierarchyStep => step.2.1)
      hmarked
  change (1 : ℕ) = 0 at hslot
  omega

/-- Inflation shifts the marker one unit toward negative scale. -/
theorem shift_markedScaleHierarchy
    (center : ℤ) :
    TwoSidedHierarchy.shift
        (markedScaleHierarchy center) =
      markedScaleHierarchy (center - 1) := by
  apply TwoSidedHierarchy.ext
  funext scale
  simp only [TwoSidedHierarchy.shift_step,
    markedScaleHierarchy_step]
  unfold markedScaleStep
  split_ifs <;> try omega
  all_goals rfl

/-- Deflation shifts the marker one unit toward positive scale. -/
theorem unshift_markedScaleHierarchy
    (center : ℤ) :
    TwoSidedHierarchy.unshift
        (markedScaleHierarchy center) =
      markedScaleHierarchy (center + 1) := by
  apply TwoSidedHierarchy.ext
  funext scale
  simp only [TwoSidedHierarchy.unshift_step,
    markedScaleHierarchy_step]
  unfold markedScaleStep
  split_ifs <;> try omega
  all_goals rfl

/-! ## The orthogonal marker basis -/

/-- A fixed nonzero native Hat energy coefficient for every scale marker. -/
def selfDualKernelCoefficient :
    Hat.RealEnergySector :=
  ⟨Hat.mk 1 0⟩

/-- Hilbert basis state supported on the marker at one integral scale. -/
def markedScaleBasis
    (center : ℤ) :
    TwoSidedScaleHilbert :=
  lp.single 2
    (markedScaleHierarchy center)
    (selfDualKernelCoefficient :
      (fun _ : TwoSidedHierarchy =>
        Hat.RealEnergySector)
        (markedScaleHierarchy center))

/-- The marker basis has the fixed coefficient norm. -/
@[simp]
theorem norm_markedScaleBasis
    (center : ℤ) :
    ‖markedScaleBasis center‖ =
      ‖selfDualKernelCoefficient‖ := by
  exact lp.norm_single (by norm_num) _ _

/-- Reindexing an `ℓ²` singleton moves its support by the equivalence. -/
theorem hilbertReindex_single
    (equiv :
      TwoSidedHierarchy ≃ TwoSidedHierarchy)
    (hierarchy : TwoSidedHierarchy)
    (coefficient : Hat.RealEnergySector) :
    hilbertReindex equiv
        (lp.single 2 hierarchy coefficient) =
      lp.single 2 (equiv hierarchy) coefficient := by
  apply lp.ext
  funext target
  simp only [hilbertReindex_apply, lp.single_apply]
  by_cases htarget : target = equiv hierarchy
  · subst target
    simp
  · have hsource :
        equiv.symm target ≠ hierarchy := by
      intro heq
      apply htarget
      simpa using congrArg equiv heq
    simp [htarget, hsource]

/-- The native unitary scale shift advances the marker basis exactly. -/
theorem unitaryScaleShift_markedScaleBasis
    (center : ℤ) :
    unitaryScaleShift
        (markedScaleBasis center) =
      markedScaleBasis (center - 1) := by
  change
    hilbertReindex TwoSidedHierarchy.shiftEquiv
        (lp.single 2
          (markedScaleHierarchy center)
          selfDualKernelCoefficient) =
      lp.single 2
        (markedScaleHierarchy (center - 1))
        selfDualKernelCoefficient
  rw [hilbertReindex_single]
  congr 2
  exact shift_markedScaleHierarchy center

/-- The inverse native scale shift retreats the marker basis exactly. -/
theorem unitaryScaleUnshift_markedScaleBasis
    (center : ℤ) :
    unitaryScaleShift.symm
        (markedScaleBasis center) =
      markedScaleBasis (center + 1) := by
  change
    hilbertReindex TwoSidedHierarchy.shiftEquiv.symm
        (lp.single 2
          (markedScaleHierarchy center)
          selfDualKernelCoefficient) =
      lp.single 2
        (markedScaleHierarchy (center + 1))
        selfDualKernelCoefficient
  rw [hilbertReindex_single]
  congr 2
  exact unshift_markedScaleHierarchy center

/-! ## The infinite self-dual kernel family -/

/-- Symmetric geometric weight on the native integral scale line. -/
def selfDualScaleWeight
    (scale : ℤ) :
    ℝ :=
  ((1 : ℝ) / 2) ^ scale.natAbs

@[simp]
theorem selfDualScaleWeight_neg
    (scale : ℤ) :
    selfDualScaleWeight (-scale) =
      selfDualScaleWeight scale := by
  simp [selfDualScaleWeight]

/-- Native scale weights are nonnegative. -/
theorem selfDualScaleWeight_nonneg
    (scale : ℤ) :
    0 ≤ selfDualScaleWeight scale := by
  exact pow_nonneg (by norm_num) _

/-- Kernel summand centered at the integral hierarchy scale `center`. -/
def selfDualKernelTerm
    (center scale : ℤ) :
    TwoSidedScaleHilbert :=
  selfDualScaleWeight (scale - center) •
    markedScaleBasis scale

/-- The scalar geometric weight is summable on both sides of `ℤ`. -/
theorem summable_selfDualScaleWeight :
    Summable selfDualScaleWeight := by
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · simpa [selfDualScaleWeight] using
      summable_geometric_two
  · simpa [selfDualScaleWeight] using
      summable_geometric_two

/-- Translating the center preserves summability of the scale weights. -/
theorem summable_selfDualScaleWeight_sub
    (center : ℤ) :
    Summable
      (fun scale : ℤ =>
        selfDualScaleWeight (scale - center)) := by
  let translate : Equiv.Perm ℤ :=
    Equiv.subRight center
  exact
    ((translate.summable_iff
      (f := selfDualScaleWeight)).mpr
        summable_selfDualScaleWeight)

/-- The Hilbert-valued kernel series converges absolutely. -/
theorem summable_selfDualKernelTerm
    (center : ℤ) :
    Summable (selfDualKernelTerm center) := by
  apply Summable.of_norm
  have hweight :=
    (summable_selfDualScaleWeight_sub center).mul_right
      ‖selfDualKernelCoefficient‖
  simpa only [selfDualKernelTerm, norm_smul,
    norm_markedScaleBasis, Real.norm_eq_abs,
    abs_of_nonneg (selfDualScaleWeight_nonneg _)] using
      hweight

/--
The native infinite Hat scale kernel centered at `center`.

This is a genuine convergent vector in the existing two-sided hierarchy
Hilbert space, not a formal series and not a desired functional equation.
-/
def nativeSelfDualKernel
    (center : ℤ) :
    TwoSidedScaleHilbert :=
  ∑' scale : ℤ,
    selfDualKernelTerm center scale

/-! ## Exact scale and reflection laws -/

/-- Inflation translates the center of the infinite kernel by one scale. -/
theorem scaleShift_nativeSelfDualKernel
    (center : ℤ) :
    scaleShiftCLM
        (nativeSelfDualKernel center) =
      nativeSelfDualKernel (center - 1) := by
  rw [nativeSelfDualKernel]
  rw [scaleShiftCLM.map_tsum
    (summable_selfDualKernelTerm center)]
  calc
    (∑' scale : ℤ,
        scaleShiftCLM
          (selfDualKernelTerm center scale)) =
      ∑' scale : ℤ,
        scaleShiftCLM
          (selfDualKernelTerm center (scale + 1)) := by
            symm
            exact
              (Equiv.addRight (1 : ℤ)).tsum_eq
                (fun scale : ℤ =>
                  scaleShiftCLM
                    (selfDualKernelTerm center scale))
    _ =
      ∑' scale : ℤ,
        selfDualKernelTerm (center - 1) scale := by
          apply tsum_congr
          intro scale
          unfold selfDualKernelTerm
          rw [map_smul]
          rw [scaleShiftCLM_apply,
            unitaryScaleShift_markedScaleBasis]
          rw [show scale + 1 - 1 = scale by ring]
          rw [show
            scale + 1 - center =
              scale - (center - 1) by ring]
    _ = nativeSelfDualKernel (center - 1) :=
      rfl

/-- Deflation translates the center of the infinite kernel oppositely. -/
theorem scaleUnshift_nativeSelfDualKernel
    (center : ℤ) :
    scaleUnshiftCLM
        (nativeSelfDualKernel center) =
      nativeSelfDualKernel (center + 1) := by
  have hshift :=
    scaleShift_nativeSelfDualKernel (center + 1)
  have hcenter :
      center + 1 - 1 = center := by ring
  rw [hcenter] at hshift
  have :=
    congrArg scaleUnshiftCLM hshift
  simpa [scaleShiftCLM_apply,
    scaleUnshiftCLM_apply] using this.symm

/--
Reverse the scale orientation of the kernel series.

This is defined from the independently constructed marker orbit and
`n ↦ -n`, not from a functional equation.
-/
def reflectedNativeSelfDualKernel
    (center : ℤ) :
    TwoSidedScaleHilbert :=
  ∑' scale : ℤ,
    selfDualScaleWeight (scale - center) •
      markedScaleBasis (-scale)

/-- The reflected kernel series is absolutely convergent. -/
theorem summable_reflectedNativeSelfDualKernelTerm
    (center : ℤ) :
    Summable
      (fun scale : ℤ =>
        selfDualScaleWeight (scale - center) •
          markedScaleBasis (-scale)) := by
  apply Summable.of_norm
  have hweight :=
    (summable_selfDualScaleWeight_sub center).mul_right
      ‖selfDualKernelCoefficient‖
  simpa only [selfDualKernelTerm, norm_smul,
    norm_markedScaleBasis,
    Real.norm_eq_abs,
    abs_of_nonneg (selfDualScaleWeight_nonneg _)] using
      hweight

/-- Exact scale-reflection law for the independently constructed kernel. -/
theorem reflectedNativeSelfDualKernel_eq
    (center : ℤ) :
    reflectedNativeSelfDualKernel center =
      nativeSelfDualKernel (-center) := by
  unfold reflectedNativeSelfDualKernel
  rw [nativeSelfDualKernel]
  rw [←
    (Equiv.neg ℤ).tsum_eq
      (selfDualKernelTerm (-center))]
  apply tsum_congr
  intro scale
  unfold selfDualKernelTerm
  congr 1
  change
    selfDualScaleWeight (scale - center) =
      selfDualScaleWeight (-scale - -center)
  have harg :
      -scale - -center =
        -(scale - center) := by
    ring
  rw [harg, selfDualScaleWeight_neg]

/-- The center-zero infinite Hat kernel is exactly self-dual. -/
theorem nativeSelfDualKernel_zero_reflection :
    reflectedNativeSelfDualKernel 0 =
      nativeSelfDualKernel 0 := by
  simpa using reflectedNativeSelfDualKernel_eq 0

/-! ## The exact unproved analytic boundary -/

/--
A continuous Poisson realization of the native discrete kernel.

An inhabitant must be independently constructed.  The fields require:

* a positive-time continuous family;
* agreement with the proved discrete kernels at integral scales;
* a bounded orientation-reversal operator; and
* reciprocal-time covariance produced by that operator.

No inhabitant, functional equation, or classical theta identification is
declared in this module.
-/
structure NativePoissonBridge where
  continuousKernel :
    ℝ → TwoSidedScaleHilbert
  continuousKernel_continuous :
    Continuous continuousKernel
  scaleReflection :
    TwoSidedScaleHilbert →L[ℝ]
      TwoSidedScaleHilbert
  scaleReflection_involutive :
    Function.Involutive scaleReflection
  discrete_agreement :
    ∀ center : ℤ,
      continuousKernel center =
        nativeSelfDualKernel center
  reciprocal_covariance :
    ∀ time : ℝ,
      0 < time →
      continuousKernel time⁻¹ =
        scaleReflection (continuousKernel time)

end

end AnalyticEEP
end HatHull
end EEPRH
