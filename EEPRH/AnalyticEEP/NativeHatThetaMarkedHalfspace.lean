import EEPRH.AnalyticEEP.NativeHatThetaChannelHilbert
import EEPRH.AnalyticEEP.NativeScaleOperator
import EEPRH.AnalyticEEP.NativeSelfDualThetaKernel

/-!
# The one-sided Hat theta carrier inside the marked two-sided scale orbit

The abstract Hat theta channel carrier is the unilateral Hilbert space
`ℓ²(ℕ, ℝ)`.  The native two-sided Hat hierarchy already contains an injective
integral marked orbit

`scale ↦ markedScaleHierarchy scale`.

This file realizes the one-sided carrier as the nonnegative half of that
genuine marked orbit.  A fixed unit vector in the native real Hat-energy
sector turns each real channel coefficient into a native Hat coefficient.
The resulting map is a linear isometry

`ℓ²(ℕ, ℝ) →ₗᵢ[ℝ] TwoSidedScaleHilbert`.

Under the marked-orbit sign convention, unilateral theta inflation is the
restriction of `scaleUnshiftCLM`, the inverse of the native two-sided scale
shift.  The range is therefore invariant in that direction.

The opposite direction is not invariant: it moves channel zero to marked
scale `-1`.  We prove the exact boundary decomposition

`scaleShift (embed x) =
    single(-1, x 0) + embed (leftShift x)`.

Thus the unilateral carrier is a genuine invariant halfspace of the
bilateral Hat carrier, and its coisometric deflation is the compression of
the opposite unitary shift.  It is not a reducing subspace.

This construction closes only the Hilbert-carrier bridge.  It does not
identify the algebraic Hat-Perron--Frobenius orbit with the collared hull's
dynamical spectrum, select an Euler/Xi arithmetic state, or imply the
Riemann hypothesis.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeHatThetaMarkedHalfspace

open scoped Classical ENNReal lp
open NativeHatThetaChannelHilbert

noncomputable section

/-! ## A unit native Hat coefficient -/

/--
The positive real-axis unit in the native Hat energy sector.

The raw coefficient `Hat.mk 1 0` has native squared energy `2`, so the
normalizing scalar is `√2 / 2`.
-/
def markedChannelUnit :
    Hat.RealEnergySector :=
  ⟨Hat.mk (Real.sqrt 2 / 2) 0⟩

@[simp]
theorem norm_markedChannelUnit :
    ‖markedChannelUnit‖ = 1 := by
  have hsqrt :
      (Real.sqrt 2) ^ 2 = 2 :=
    Real.sq_sqrt (by norm_num)
  have hsq :
      ‖markedChannelUnit‖ ^ 2 = 1 := by
    rw [Hat.RealEnergySector.norm_sq_eq_energy]
    change
      Hat.energy
          (Hat.mk (Real.sqrt 2 / 2) 0 :
            Hat.Coeff ℝ) =
        1
    rw [Hat.energy_mk]
    nlinarith
  nlinarith [norm_nonneg markedChannelUnit]

/-- Insert one native Hat coefficient at one marked integral scale. -/
def markedScaleInsertion
    (scale : ℤ) :
    Hat.RealEnergySector →ₗᵢ[ℝ]
      TwoSidedScaleHilbert where
  toLinearMap :=
    lp.lsingle
      (𝕜 := ℝ)
      (E := fun _ : TwoSidedHierarchy =>
        Hat.RealEnergySector)
      2 (markedScaleHierarchy scale)
  norm_map' coefficient := by
    exact
      lp.norm_single
        (p := (2 : ENNReal))
        (by norm_num) _ _

/--
Insert one real channel amplitude at one marked integral scale using the
fixed unit Hat coefficient.
-/
def markedScalarSingle
    (scale : ℤ) :
    ℝ →ₗᵢ[ℝ] TwoSidedScaleHilbert :=
  (markedScaleInsertion scale).comp
    (LinearIsometry.toSpanSingleton
      ℝ Hat.RealEnergySector
      norm_markedChannelUnit)

@[simp]
theorem markedScalarSingle_apply
    (scale : ℤ)
    (amplitude : ℝ) :
    markedScalarSingle scale amplitude =
      lp.single
        (E := fun _ : TwoSidedHierarchy =>
          Hat.RealEnergySector)
        2
        (markedScaleHierarchy scale)
        (amplitude • markedChannelUnit) := by
  change
    lp.single
        (E := fun _ : TwoSidedHierarchy =>
          Hat.RealEnergySector)
        2
        (markedScaleHierarchy scale)
        (amplitude • markedChannelUnit) =
      lp.single
        (E := fun _ : TwoSidedHierarchy =>
          Hat.RealEnergySector)
        2
        (markedScaleHierarchy scale)
        (amplitude • markedChannelUnit)
  rfl

/-! ## The nonnegative marked-orbit isometry -/

/-- The depth-`n` scalar channel inserted at marked integral scale `n`. -/
def nonnegativeMarkedChannel
    (depth : ℕ) :
    ℝ →ₗᵢ[ℝ] TwoSidedScaleHilbert :=
  markedScalarSingle (depth : ℤ)

/-- Distinct nonnegative marked scales carry orthogonal scalar channels. -/
theorem orthogonal_nonnegativeMarkedChannel :
    OrthogonalFamily ℝ
      (fun _ : ℕ => ℝ)
      nonnegativeMarkedChannel := by
  intro left right hleftRight
    leftAmplitude rightAmplitude
  change
    inner ℝ
        (lp.single
          (E := fun _ : TwoSidedHierarchy =>
            Hat.RealEnergySector)
          2
          (markedScaleHierarchy (left : ℤ))
          (leftAmplitude • markedChannelUnit))
        (lp.single
          (E := fun _ : TwoSidedHierarchy =>
            Hat.RealEnergySector)
          2
          (markedScaleHierarchy (right : ℤ))
          (rightAmplitude • markedChannelUnit)) =
      0
  rw [lp.inner_single_left]
  have hscale :
      markedScaleHierarchy (left : ℤ) ≠
        markedScaleHierarchy (right : ℤ) := by
    intro heq
    apply hleftRight
    exact_mod_cast markedScaleHierarchy_injective heq
  rw [lp.single_apply_ne
    (E := fun _ : TwoSidedHierarchy =>
      Hat.RealEnergySector)
    2
    (markedScaleHierarchy (right : ℤ))
    (rightAmplitude • markedChannelUnit)
    hscale]
  simp

/--
Zero extension of `ℓ²(ℕ, ℝ)` into the nonnegative part of the genuine marked
two-sided Hat hierarchy orbit.
-/
def markedHalfspaceEmbedding :
    HatThetaChannelHilbert →ₗᵢ[ℝ]
      TwoSidedScaleHilbert :=
  orthogonal_nonnegativeMarkedChannel.linearIsometry

@[simp]
theorem markedHalfspaceEmbedding_single
    (depth : ℕ)
    (amplitude : ℝ) :
    markedHalfspaceEmbedding
        (lp.single 2 depth amplitude) =
      markedScalarSingle (depth : ℤ) amplitude := by
  exact
    orthogonal_nonnegativeMarkedChannel
      |>.linearIsometry_apply_single amplitude

theorem norm_markedHalfspaceEmbedding
    (state : HatThetaChannelHilbert) :
    ‖markedHalfspaceEmbedding state‖ = ‖state‖ :=
  markedHalfspaceEmbedding.norm_map state

/-! ## Exact bilateral shift covariance -/

/-- The inverse two-sided scale shift advances an arbitrary marked singleton. -/
theorem scaleUnshiftCLM_marked_single
    (scale : ℤ)
    (coefficient : Hat.RealEnergySector) :
    scaleUnshiftCLM
        (lp.single 2
          (markedScaleHierarchy scale)
          coefficient) =
      lp.single 2
        (markedScaleHierarchy (scale + 1))
        coefficient := by
  rw [scaleUnshiftCLM_apply]
  change
    hilbertReindex
        TwoSidedHierarchy.shiftEquiv.symm
        (lp.single 2
          (markedScaleHierarchy scale)
          coefficient) =
      lp.single 2
        (markedScaleHierarchy (scale + 1))
        coefficient
  rw [hilbertReindex_single]
  congr 2
  exact unshift_markedScaleHierarchy scale

/-- The forward two-sided scale shift retreats an arbitrary marked singleton. -/
theorem scaleShiftCLM_marked_single
    (scale : ℤ)
    (coefficient : Hat.RealEnergySector) :
    scaleShiftCLM
        (lp.single 2
          (markedScaleHierarchy scale)
          coefficient) =
      lp.single 2
        (markedScaleHierarchy (scale - 1))
        coefficient := by
  rw [scaleShiftCLM_apply]
  change
    hilbertReindex
        TwoSidedHierarchy.shiftEquiv
        (lp.single 2
          (markedScaleHierarchy scale)
          coefficient) =
      lp.single 2
        (markedScaleHierarchy (scale - 1))
        coefficient
  rw [hilbertReindex_single]
  congr 2
  exact shift_markedScaleHierarchy scale

/-- The unilateral right shift advances every scalar singleton by one. -/
theorem hatInflationShift_single
    (depth : ℕ)
    (amplitude : ℝ) :
    hatInflationShift
        (lp.single 2 depth amplitude) =
      lp.single 2 (depth + 1) amplitude := by
  rw [hatInflationShift_apply]
  apply lp.ext
  funext target
  cases target with
  | zero =>
      simp
  | succ target =>
      rw [rightShift_succ_apply]
      by_cases htarget : target = depth
      · subst target
        simp
      · simp [lp.single_apply, htarget]

/--
Exact intertwining: unilateral theta inflation is the restriction of the
inverse native bilateral scale shift to the marked nonnegative halfspace.
-/
theorem scaleUnshiftCLM_markedHalfspaceEmbedding
    (state : HatThetaChannelHilbert) :
    scaleUnshiftCLM
        (markedHalfspaceEmbedding state) =
      markedHalfspaceEmbedding
        (hatInflationShift state) := by
  have hmaps :
      scaleUnshiftCLM.comp
          markedHalfspaceEmbedding.toContinuousLinearMap =
        markedHalfspaceEmbedding.toContinuousLinearMap.comp
          hatInflationShift.toContinuousLinearMap := by
    apply lp.ext_continuousLinearMap (p := 2)
      (by norm_num)
    intro depth
    apply ContinuousLinearMap.ext
    intro amplitude
    simp only [ContinuousLinearMap.comp_apply,
      lp.singleContinuousLinearMap_apply]
    change
      scaleUnshiftCLM
          (markedHalfspaceEmbedding
            (lp.single 2 depth amplitude)) =
        markedHalfspaceEmbedding
          (hatInflationShift
            (lp.single 2 depth amplitude))
    rw [markedHalfspaceEmbedding_single,
      hatInflationShift_single,
      markedHalfspaceEmbedding_single,
      markedScalarSingle_apply,
      scaleUnshiftCLM_marked_single,
      markedScalarSingle_apply]
    norm_num
  exact DFunLike.congr_fun hmaps state

/-! ## The invariant halfspace -/

/-- The closed nonnegative marked-orbit halfspace inside the bilateral carrier. -/
def markedThetaHalfspace :
    Submodule ℝ TwoSidedScaleHilbert :=
  LinearMap.range markedHalfspaceEmbedding.toLinearMap

/-- The marked nonnegative halfspace is closed because its embedding is isometric. -/
theorem isClosed_markedThetaHalfspace :
    IsClosed (markedThetaHalfspace :
      Set TwoSidedScaleHilbert) :=
  markedHalfspaceEmbedding.isometry
    |>.isUniformInducing
    |>.isComplete_range
    |>.isClosed

/-- The inverse scale shift preserves the marked nonnegative halfspace. -/
theorem scaleUnshiftCLM_mem_markedThetaHalfspace
    {state : TwoSidedScaleHilbert}
    (hstate : state ∈ markedThetaHalfspace) :
    scaleUnshiftCLM state ∈ markedThetaHalfspace := by
  rcases hstate with ⟨source, rfl⟩
  exact
    ⟨hatInflationShift source,
      (scaleUnshiftCLM_markedHalfspaceEmbedding
        source).symm⟩

/-! ## Exact opposite-shift boundary decomposition -/

/-- Embedding the one-sided base channel puts it at marked scale zero. -/
theorem markedHalfspaceEmbedding_baseChannel
    (state : HatThetaChannelHilbert) :
    markedHalfspaceEmbedding
        (baseChannel state) =
      markedScalarSingle 0 (state 0) := by
  rw [baseChannel]
  exact markedHalfspaceEmbedding_single 0 (state 0)

/-- A marked scalar singleton retreats by one scale under the forward shift. -/
theorem scaleShiftCLM_markedScalarSingle
    (scale : ℤ)
    (amplitude : ℝ) :
    scaleShiftCLM
        (markedScalarSingle scale amplitude) =
      markedScalarSingle (scale - 1) amplitude := by
  rw [markedScalarSingle_apply,
    scaleShiftCLM_marked_single,
    markedScalarSingle_apply]

/--
Exact boundary ledger for the opposite unitary direction.

The base channel exits the nonnegative halfspace at marked scale `-1`; every
successor channel compresses to the ordinary one-sided left shift.
-/
theorem scaleShiftCLM_markedHalfspaceEmbedding
    (state : HatThetaChannelHilbert) :
    scaleShiftCLM
        (markedHalfspaceEmbedding state) =
      markedScalarSingle (-1) (state 0) +
        markedHalfspaceEmbedding
          (hatDeflationShift state) := by
  calc
    scaleShiftCLM
        (markedHalfspaceEmbedding state) =
      scaleShiftCLM
        (markedHalfspaceEmbedding
          (baseChannel state +
            rightShift (leftShift state))) := by
              rw [baseChannel_add_shift_tail]
    _ =
      scaleShiftCLM
          (markedHalfspaceEmbedding
            (baseChannel state)) +
        scaleShiftCLM
          (markedHalfspaceEmbedding
            (rightShift (leftShift state))) := by
              rw [markedHalfspaceEmbedding.map_add,
                scaleShiftCLM.map_add]
    _ =
      markedScalarSingle (-1) (state 0) +
        markedHalfspaceEmbedding
          (leftShift state) := by
            rw [markedHalfspaceEmbedding_baseChannel,
              scaleShiftCLM_markedScalarSingle]
            norm_num
            rw [← hatInflationShift_apply,
              ← scaleUnshiftCLM_markedHalfspaceEmbedding]
            simp [scaleUnshiftCLM_apply]
    _ =
      markedScalarSingle (-1) (state 0) +
        markedHalfspaceEmbedding
          (hatDeflationShift state) := by
            rw [hatDeflationShift_apply]

/-- The escaped boundary channel is orthogonal to the remaining halfspace. -/
theorem boundary_orthogonal_markedHalfspace
    (amplitude : ℝ)
    (state : HatThetaChannelHilbert) :
    inner ℝ
        (markedScalarSingle (-1) amplitude)
        (markedHalfspaceEmbedding state) =
      0 := by
  rw [markedScalarSingle_apply]
  change
    inner ℝ
        (lp.single 2
          (markedScaleHierarchy (-1))
          (amplitude • markedChannelUnit))
        (orthogonal_nonnegativeMarkedChannel.linearIsometry
          state) =
      0
  let boundary :
      TwoSidedScaleHilbert :=
    lp.single 2
      (markedScaleHierarchy (-1))
      (amplitude • markedChannelUnit)
  have hsum :=
    orthogonal_nonnegativeMarkedChannel
      |>.hasSum_linearIsometry state
  have hinner :=
    hsum.mapL (innerSL ℝ boundary)
  have hinner_eq :
      (∑' depth : ℕ,
        inner ℝ boundary
          (nonnegativeMarkedChannel depth
            (state depth))) =
        inner ℝ boundary
          (orthogonal_nonnegativeMarkedChannel.linearIsometry
            state) := by
    simpa only [innerSL_apply_apply] using
      hinner.tsum_eq
  change
    inner ℝ boundary
        (orthogonal_nonnegativeMarkedChannel.linearIsometry
          state) =
      0
  rw [← hinner_eq]
  have hterm :
      ∀ depth : ℕ,
        inner ℝ boundary
            (nonnegativeMarkedChannel depth
              (state depth)) =
          0 := by
    intro depth
    change
      inner ℝ
          (lp.single
            (E := fun _ : TwoSidedHierarchy =>
              Hat.RealEnergySector)
            2
            (markedScaleHierarchy (-1))
            (amplitude • markedChannelUnit))
          (lp.single
            (E := fun _ : TwoSidedHierarchy =>
              Hat.RealEnergySector)
            2
            (markedScaleHierarchy (depth : ℤ))
            (state depth • markedChannelUnit)) =
        0
    rw [lp.inner_single_left]
    have hscale :
        markedScaleHierarchy (-1) ≠
          markedScaleHierarchy (depth : ℤ) := by
      intro heq
      have :=
        markedScaleHierarchy_injective heq
      omega
    rw [lp.single_apply_ne
      (E := fun _ : TwoSidedHierarchy =>
        Hat.RealEnergySector)
      2
      (markedScaleHierarchy (depth : ℤ))
      (state depth • markedChannelUnit)
      hscale]
    simp
  simp only [hterm, tsum_zero]

end

end NativeHatThetaMarkedHalfspace
end AnalyticEEP
end HatHull
end EEPRH
