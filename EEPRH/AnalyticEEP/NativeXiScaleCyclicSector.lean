import EEPRH.AnalyticEEP.NativeXiHatOperator

/-!
# The distinguished native Xi scale-cyclic sector

The earlier scalar Euler coupling admitted only a cyclic sector parameterized
by an arbitrary seed.  The global intrinsic Xi operator now supplies a
fixed, explicit seed on the genuine two-channel Hat scale Hilbert carrier: apply
the Xi operator to the fixed legal Hat test state.

This file constructs the integral inflation/deflation orbit of that seed and
its closed real span.  It proves:

* exact critical reflection of the seed and sector;
* invariance under both Hat inflation and deflation;
* the seed vanishes exactly at a native Xi zero; and
* the closed cyclic sector is trivial exactly at a native Xi zero.

Thus the distinguished Euler/Xi cyclic sector is now constructed
intrinsically.  These facts do not locate a zero: unitary scale transport
preserves every orbit norm and is not the zero-mode passivity inequality
needed for a critical-line theorem.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeXiCyclic

open scoped Classical Topology RealInnerProductSpace
open NativeSpectralHatCoupling
open NativeXiHatOperator
open NativeCompletedXiEEP
open NativeSplitMellinContinuation

noncomputable section

/-! ## The two-channel unitary Hat scale flow -/

/-- Inverse diagonal Hat scale action on the two-channel carrier. -/
def coupledHatScaleUnshiftAction
    (state : SpectralHatHilbert) :
    SpectralHatHilbert :=
  spectralHatMk
    (unitaryScaleShift.symm (spectralHatRe state))
    (unitaryScaleShift.symm (spectralHatIm state))

/-- The diagonal Hat scale shift as a real-linear equivalence. -/
def coupledHatScaleShiftLinearEquiv :
    SpectralHatHilbert ≃ₗ[ℝ] SpectralHatHilbert where
  toFun := coupledHatScaleShiftAction
  invFun := coupledHatScaleUnshiftAction
  left_inv state := by
    apply spectralHat_ext <;>
      simp [coupledHatScaleShiftAction,
        coupledHatScaleUnshiftAction]
  right_inv state := by
    apply spectralHat_ext <;>
      simp [coupledHatScaleShiftAction,
        coupledHatScaleUnshiftAction]
  map_add' left right := by
    apply spectralHat_ext <;>
      simp [coupledHatScaleShiftAction]
  map_smul' scalar state := by
    apply spectralHat_ext <;>
      simp [coupledHatScaleShiftAction]

/-- The diagonal two-channel Hat scale shift is a real-linear isometry. -/
def coupledHatScaleShiftEquiv :
    SpectralHatHilbert ≃ₗᵢ[ℝ] SpectralHatHilbert :=
  LinearIsometryEquiv.mk
    coupledHatScaleShiftLinearEquiv
    norm_coupledHatScaleShiftAction

/-- Inflation on both native phase channels as a bounded real-linear map. -/
def coupledHatScaleShiftCLM :
    SpectralHatHilbert →L[ℝ] SpectralHatHilbert :=
  coupledHatScaleShiftEquiv.toContinuousLinearEquiv.toContinuousLinearMap

/-- Deflation on both native phase channels as a bounded real-linear map. -/
def coupledHatScaleUnshiftCLM :
    SpectralHatHilbert →L[ℝ] SpectralHatHilbert :=
  coupledHatScaleShiftEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap

@[simp]
theorem coupledHatScaleShiftEquiv_apply
    (state : SpectralHatHilbert) :
    coupledHatScaleShiftEquiv state =
      coupledHatScaleShiftOperator state :=
  rfl

@[simp]
theorem coupledHatScaleShiftEquiv_symm_apply
    (state : SpectralHatHilbert) :
    coupledHatScaleShiftEquiv.symm state =
      coupledHatScaleUnshiftAction state :=
  rfl

/-! ## The distinguished native Xi seed and orbit -/

/--
The distinguished native Xi seed: the global Xi operator applied to the fixed
nonzero legal Hat scale test state.
-/
def nativeXiScaleSeed
    (σ τ : ℝ) :
    SpectralHatHilbert :=
  nativeXiHatOperator σ τ xiOperatorTestState

/-- Critical reflection fixes the distinguished scale seed. -/
theorem nativeXiScaleSeed_reflection
    (σ τ : ℝ) :
    nativeXiScaleSeed (reflectedSigma σ) (-τ) =
      nativeXiScaleSeed σ τ := by
  unfold nativeXiScaleSeed
  rw [nativeXiHatOperator_reflection]

/-- The distinguished seed vanishes exactly at a native Xi zero. -/
theorem nativeXiScaleSeed_eq_zero_iff
    (σ τ : ℝ) :
    nativeXiScaleSeed σ τ = 0 ↔
      nativeXiEEP σ τ = 0 := by
  constructor
  · intro hseed
    by_contra hXi
    exact xiOperatorTestState_ne_zero
      (nativeXiHatOperator_injective hXi
        (hseed.trans
          (map_zero (nativeXiHatOperator σ τ)).symm))
  · intro hXi
    unfold nativeXiScaleSeed
    rw [(nativeXiHatOperator_eq_zero_iff σ τ).2 hXi]
    rfl

/-- The distinguished seed is nonzero exactly off the native Xi zero set. -/
theorem nativeXiScaleSeed_ne_zero_iff
    (σ τ : ℝ) :
    nativeXiScaleSeed σ τ ≠ 0 ↔
      nativeXiEEP σ τ ≠ 0 := by
  rw [ne_eq, ne_eq, not_congr
    (nativeXiScaleSeed_eq_zero_iff σ τ)]

/-- All integral inflation/deflation translates of the native Xi seed. -/
def nativeXiScaleOrbit
    (σ τ : ℝ) :
    Set SpectralHatHilbert :=
  Set.range fun scale : ℤ =>
    (coupledHatScaleShiftEquiv ^ scale)
      (nativeXiScaleSeed σ τ)

/--
Every inflation/deflation translate of the explicit Xi seed has exactly the
same Hilbert norm.  Thus the bare unitary Hat orbit is scale neutral for all
parameters; it cannot by itself provide a parameter-sensitive passivity
inequality that locates zeros.
-/
@[simp]
theorem norm_nativeXiScaleOrbit
    (σ τ : ℝ)
    (scale : ℤ) :
    ‖(coupledHatScaleShiftEquiv ^ scale)
        (nativeXiScaleSeed σ τ)‖ =
      ‖nativeXiScaleSeed σ τ‖ :=
  (coupledHatScaleShiftEquiv ^ scale).norm_map
    (nativeXiScaleSeed σ τ)

/-- Algebraic span of the complete integral native Xi scale orbit. -/
def nativeXiScaleCyclicSpan
    (σ τ : ℝ) :
    Submodule ℝ SpectralHatHilbert :=
  Submodule.span ℝ (nativeXiScaleOrbit σ τ)

/-- Closed cyclic sector generated by the distinguished native Xi seed. -/
def NativeXiScaleCyclicSector
    (σ τ : ℝ) :
    Submodule ℝ SpectralHatHilbert :=
  (nativeXiScaleCyclicSpan σ τ).topologicalClosure

/-- One inflation step advances a distinguished orbit state by one scale. -/
theorem coupledHatScaleShift_orbit
    (σ τ : ℝ)
    (scale : ℤ) :
    coupledHatScaleShiftEquiv
        ((coupledHatScaleShiftEquiv ^ scale)
          (nativeXiScaleSeed σ τ)) =
      (coupledHatScaleShiftEquiv ^ (1 + scale))
        (nativeXiScaleSeed σ τ) := by
  rw [zpow_add]
  rfl

/-- One deflation step retreats a distinguished orbit state by one scale. -/
theorem coupledHatScaleUnshift_orbit
    (σ τ : ℝ)
    (scale : ℤ) :
    coupledHatScaleShiftEquiv.symm
        ((coupledHatScaleShiftEquiv ^ scale)
          (nativeXiScaleSeed σ τ)) =
      (coupledHatScaleShiftEquiv ^ (-1 + scale))
        (nativeXiScaleSeed σ τ) := by
  rw [zpow_add]
  rfl

/-! ## Invariance of the algebraic and closed cyclic sectors -/

/-- The algebraic Xi cyclic span is invariant under native inflation. -/
theorem coupledHatScaleShift_mem_cyclicSpan
    {σ τ : ℝ}
    {state : SpectralHatHilbert}
    (hstate : state ∈ nativeXiScaleCyclicSpan σ τ) :
    coupledHatScaleShiftEquiv state ∈
      nativeXiScaleCyclicSpan σ τ := by
  refine Submodule.span_induction
    (p := fun state _ =>
      coupledHatScaleShiftEquiv state ∈
        nativeXiScaleCyclicSpan σ τ)
    ?generator ?zero ?add ?smul hstate
  · intro state hstate
    rcases hstate with ⟨scale, rfl⟩
    rw [coupledHatScaleShift_orbit]
    exact Submodule.subset_span
      ⟨1 + scale, rfl⟩
  · simpa using
      (show
        coupledHatScaleShiftEquiv (0 : SpectralHatHilbert) =
          0 by exact map_zero coupledHatScaleShiftEquiv) ▸
        (nativeXiScaleCyclicSpan σ τ).zero_mem
  · intro left right _ _ hleft hright
    rw [map_add]
    exact
      (nativeXiScaleCyclicSpan σ τ).add_mem hleft hright
  · intro scalar state _ hstate
    simpa using
      (nativeXiScaleCyclicSpan σ τ).smul_mem
        scalar hstate

/-- The algebraic Xi cyclic span is invariant under native deflation. -/
theorem coupledHatScaleUnshift_mem_cyclicSpan
    {σ τ : ℝ}
    {state : SpectralHatHilbert}
    (hstate : state ∈ nativeXiScaleCyclicSpan σ τ) :
    coupledHatScaleShiftEquiv.symm state ∈
      nativeXiScaleCyclicSpan σ τ := by
  refine Submodule.span_induction
    (p := fun state _ =>
      coupledHatScaleShiftEquiv.symm state ∈
        nativeXiScaleCyclicSpan σ τ)
    ?generator ?zero ?add ?smul hstate
  · intro state hstate
    rcases hstate with ⟨scale, rfl⟩
    rw [coupledHatScaleUnshift_orbit]
    exact Submodule.subset_span
      ⟨-1 + scale, rfl⟩
  · simpa using
      (show
        coupledHatScaleShiftEquiv.symm
            (0 : SpectralHatHilbert) =
          0 by exact map_zero coupledHatScaleShiftEquiv.symm) ▸
        (nativeXiScaleCyclicSpan σ τ).zero_mem
  · intro left right _ _ hleft hright
    rw [map_add]
    exact
      (nativeXiScaleCyclicSpan σ τ).add_mem hleft hright
  · intro scalar state _ hstate
    simpa using
      (nativeXiScaleCyclicSpan σ τ).smul_mem
        scalar hstate

/-- The closed distinguished Xi cyclic sector is inflation invariant. -/
theorem coupledHatScaleShift_mem_cyclicSector
    {σ τ : ℝ}
    {state : SpectralHatHilbert}
    (hstate : state ∈ NativeXiScaleCyclicSector σ τ) :
    coupledHatScaleShiftEquiv state ∈
      NativeXiScaleCyclicSector σ τ := by
  have hmap :
      (nativeXiScaleCyclicSpan σ τ).map
          coupledHatScaleShiftEquiv.toLinearEquiv.toLinearMap ≤
        nativeXiScaleCyclicSpan σ τ := by
    rintro state ⟨source, hsource, rfl⟩
    exact coupledHatScaleShift_mem_cyclicSpan hsource
  have hclosureMap :
      (NativeXiScaleCyclicSector σ τ).map
          coupledHatScaleShiftEquiv.toLinearEquiv.toLinearMap ≤
        NativeXiScaleCyclicSector σ τ := by
    exact
      ((nativeXiScaleCyclicSpan σ τ).topologicalClosure_map
          coupledHatScaleShiftCLM).trans
        (Submodule.topologicalClosure_mono hmap)
  exact hclosureMap
    ⟨state, hstate, rfl⟩

/-- The closed distinguished Xi cyclic sector is deflation invariant. -/
theorem coupledHatScaleUnshift_mem_cyclicSector
    {σ τ : ℝ}
    {state : SpectralHatHilbert}
    (hstate : state ∈ NativeXiScaleCyclicSector σ τ) :
    coupledHatScaleShiftEquiv.symm state ∈
      NativeXiScaleCyclicSector σ τ := by
  have hmap :
      (nativeXiScaleCyclicSpan σ τ).map
          coupledHatScaleShiftEquiv.symm.toLinearEquiv.toLinearMap ≤
        nativeXiScaleCyclicSpan σ τ := by
    rintro state ⟨source, hsource, rfl⟩
    exact coupledHatScaleUnshift_mem_cyclicSpan hsource
  have hclosureMap :
      (NativeXiScaleCyclicSector σ τ).map
          coupledHatScaleShiftEquiv.symm.toLinearEquiv.toLinearMap ≤
        NativeXiScaleCyclicSector σ τ := by
    exact
      ((nativeXiScaleCyclicSpan σ τ).topologicalClosure_map
          coupledHatScaleUnshiftCLM).trans
        (Submodule.topologicalClosure_mono hmap)
  exact hclosureMap
    ⟨state, hstate, rfl⟩

/-! ## Exact zero-sector dictionary -/

/-- The distinguished Xi seed belongs to its closed cyclic sector. -/
theorem nativeXiScaleSeed_mem_cyclicSector
    (σ τ : ℝ) :
    nativeXiScaleSeed σ τ ∈
      NativeXiScaleCyclicSector σ τ := by
  apply (nativeXiScaleCyclicSpan σ τ).le_topologicalClosure
  apply Submodule.subset_span
  refine ⟨0, ?_⟩
  simp

/-- At a native Xi zero, the entire distinguished scale sector is trivial. -/
theorem nativeXiScaleCyclicSector_eq_bot_of_nativeXiEEP_eq_zero
    {σ τ : ℝ}
    (hXi : nativeXiEEP σ τ = 0) :
    NativeXiScaleCyclicSector σ τ = ⊥ := by
  have hseed :
      nativeXiScaleSeed σ τ = 0 :=
    (nativeXiScaleSeed_eq_zero_iff σ τ).2 hXi
  apply le_antisymm
  · apply
      (nativeXiScaleCyclicSpan σ τ).topologicalClosure_minimal
    · apply Submodule.span_le.mpr
      intro state hstate
      rcases hstate with ⟨scale, rfl⟩
      rw [hseed]
      simp
    · simpa using
        (isClosed_singleton :
          IsClosed ({0} : Set SpectralHatHilbert))
  · exact bot_le

/-- A trivial distinguished scale sector forces a native Xi zero. -/
theorem nativeXiEEP_eq_zero_of_cyclicSector_eq_bot
    {σ τ : ℝ}
    (hsector :
      NativeXiScaleCyclicSector σ τ = ⊥) :
    nativeXiEEP σ τ = 0 := by
  have hmem :=
    nativeXiScaleSeed_mem_cyclicSector σ τ
  rw [hsector] at hmem
  exact
    (nativeXiScaleSeed_eq_zero_iff σ τ).1
      hmem

/-- The closed distinguished Xi sector is trivial exactly at native Xi zeros. -/
theorem nativeXiScaleCyclicSector_eq_bot_iff
    (σ τ : ℝ) :
    NativeXiScaleCyclicSector σ τ = ⊥ ↔
      nativeXiEEP σ τ = 0 :=
  ⟨nativeXiEEP_eq_zero_of_cyclicSector_eq_bot,
    nativeXiScaleCyclicSector_eq_bot_of_nativeXiEEP_eq_zero⟩

/-- Critical reflection identifies the complete distinguished cyclic sectors. -/
theorem nativeXiScaleCyclicSector_reflection
    (σ τ : ℝ) :
    NativeXiScaleCyclicSector
        (reflectedSigma σ) (-τ) =
      NativeXiScaleCyclicSector σ τ := by
  unfold NativeXiScaleCyclicSector
    nativeXiScaleCyclicSpan nativeXiScaleOrbit
  rw [nativeXiScaleSeed_reflection]

/--
Summary: the global native Xi now has a fixed explicit closed scale-cyclic sector,
invariant under both directions of the Hat scale flow, and its degeneration is
exactly the native Xi zero condition.
-/
theorem nativeXiScaleCyclicSectorBoundary
    (σ τ : ℝ) :
    NativeXiScaleCyclicSector
        (reflectedSigma σ) (-τ) =
        NativeXiScaleCyclicSector σ τ ∧
      (NativeXiScaleCyclicSector σ τ = ⊥ ↔
        nativeXiEEP σ τ = 0) ∧
      (∀ state ∈ NativeXiScaleCyclicSector σ τ,
        coupledHatScaleShiftEquiv state ∈
          NativeXiScaleCyclicSector σ τ) ∧
      (∀ state ∈ NativeXiScaleCyclicSector σ τ,
        coupledHatScaleShiftEquiv.symm state ∈
          NativeXiScaleCyclicSector σ τ) :=
  ⟨nativeXiScaleCyclicSector_reflection σ τ,
    nativeXiScaleCyclicSector_eq_bot_iff σ τ,
    fun _ hstate =>
      coupledHatScaleShift_mem_cyclicSector hstate,
    fun _ hstate =>
      coupledHatScaleUnshift_mem_cyclicSector hstate⟩

end

end NativeXiCyclic
end AnalyticEEP
end HatHull
end EEPRH
