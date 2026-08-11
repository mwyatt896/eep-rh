import EEPRH.AnalyticEEP.NativeHatThetaMarkedCompression
import EEPRH.AnalyticEEP.NativeSpectralHatCoupling

/-!
# Paired marked-Hat compression on the spectral carrier

The native spectral Hat carrier is the two-channel Hilbert sum

`TwoSidedScaleHilbert ⊕₂ TwoSidedScaleHilbert`.

The marked-Hat halfspace construction gives an isometric one-sided theta
channel inside each summand.  This file lifts that construction
coordinatewise.  It supplies:

* a two-channel one-sided theta carrier;
* an isometric embedding into `SpectralHatHilbert`;
* a contractive, surjective coordinatewise compression;
* exact left-inverse/coisometry identities;
* exact compressed inflation and deflation laws; and
* the paired escaped-boundary ledger at marked scale `-1`.

No arithmetic-selection premise is used.  The construction is a Hilbert
carrier theorem only: it does not select an Euler/Xi state or imply the
Riemann hypothesis.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeSpectralHatMarkedCompression

open scoped Classical ENNReal lp RealInnerProductSpace
open NativeHatThetaChannelHilbert
open NativeHatThetaMarkedHalfspace
open NativeHatThetaMarkedCompression
open NativeSpectralHatCoupling

noncomputable section

/-! ## The paired one-sided theta carrier -/

/-- Two one-sided theta channels, with their Hilbert `ℓ²` direct-sum norm. -/
abbrev SpectralThetaChannelHilbert :=
  PiLp 2 (fun _ : Fin 2 => HatThetaChannelHilbert)

/-- Two-channel constructor on the one-sided theta carrier. -/
def spectralThetaMk
    (realChannel phaseChannel : HatThetaChannelHilbert) :
    SpectralThetaChannelHilbert :=
  WithLp.toLp 2 ![realChannel, phaseChannel]

/-- First one-sided theta channel. -/
def spectralThetaRe
    (state : SpectralThetaChannelHilbert) :
    HatThetaChannelHilbert :=
  WithLp.ofLp state 0

/-- Second one-sided theta channel. -/
def spectralThetaIm
    (state : SpectralThetaChannelHilbert) :
    HatThetaChannelHilbert :=
  WithLp.ofLp state 1

@[simp]
theorem spectralThetaRe_mk
    (realChannel phaseChannel : HatThetaChannelHilbert) :
    spectralThetaRe
        (spectralThetaMk realChannel phaseChannel) =
      realChannel := by
  simp [spectralThetaRe, spectralThetaMk]

@[simp]
theorem spectralThetaIm_mk
    (realChannel phaseChannel : HatThetaChannelHilbert) :
    spectralThetaIm
        (spectralThetaMk realChannel phaseChannel) =
      phaseChannel := by
  simp [spectralThetaIm, spectralThetaMk]

@[simp]
theorem spectralThetaRe_zero :
    spectralThetaRe 0 = 0 := by
  simp [spectralThetaRe]

@[simp]
theorem spectralThetaIm_zero :
    spectralThetaIm 0 = 0 := by
  simp [spectralThetaIm]

@[simp]
theorem spectralThetaRe_add
    (left right : SpectralThetaChannelHilbert) :
    spectralThetaRe (left + right) =
      spectralThetaRe left + spectralThetaRe right := by
  simp [spectralThetaRe]

@[simp]
theorem spectralThetaIm_add
    (left right : SpectralThetaChannelHilbert) :
    spectralThetaIm (left + right) =
      spectralThetaIm left + spectralThetaIm right := by
  simp [spectralThetaIm]

@[simp]
theorem spectralThetaRe_smul
    (scalar : ℝ)
    (state : SpectralThetaChannelHilbert) :
    spectralThetaRe (scalar • state) =
      scalar • spectralThetaRe state := by
  simp [spectralThetaRe]

@[simp]
theorem spectralThetaIm_smul
    (scalar : ℝ)
    (state : SpectralThetaChannelHilbert) :
    spectralThetaIm (scalar • state) =
      scalar • spectralThetaIm state := by
  simp [spectralThetaIm]

/-- Two-channel extensionality on the one-sided theta carrier. -/
theorem spectralTheta_ext
    {left right : SpectralThetaChannelHilbert}
    (hreal : spectralThetaRe left = spectralThetaRe right)
    (hphase : spectralThetaIm left = spectralThetaIm right) :
    left = right := by
  apply PiLp.ext
  intro channel
  fin_cases channel
  · exact hreal
  · exact hphase

/-- Every paired theta state is determined by its two channels. -/
theorem eq_spectralThetaMk_channels
    (state : SpectralThetaChannelHilbert) :
    state =
      spectralThetaMk
        (spectralThetaRe state)
        (spectralThetaIm state) := by
  apply spectralTheta_ext <;> simp

/-! ## Coordinatewise isometric embedding -/

/-- Embed both one-sided theta channels into the marked Hat halfspace. -/
def spectralMarkedHalfspaceEmbeddingAction
    (state : SpectralThetaChannelHilbert) :
    SpectralHatHilbert :=
  spectralHatMk
    (markedHalfspaceEmbedding (spectralThetaRe state))
    (markedHalfspaceEmbedding (spectralThetaIm state))

/-- The paired embedding as a real-linear map. -/
def spectralMarkedHalfspaceEmbeddingLinear :
    SpectralThetaChannelHilbert →ₗ[ℝ] SpectralHatHilbert where
  toFun := spectralMarkedHalfspaceEmbeddingAction
  map_add' := by
    intro left right
    apply spectralHat_ext <;>
      simp [spectralMarkedHalfspaceEmbeddingAction,
        spectralThetaRe, spectralThetaIm]
  map_smul' := by
    intro scalar state
    apply spectralHat_ext <;>
      simp [spectralMarkedHalfspaceEmbeddingAction,
        spectralThetaRe, spectralThetaIm]

/-- Coordinatewise marked-Hat embedding is an isometry. -/
def spectralMarkedHalfspaceEmbedding :
    SpectralThetaChannelHilbert →ₗᵢ[ℝ] SpectralHatHilbert where
  toLinearMap := spectralMarkedHalfspaceEmbeddingLinear
  norm_map' state := by
    rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
    repeat rw [Fin.sum_univ_two]
    simp [spectralMarkedHalfspaceEmbeddingLinear,
      spectralMarkedHalfspaceEmbeddingAction,
      spectralHatMk, spectralThetaRe, spectralThetaIm]

@[simp]
theorem spectralMarkedHalfspaceEmbedding_apply
    (state : SpectralThetaChannelHilbert) :
    spectralMarkedHalfspaceEmbedding state =
      spectralHatMk
        (markedHalfspaceEmbedding (spectralThetaRe state))
        (markedHalfspaceEmbedding (spectralThetaIm state)) :=
  rfl

@[simp]
theorem spectralMarkedHalfspaceEmbedding_mk
    (realChannel phaseChannel : HatThetaChannelHilbert) :
    spectralMarkedHalfspaceEmbedding
        (spectralThetaMk realChannel phaseChannel) =
      spectralHatMk
        (markedHalfspaceEmbedding realChannel)
        (markedHalfspaceEmbedding phaseChannel) := by
  rfl

/-! ## Coordinatewise orthogonal compression -/

/-- Compress both spectral Hat channels to their marked nonnegative halves. -/
def spectralMarkedHalfspaceCompressionAction
    (state : SpectralHatHilbert) :
    SpectralThetaChannelHilbert :=
  spectralThetaMk
    (markedHalfspaceCompression (spectralHatRe state))
    (markedHalfspaceCompression (spectralHatIm state))

/-- The paired compression as a real-linear map. -/
def spectralMarkedHalfspaceCompressionLinear :
    SpectralHatHilbert →ₗ[ℝ] SpectralThetaChannelHilbert where
  toFun := spectralMarkedHalfspaceCompressionAction
  map_add' := by
    intro left right
    apply spectralTheta_ext <;>
      simp [spectralMarkedHalfspaceCompressionAction,
        spectralHatRe, spectralHatIm]
  map_smul' := by
    intro scalar state
    apply spectralTheta_ext <;>
      simp [spectralMarkedHalfspaceCompressionAction,
        spectralHatRe, spectralHatIm]

/-- The coordinatewise paired compression is contractive. -/
theorem norm_spectralMarkedHalfspaceCompressionAction_le
    (state : SpectralHatHilbert) :
    ‖spectralMarkedHalfspaceCompressionAction state‖ ≤
      ‖state‖ := by
  rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
  repeat rw [Fin.sum_univ_two]
  simp only [spectralMarkedHalfspaceCompressionAction,
    spectralThetaMk,
    spectralHatRe, spectralHatIm, WithLp.ofLp_toLp,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  apply Real.sqrt_le_sqrt
  have hreal :
      ‖markedHalfspaceCompression
          (spectralHatRe state)‖ ^ 2 ≤
        ‖spectralHatRe state‖ ^ 2 :=
    (sq_le_sq₀
      (norm_nonneg
        (markedHalfspaceCompression
          (spectralHatRe state)))
      (norm_nonneg (spectralHatRe state))).2
        (norm_markedHalfspaceCompression_le
          (spectralHatRe state))
  have hphase :
      ‖markedHalfspaceCompression
          (spectralHatIm state)‖ ^ 2 ≤
        ‖spectralHatIm state‖ ^ 2 :=
    (sq_le_sq₀
      (norm_nonneg
        (markedHalfspaceCompression
          (spectralHatIm state)))
      (norm_nonneg (spectralHatIm state))).2
        (norm_markedHalfspaceCompression_le
          (spectralHatIm state))
  simpa [spectralHatRe, spectralHatIm] using
    add_le_add hreal hphase

/-- Bounded paired marked-halfspace compression. -/
def spectralMarkedHalfspaceCompression :
    SpectralHatHilbert →L[ℝ] SpectralThetaChannelHilbert :=
  spectralMarkedHalfspaceCompressionLinear.mkContinuous 1
    (fun state => by
      change
        ‖spectralMarkedHalfspaceCompressionAction state‖ ≤
          1 * ‖state‖
      simpa using
        norm_spectralMarkedHalfspaceCompressionAction_le
          state)

@[simp]
theorem spectralMarkedHalfspaceCompression_apply
    (state : SpectralHatHilbert) :
    spectralMarkedHalfspaceCompression state =
      spectralThetaMk
        (markedHalfspaceCompression (spectralHatRe state))
        (markedHalfspaceCompression (spectralHatIm state)) :=
  rfl

/-- Compression is the exact left inverse of the paired embedding. -/
@[simp]
theorem spectralMarkedHalfspaceCompression_embedding
    (state : SpectralThetaChannelHilbert) :
    spectralMarkedHalfspaceCompression
        (spectralMarkedHalfspaceEmbedding state) =
      state := by
  rw [eq_spectralThetaMk_channels state]
  apply spectralTheta_ext <;> simp

/-- Paired compression is surjective. -/
theorem spectralMarkedHalfspaceCompression_surjective :
    Function.Surjective spectralMarkedHalfspaceCompression := by
  intro state
  exact
    ⟨spectralMarkedHalfspaceEmbedding state,
      spectralMarkedHalfspaceCompression_embedding state⟩

/-- Coisometry data: the paired compression has an isometric right inverse. -/
theorem spectralMarkedHalfspaceCompression_has_isometric_rightInverse :
    ∃ embedding :
        SpectralThetaChannelHilbert →ₗᵢ[ℝ]
          SpectralHatHilbert,
      Function.LeftInverse
        spectralMarkedHalfspaceCompression embedding := by
  exact
    ⟨spectralMarkedHalfspaceEmbedding,
      spectralMarkedHalfspaceCompression_embedding⟩

/-!
The scalar compression also satisfies a global reverse-oriented
semiconjugacy.  This is stronger than its restriction to embedded states:
arbitrary bilateral data may be present, but the forward native shift
compresses exactly to one-sided deflation.
-/
theorem markedHalfspaceCompression_scaleShift_global
    (state : TwoSidedScaleHilbert) :
    markedHalfspaceCompression
        (scaleShiftCLM state) =
      hatDeflationShift
        (markedHalfspaceCompression state) := by
  apply ext_inner_right ℝ
  intro test
  change
    inner ℝ
        (ContinuousLinearMap.adjoint
          markedHalfspaceEmbedding.toContinuousLinearMap
          (scaleShiftCLM state))
        test =
      inner ℝ
        (hatDeflationShift
          (ContinuousLinearMap.adjoint
            markedHalfspaceEmbedding.toContinuousLinearMap
            state))
        test
  calc
    inner ℝ
        (ContinuousLinearMap.adjoint
          markedHalfspaceEmbedding.toContinuousLinearMap
          (scaleShiftCLM state))
        test =
      inner ℝ
        (scaleShiftCLM state)
        (markedHalfspaceEmbedding test) := by
          exact
            ContinuousLinearMap.adjoint_inner_left
              markedHalfspaceEmbedding.toContinuousLinearMap
              test (scaleShiftCLM state)
    _ =
      inner ℝ state
        (scaleUnshiftCLM
          (markedHalfspaceEmbedding test)) :=
      inner_scaleShiftCLM state
        (markedHalfspaceEmbedding test)
    _ =
      inner ℝ state
        (markedHalfspaceEmbedding
          (hatInflationShift test)) := by
          rw [scaleUnshiftCLM_markedHalfspaceEmbedding]
    _ =
      inner ℝ
        (markedHalfspaceCompression state)
        (hatInflationShift test) := by
          exact
            (ContinuousLinearMap.adjoint_inner_left
              markedHalfspaceEmbedding.toContinuousLinearMap
              (hatInflationShift test) state).symm
    _ =
      inner ℝ
        (hatDeflationShift
          (markedHalfspaceCompression state))
        test := by
          calc
            inner ℝ
                (markedHalfspaceCompression state)
                (hatInflationShift test) =
              inner ℝ
                (hatInflationShift test)
                (markedHalfspaceCompression state) :=
                  real_inner_comm _ _
            _ =
              inner ℝ test
                (hatDeflationShift
                  (markedHalfspaceCompression state)) :=
                    inner_hatInflationShift_left
                      test
                      (markedHalfspaceCompression state)
            _ =
              inner ℝ
                (hatDeflationShift
                  (markedHalfspaceCompression state))
                test :=
                  real_inner_comm _ _

/-! ## Paired theta shifts and the opposite boundary channel -/

/-- Coordinatewise one-sided theta inflation. -/
def spectralThetaInflation
    (state : SpectralThetaChannelHilbert) :
    SpectralThetaChannelHilbert :=
  spectralThetaMk
    (hatInflationShift (spectralThetaRe state))
    (hatInflationShift (spectralThetaIm state))

/-- Coordinatewise one-sided theta deflation. -/
def spectralThetaDeflation
    (state : SpectralThetaChannelHilbert) :
    SpectralThetaChannelHilbert :=
  spectralThetaMk
    (hatDeflationShift (spectralThetaRe state))
    (hatDeflationShift (spectralThetaIm state))

/-- The escaped paired boundary channel at marked scale `-1`. -/
def spectralMarkedBoundary
    (state : SpectralThetaChannelHilbert) :
    SpectralHatHilbert :=
  spectralHatMk
    (markedScalarSingle (-1) ((spectralThetaRe state) 0))
    (markedScalarSingle (-1) ((spectralThetaIm state) 0))

/-- The paired boundary channel is annihilated by marked compression. -/
@[simp]
theorem spectralMarkedHalfspaceCompression_boundary
    (state : SpectralThetaChannelHilbert) :
    spectralMarkedHalfspaceCompression
        (spectralMarkedBoundary state) =
      0 := by
  apply spectralTheta_ext
  · change
      markedHalfspaceCompression
          (markedScalarSingle (-1)
            ((spectralThetaRe state) 0)) =
        0
    exact
      markedHalfspaceCompression_boundary
        ((spectralThetaRe state) 0)
  · change
      markedHalfspaceCompression
          (markedScalarSingle (-1)
            ((spectralThetaIm state) 0)) =
        0
    exact
      markedHalfspaceCompression_boundary
        ((spectralThetaIm state) 0)

/-- The escaped paired boundary is orthogonal to every embedded theta state. -/
theorem spectralMarkedBoundary_orthogonal_embedding
    (state target : SpectralThetaChannelHilbert) :
    inner ℝ
        (spectralMarkedBoundary state)
        (spectralMarkedHalfspaceEmbedding target) =
      0 := by
  change
    inner ℝ
        (spectralHatMk
          (markedScalarSingle (-1)
            ((spectralThetaRe state) 0))
          (markedScalarSingle (-1)
            ((spectralThetaIm state) 0)))
        (spectralHatMk
          (markedHalfspaceEmbedding
            (spectralThetaRe target))
          (markedHalfspaceEmbedding
            (spectralThetaIm target))) =
      0
  rw [inner_spectralHatMk]
  rw [boundary_orthogonal_markedHalfspace,
    boundary_orthogonal_markedHalfspace]
  simp

/-! ## Exact paired scale laws -/

/-- Diagonal native inverse scale shift on both spectral Hat channels. -/
def spectralHatScaleUnshiftAction
    (state : SpectralHatHilbert) :
    SpectralHatHilbert :=
  spectralHatMk
    (scaleUnshiftCLM (spectralHatRe state))
    (scaleUnshiftCLM (spectralHatIm state))

/-- The paired inverse scale shift as a real-linear map. -/
def spectralHatScaleUnshiftLinear :
    SpectralHatHilbert →ₗ[ℝ] SpectralHatHilbert where
  toFun := spectralHatScaleUnshiftAction
  map_add' := by
    intro left right
    apply spectralHat_ext <;>
      simp [spectralHatScaleUnshiftAction]
  map_smul' := by
    intro scalar state
    apply spectralHat_ext <;>
      simp [spectralHatScaleUnshiftAction]

/-- Bounded diagonal native inverse scale shift. -/
def spectralHatScaleUnshiftOperator :
    SpectralHatHilbert →L[ℝ] SpectralHatHilbert :=
  spectralHatScaleUnshiftLinear.mkContinuous 1
    (fun state => by
      rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
      repeat rw [Fin.sum_univ_two]
      simp [spectralHatScaleUnshiftLinear,
        spectralHatScaleUnshiftAction, spectralHatMk,
        spectralHatRe, spectralHatIm])

@[simp]
theorem spectralHatScaleUnshiftOperator_apply
    (state : SpectralHatHilbert) :
    spectralHatScaleUnshiftOperator state =
      spectralHatScaleUnshiftAction state :=
  rfl

/--
The paired inverse native scale shift preserves the marked halfspace and is
exactly coordinatewise unilateral inflation there.
-/
theorem spectralHatScaleUnshift_embedding
    (state : SpectralThetaChannelHilbert) :
    spectralHatScaleUnshiftOperator
        (spectralMarkedHalfspaceEmbedding state) =
      spectralMarkedHalfspaceEmbedding
        (spectralThetaInflation state) := by
  apply spectralHat_ext
  · change
      scaleUnshiftCLM
          (markedHalfspaceEmbedding
            (spectralThetaRe state)) =
        markedHalfspaceEmbedding
          (hatInflationShift
            (spectralThetaRe state))
    exact
      scaleUnshiftCLM_markedHalfspaceEmbedding
        (spectralThetaRe state)
  · change
      scaleUnshiftCLM
          (markedHalfspaceEmbedding
            (spectralThetaIm state)) =
        markedHalfspaceEmbedding
          (hatInflationShift
            (spectralThetaIm state))
    exact
      scaleUnshiftCLM_markedHalfspaceEmbedding
        (spectralThetaIm state)

/--
Exact paired escaped-boundary ledger for the native forward scale shift.

Each channel-zero coefficient exits to marked scale `-1`; the remaining
state is the embedded coordinatewise unilateral deflation.
-/
theorem coupledHatScaleShift_embedding_boundary
    (state : SpectralThetaChannelHilbert) :
    coupledHatScaleShiftOperator
        (spectralMarkedHalfspaceEmbedding state) =
      spectralMarkedBoundary state +
        spectralMarkedHalfspaceEmbedding
          (spectralThetaDeflation state) := by
  apply spectralHat_ext
  · change
      scaleShiftCLM
          (markedHalfspaceEmbedding
            (spectralThetaRe state)) =
        markedScalarSingle (-1)
            ((spectralThetaRe state) 0) +
          markedHalfspaceEmbedding
            (hatDeflationShift
              (spectralThetaRe state))
    exact
      scaleShiftCLM_markedHalfspaceEmbedding
        (spectralThetaRe state)
  · change
      scaleShiftCLM
          (markedHalfspaceEmbedding
            (spectralThetaIm state)) =
        markedScalarSingle (-1)
            ((spectralThetaIm state) 0) +
          markedHalfspaceEmbedding
            (hatDeflationShift
              (spectralThetaIm state))
    exact
      scaleShiftCLM_markedHalfspaceEmbedding
        (spectralThetaIm state)

/--
Compression of paired inverse scale on an embedded state is exactly
coordinatewise unilateral inflation.
-/
@[simp]
theorem compress_spectralHatScaleUnshift_embedding
    (state : SpectralThetaChannelHilbert) :
    spectralMarkedHalfspaceCompression
        (spectralHatScaleUnshiftOperator
          (spectralMarkedHalfspaceEmbedding state)) =
      spectralThetaInflation state := by
  rw [spectralHatScaleUnshift_embedding,
    spectralMarkedHalfspaceCompression_embedding]

/--
Compression of paired forward scale on an embedded state is exactly
coordinatewise unilateral deflation.
-/
@[simp]
theorem compress_coupledHatScaleShift_embedding
    (state : SpectralThetaChannelHilbert) :
    spectralMarkedHalfspaceCompression
        (coupledHatScaleShiftOperator
          (spectralMarkedHalfspaceEmbedding state)) =
      spectralThetaDeflation state := by
  rw [coupledHatScaleShift_embedding_boundary,
    map_add,
    spectralMarkedHalfspaceCompression_boundary,
    spectralMarkedHalfspaceCompression_embedding,
    zero_add]

/--
Global reverse-oriented semiconjugacy on the entire paired spectral carrier:
compression after the native forward scale shift is paired unilateral
deflation after compression.
-/
theorem compress_coupledHatScaleShift_global
    (state : SpectralHatHilbert) :
    spectralMarkedHalfspaceCompression
        (coupledHatScaleShiftOperator state) =
      spectralThetaDeflation
        (spectralMarkedHalfspaceCompression state) := by
  apply spectralTheta_ext
  · change
      markedHalfspaceCompression
          (scaleShiftCLM (spectralHatRe state)) =
        hatDeflationShift
          (markedHalfspaceCompression
            (spectralHatRe state))
    exact
      markedHalfspaceCompression_scaleShift_global
        (spectralHatRe state)
  · change
      markedHalfspaceCompression
          (scaleShiftCLM (spectralHatIm state)) =
        hatDeflationShift
          (markedHalfspaceCompression
            (spectralHatIm state))
    exact
      markedHalfspaceCompression_scaleShift_global
        (spectralHatIm state)

/--
Pythagorean norm-square ledger for the paired escaped boundary and retained
deflation channels.
-/
theorem norm_sq_coupledHatScaleShift_embedding_boundary
    (state : SpectralThetaChannelHilbert) :
    ‖coupledHatScaleShiftOperator
        (spectralMarkedHalfspaceEmbedding state)‖ ^ 2 =
      ‖spectralMarkedBoundary state‖ ^ 2 +
        ‖spectralMarkedHalfspaceEmbedding
          (spectralThetaDeflation state)‖ ^ 2 := by
  rw [coupledHatScaleShift_embedding_boundary]
  simpa [pow_two] using
    norm_add_sq_eq_norm_sq_add_norm_sq_real
      (spectralMarkedBoundary_orthogonal_embedding
        state (spectralThetaDeflation state))

/--
Since the bilateral paired scale shift is unitary, the previous boundary
ledger is equivalently an exact decomposition of the incoming paired theta
energy.
-/
theorem norm_sq_embedding_eq_boundary_add_deflation
    (state : SpectralThetaChannelHilbert) :
    ‖spectralMarkedHalfspaceEmbedding state‖ ^ 2 =
      ‖spectralMarkedBoundary state‖ ^ 2 +
        ‖spectralMarkedHalfspaceEmbedding
          (spectralThetaDeflation state)‖ ^ 2 := by
  rw [←
    norm_sq_coupledHatScaleShift_embedding_boundary
      state]
  rw [coupledHatScaleShiftOperator_apply,
    norm_coupledHatScaleShiftAction]

end

end NativeSpectralHatMarkedCompression
end AnalyticEEP
end HatHull
end EEPRH
