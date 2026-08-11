import EEPRH.AnalyticEEP.NativeHatThetaMarkedHalfspace
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Compression of the marked two-sided Hat scale orbit

`NativeHatThetaMarkedHalfspace` embeds the one-sided theta-channel carrier
isometrically into the nonnegative part of the marked two-sided Hat scale
orbit.  This file constructs the reverse bounded map as the Hilbert adjoint
of that embedding.

The resulting compression:

* is a norm-one coisometry;
* is an exact left inverse of the marked-halfspace embedding;
* recovers every nonnegative marked singleton;
* kills the first escaped boundary channel at marked scale `-1`;
* compresses the native inverse scale shift to unilateral inflation; and
* compresses the native forward scale shift to unilateral deflation.

Composing embedding after compression gives the orthogonal projection onto
the closed marked nonnegative halfspace.  This closes the two-way Hilbert
carrier bridge.  It does not construct an arithmetic Xi-selection map or
identify the marked orbit with the collared Hat hull's dynamical spectrum.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeHatThetaMarkedCompression

open scoped Classical ENNReal lp InnerProduct
open NativeHatThetaChannelHilbert
open NativeHatThetaMarkedHalfspace

noncomputable section

/-! ## The adjoint compression -/

/--
Orthogonal compression from the native two-sided Hat scale carrier to its
one-sided marked theta channel.
-/
def markedHalfspaceCompression :
    TwoSidedScaleHilbert →L[ℝ]
      HatThetaChannelHilbert :=
  ContinuousLinearMap.adjoint
    markedHalfspaceEmbedding.toContinuousLinearMap

/--
Compression is an exact left inverse of the marked-halfspace embedding.
-/
@[simp]
theorem markedHalfspaceCompression_embedding
    (state : HatThetaChannelHilbert) :
    markedHalfspaceCompression
        (markedHalfspaceEmbedding state) =
      state := by
  change
    (ContinuousLinearMap.adjoint
          markedHalfspaceEmbedding.toContinuousLinearMap ∘L
        markedHalfspaceEmbedding.toContinuousLinearMap)
        state =
      state
  rw [markedHalfspaceEmbedding.adjoint_comp_self]
  rfl

/-- The marked-halfspace compression is surjective. -/
theorem markedHalfspaceCompression_surjective :
    Function.Surjective markedHalfspaceCompression := by
  intro state
  exact
    ⟨markedHalfspaceEmbedding state,
      markedHalfspaceCompression_embedding state⟩

/--
The compression never increases Hilbert norm.
-/
theorem norm_markedHalfspaceCompression_le
    (state : TwoSidedScaleHilbert) :
    ‖markedHalfspaceCompression state‖ ≤ ‖state‖ := by
  calc
    ‖markedHalfspaceCompression state‖ ≤
        ‖markedHalfspaceCompression‖ * ‖state‖ :=
      markedHalfspaceCompression.le_opNorm state
    _ =
        ‖markedHalfspaceEmbedding.toContinuousLinearMap‖ *
          ‖state‖ := by
      change
        ‖ContinuousLinearMap.adjoint
            markedHalfspaceEmbedding.toContinuousLinearMap‖ *
            ‖state‖ =
          ‖markedHalfspaceEmbedding.toContinuousLinearMap‖ *
            ‖state‖
      rw [ContinuousLinearMap.adjoint.norm_map]
    _ ≤ 1 * ‖state‖ := by
      exact
        mul_le_mul_of_nonneg_right
          markedHalfspaceEmbedding.norm_toContinuousLinearMap_le
          (norm_nonneg state)
    _ = ‖state‖ := one_mul _

/--
Coisometry data: compression has the marked-halfspace embedding as an
isometric right inverse.
-/
theorem markedHalfspaceCompression_has_isometric_rightInverse :
    ∃ embedding :
        HatThetaChannelHilbert →ₗᵢ[ℝ]
          TwoSidedScaleHilbert,
      Function.LeftInverse
        markedHalfspaceCompression embedding := by
  exact
    ⟨markedHalfspaceEmbedding,
      markedHalfspaceCompression_embedding⟩

/-! ## Exact marked-singleton formulas -/

/-- Every nonnegative marked singleton compresses to its original channel. -/
@[simp]
theorem markedHalfspaceCompression_markedScalarSingle
    (depth : ℕ)
    (amplitude : ℝ) :
    markedHalfspaceCompression
        (markedScalarSingle (depth : ℤ) amplitude) =
      lp.single 2 depth amplitude := by
  rw [← markedHalfspaceEmbedding_single]
  exact
    markedHalfspaceCompression_embedding
      (lp.single 2 depth amplitude)

/-- The compression has operator norm exactly one. -/
theorem norm_markedHalfspaceCompression :
    ‖markedHalfspaceCompression‖ = 1 := by
  apply le_antisymm
  · apply markedHalfspaceCompression.opNorm_le_bound
    · norm_num
    · intro state
      simpa using
        norm_markedHalfspaceCompression_le state
  · have hbound :=
      markedHalfspaceCompression.le_opNorm
        (markedHalfspaceEmbedding
          (lp.single 2 0 (1 : ℝ)))
    rw [markedHalfspaceCompression_embedding,
      markedHalfspaceEmbedding.norm_map] at hbound
    have hnorm :
        ‖(lp.single 2 0 (1 : ℝ) :
          HatThetaChannelHilbert)‖ =
          1 := by
      rw [lp.norm_single (by norm_num)]
      norm_num
    rw [hnorm] at hbound
    simpa using hbound

/--
The first marked channel outside the nonnegative halfspace compresses to
zero.
-/
@[simp]
theorem markedHalfspaceCompression_boundary
    (amplitude : ℝ) :
    markedHalfspaceCompression
      (markedScalarSingle (-1) amplitude) =
      0 := by
  apply ext_inner_right ℝ
  intro state
  change
    inner ℝ
        (ContinuousLinearMap.adjoint
          markedHalfspaceEmbedding.toContinuousLinearMap
          (markedScalarSingle (-1) amplitude))
        state =
      inner ℝ 0 state
  rw [ContinuousLinearMap.adjoint_inner_left]
  simpa [markedHalfspaceCompression] using
    boundary_orthogonal_markedHalfspace amplitude state

/-! ## Compression of the native bilateral scale shifts -/

/--
Compressing the native inverse scale shift on an embedded state is exactly
unilateral Hat inflation.
-/
@[simp]
theorem compress_scaleUnshift_embedding
    (state : HatThetaChannelHilbert) :
    markedHalfspaceCompression
        (scaleUnshiftCLM
          (markedHalfspaceEmbedding state)) =
      hatInflationShift state := by
  rw [scaleUnshiftCLM_markedHalfspaceEmbedding,
    markedHalfspaceCompression_embedding]

/--
Compressing the native forward scale shift on an embedded state is exactly
unilateral Hat deflation.  The escaped scale-`-1` base channel is removed by
orthogonal compression.
-/
@[simp]
theorem compress_scaleShift_embedding
    (state : HatThetaChannelHilbert) :
    markedHalfspaceCompression
        (scaleShiftCLM
          (markedHalfspaceEmbedding state)) =
      hatDeflationShift state := by
  rw [scaleShiftCLM_markedHalfspaceEmbedding,
    map_add,
    markedHalfspaceCompression_boundary,
    markedHalfspaceCompression_embedding,
    zero_add]

/-! ## The induced orthogonal projection -/

/--
Embedding after compression: the bounded projection onto the marked
nonnegative theta halfspace.
-/
def markedHalfspaceProjection :
    TwoSidedScaleHilbert →L[ℝ]
      TwoSidedScaleHilbert :=
  markedHalfspaceEmbedding.toContinuousLinearMap.comp
    markedHalfspaceCompression

@[simp]
theorem markedHalfspaceProjection_apply
    (state : TwoSidedScaleHilbert) :
    markedHalfspaceProjection state =
      markedHalfspaceEmbedding
        (markedHalfspaceCompression state) := by
  rfl

/-- Every projected state lies in the marked theta halfspace. -/
theorem markedHalfspaceProjection_mem
    (state : TwoSidedScaleHilbert) :
    markedHalfspaceProjection state ∈
      markedThetaHalfspace := by
  exact
    ⟨markedHalfspaceCompression state, rfl⟩

/-- Projection fixes every state already in the marked theta halfspace. -/
theorem markedHalfspaceProjection_eq_self_of_mem
    {state : TwoSidedScaleHilbert}
    (hstate : state ∈ markedThetaHalfspace) :
    markedHalfspaceProjection state = state := by
  rcases hstate with ⟨source, rfl⟩
  simp [markedHalfspaceProjection]

/-- The marked-halfspace projection is idempotent. -/
@[simp]
theorem markedHalfspaceProjection_idempotent
    (state : TwoSidedScaleHilbert) :
    markedHalfspaceProjection
        (markedHalfspaceProjection state) =
      markedHalfspaceProjection state := by
  exact
    markedHalfspaceProjection_eq_self_of_mem
      (markedHalfspaceProjection_mem state)

/--
The residual after projection is orthogonal to every embedded one-sided
theta-channel state.
-/
theorem residual_orthogonal_embedding
    (state : TwoSidedScaleHilbert)
    (channel : HatThetaChannelHilbert) :
    inner ℝ
        (state - markedHalfspaceProjection state)
        (markedHalfspaceEmbedding channel) =
      0 := by
  rw [inner_sub_left,
    markedHalfspaceProjection_apply]
  change
    inner ℝ state
        (markedHalfspaceEmbedding channel) -
      inner ℝ
        (markedHalfspaceEmbedding
          (markedHalfspaceCompression state))
        (markedHalfspaceEmbedding channel) =
      0
  rw [markedHalfspaceEmbedding.inner_map_map]
  change
    inner ℝ state
        (markedHalfspaceEmbedding channel) -
      inner ℝ
        (markedHalfspaceCompression state)
        channel =
      0
  rw [show
      inner ℝ
          (markedHalfspaceCompression state)
          channel =
        inner ℝ state
          (markedHalfspaceEmbedding channel) by
        exact
          ContinuousLinearMap.adjoint_inner_left
            markedHalfspaceEmbedding.toContinuousLinearMap
            channel state]
  simp

/--
The range of the induced projection is exactly the marked theta halfspace.
-/
theorem range_markedHalfspaceProjection :
    LinearMap.range markedHalfspaceProjection.toLinearMap =
      markedThetaHalfspace := by
  apply le_antisymm
  · rintro state ⟨source, rfl⟩
    exact markedHalfspaceProjection_mem source
  · intro state hstate
    exact
      ⟨state,
        markedHalfspaceProjection_eq_self_of_mem
          hstate⟩

end

end NativeHatThetaMarkedCompression
end AnalyticEEP
end HatHull
end EEPRH
