import EEPRH.HatHull.CAPHierarchyDigits
import EEPRH.HatHull.CAPCutAndProjectDensity
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# The contracting internal phase of a CAP hierarchy address

The exact hierarchy digits of `CAPHierarchyDigits` live in
`ℤ[ξ,φ]`.  The published CAP star map sends the inflation unit `η` to

`η₋ = (3 - √5) / 2`,

which lies strictly between zero and one.  Consequently an infinite legal
hierarchy address determines a convergent internal series: at depth `n`,
rotate the source-authenticated digit by the accumulated parent
orientation, apply the published internal projection, and multiply by
`η₋^n`.

This file proves:

* exact covariance of the published internal projection under CAP
  inflation;
* the finite one-step coefficient and internal-coordinate recurrences;
* a uniform geometric majorant using the finite `6 × 22` oriented-digit
  alphabet;
* explicit uniform tail and Cauchy bounds; and
* continuity of the resulting internal phase on the compact hierarchy
  address space.

The construction is only an internal/transversal phase.  It is not a
physical tiling hull, an `ℝ²` re-rooting action, a model-set window, or a
maximal-equicontinuous-factor identification.
-/

namespace EEPRH
namespace HatHull
namespace CAPInternalHierarchyPhase

open scoped BigOperators Topology
open Filter
open CAPReturnFourierModule
open CAPMinkowskiTorus
open CAPCutAndProjectDensity
open CAPSourceDisplacementTable
open CAPHierarchyTransversal
open CAPHierarchyDigits
open AnalyticEEP
open AnalyticEEP.NativeHatFrequencyModule

noncomputable section

/-! ## Exact contraction under the published star map -/

/-- CAP inflation acts by `η₋` on the published internal plane. -/
theorem capInternalProjection_inflate
    (coefficient : CAPCoeff) :
    capInternalProjection
        (capInflate coefficient) =
      etaConjReal •
        capInternalProjection coefficient := by
  rcases coefficient with
    ⟨⟨a, b⟩, ⟨c, d⟩⟩
  apply Prod.ext
  · simp [capInternalProjection,
      internalMinkowskiProjection,
      capMinkowskiEmbedding,
      internalRealEmbedding,
      internalImagEmbedding,
      capRealFrequency, capXiFrequency,
      contractingCoordinate,
      capInflate, capEta]
    linear_combination
      (-(b : ℝ) - (d : ℝ) / 2) *
        etaConjReal_relation
  · simp [capInternalProjection,
      internalMinkowskiProjection,
      capMinkowskiEmbedding,
      internalRealEmbedding,
      internalImagEmbedding,
      capRealFrequency, capXiFrequency,
      contractingCoordinate,
      capInflate, capEta]
    linear_combination
      (-(Real.sqrt 3) * (d : ℝ) / 2) *
        etaConjReal_relation

/-- Iterated CAP inflation acts by the corresponding power of `η₋`. -/
theorem capInternalProjection_iterate_inflate
    (depth : ℕ)
    (coefficient : CAPCoeff) :
    capInternalProjection
        ((capInflate^[depth]) coefficient) =
      etaConjReal ^ depth •
        capInternalProjection coefficient := by
  induction depth with
  | zero =>
      simp
  | succ depth inductionHypothesis =>
      rw [Function.iterate_succ_apply',
        capInternalProjection_inflate,
        inductionHypothesis]
      simp [pow_succ, mul_smul, mul_comm]

/-- The conjugate inflation root is strictly smaller than one. -/
theorem etaConjReal_lt_one :
    etaConjReal < 1 := by
  have hsqrtSquare :
      (Real.sqrt 5) ^ 2 = 5 := by
    norm_num
  have hsqrtNonnegative :
      0 ≤ Real.sqrt 5 :=
    Real.sqrt_nonneg 5
  rw [etaConjReal]
  nlinarith

/-! ## Oriented digits along an infinite legal address -/

/-- The hierarchy letter at one depth of an infinite legal address. -/
def addressLetter
    (address : CAPHierarchyAddress)
    (depth : ℕ) :
    CAPHierarchyLetter :=
  address.1 depth

/--
Absolute orientation of the parent at a given depth, with the root parent
normalized to orientation zero.
-/
def hierarchyOrientationBefore
    (address : CAPHierarchyAddress) :
    ℕ → Fin 6
  | 0 => 0
  | depth + 1 =>
      addOrientation
        (hierarchyOrientationBefore address depth)
        (hierarchyDigit
          (addressLetter address depth)).childOrientation

@[simp] theorem hierarchyOrientationBefore_zero
    (address : CAPHierarchyAddress) :
    hierarchyOrientationBefore address 0 = 0 :=
  rfl

@[simp] theorem hierarchyOrientationBefore_succ
    (address : CAPHierarchyAddress)
    (depth : ℕ) :
    hierarchyOrientationBefore address (depth + 1) =
      addOrientation
        (hierarchyOrientationBefore address depth)
        (hierarchyDigit
          (addressLetter address depth)).childOrientation :=
  rfl

/--
The address-level recursion agrees with the cumulative orientation of the
existing finite compatible-prefix ledger.
-/
theorem hierarchyOrientationBefore_eq_cumulativeOrientation
    (address : CAPHierarchyAddress) :
    ∀ depth : ℕ,
      hierarchyOrientationBefore address depth =
        cumulativeOrientation
          (observeLegalPatch depth address) := by
  intro depth
  induction depth with
  | zero =>
      rfl
  | succ depth inductionHypothesis =>
      rw [hierarchyOrientationBefore_succ,
        cumulativeOrientation_succ,
        inductionHypothesis]
      rw [show
        prefixInit
            (observeLegalPatch (depth + 1) address) =
          observeLegalPatch depth address by
            exact
              observeLegalPatch_projective
                (Nat.le_succ depth) address]
      rfl

/-- The exact hierarchy digit rotated into its absolute parent orientation. -/
def orientedHierarchyDigitCoefficient
    (address : CAPHierarchyAddress)
    (depth : ℕ) :
    CAPCoeff :=
  capXi ^
      (hierarchyOrientationBefore address depth).1 *
    (hierarchyDigit
      (addressLetter address depth)).coefficient

/-- One arbitrary oriented source digit in the internal plane. -/
def internalOrientedDigit
    (orientation : Fin 6)
    (letter : CAPHierarchyLetter) :
    CAPProjectionPlane :=
  capInternalProjection
    (capXi ^ orientation.1 *
      (hierarchyDigit letter).coefficient)

/-- One oriented hierarchy digit in the published internal/star plane. -/
def internalHierarchyDigit
    (address : CAPHierarchyAddress)
    (depth : ℕ) :
    CAPProjectionPlane :=
  internalOrientedDigit
    (hierarchyOrientationBefore address depth)
    (addressLetter address depth)

/-! ## The star image of the finite physical re-rooting ledger -/

/--
Apply the published star map to the finite re-rooted displacement from
`CAPHierarchyDigits`.
-/
def internalRerootedPrefixPhase
    (depth : ℕ)
    (address : CAPHierarchyAddress) :
    CAPProjectionPlane :=
  capInternalProjection
    (rerootedDisplacementCoefficient
      (observeLegalPatch depth address))

@[simp] theorem internalRerootedPrefixPhase_zero
    (address : CAPHierarchyAddress) :
    internalRerootedPrefixPhase 0 address = 0 := by
  simp [internalRerootedPrefixPhase]

/--
The exact finite physical re-rooting recurrence becomes a contracting
affine recurrence under the published star map.

No convergence of this particular newest-digit-first recurrence is claimed:
an arbitrary varying digit sequence need not make
`xₙ₊₁ = η₋ xₙ + dₙ` converge.
-/
theorem internalRerootedPrefixPhase_succ
    (depth : ℕ)
    (address : CAPHierarchyAddress) :
    internalRerootedPrefixPhase (depth + 1) address =
      etaConjReal •
          internalRerootedPrefixPhase depth address +
        internalHierarchyDigit address depth := by
  rw [internalRerootedPrefixPhase,
    rerootedDisplacementCoefficient_succ,
    map_add, capInternalProjection_inflate]
  rw [show
    prefixInit
        (observeLegalPatch (depth + 1) address) =
      observeLegalPatch depth address by
        exact
          observeLegalPatch_projective
            (Nat.le_succ depth) address]
  rw [←
    hierarchyOrientationBefore_eq_cumulativeOrientation
      address depth]
  rfl

/-! ## Finite coefficient and internal-coordinate recurrences -/

/--
The depth-`n` exact coefficient term before applying the star map.  Its
`n` CAP inflations become the contracting factor `η₋^n` internally.
-/
def internalPhaseCoefficientTerm
    (depth : ℕ)
    (address : CAPHierarchyAddress) :
    CAPCoeff :=
  (capInflate^[depth])
    (orientedHierarchyDigitCoefficient address depth)

/-- The corresponding depth-`n` term in the internal plane. -/
def internalPhaseTerm
    (depth : ℕ)
    (address : CAPHierarchyAddress) :
    CAPProjectionPlane :=
  etaConjReal ^ depth •
    internalHierarchyDigit address depth

/-- Every finite internal term is exactly the star image of its coefficient. -/
theorem internalPhaseTerm_eq_projection
    (depth : ℕ)
    (address : CAPHierarchyAddress) :
    internalPhaseTerm depth address =
      capInternalProjection
        (internalPhaseCoefficientTerm depth address) := by
  rw [internalPhaseCoefficientTerm,
    capInternalProjection_iterate_inflate]
  rfl

/-- Exact finite coefficient sum induced by the first `depth` letters. -/
def finiteInternalPhaseCoefficient
    (depth : ℕ)
    (address : CAPHierarchyAddress) :
    CAPCoeff :=
  ∑ index ∈ Finset.range depth,
    internalPhaseCoefficientTerm index address

/-- Finite internal-coordinate phase of the first `depth` letters. -/
def internalPhasePartialSum
    (depth : ℕ)
    (address : CAPHierarchyAddress) :
    CAPProjectionPlane :=
  ∑ index ∈ Finset.range depth,
    internalPhaseTerm index address

@[simp] theorem finiteInternalPhaseCoefficient_zero
    (address : CAPHierarchyAddress) :
    finiteInternalPhaseCoefficient 0 address = 0 := by
  simp [finiteInternalPhaseCoefficient]

@[simp] theorem internalPhasePartialSum_zero
    (address : CAPHierarchyAddress) :
    internalPhasePartialSum 0 address = 0 := by
  simp [internalPhasePartialSum]

/-- One-step recurrence for the exact finite coefficient sum. -/
theorem finiteInternalPhaseCoefficient_succ
    (depth : ℕ)
    (address : CAPHierarchyAddress) :
    finiteInternalPhaseCoefficient (depth + 1) address =
      finiteInternalPhaseCoefficient depth address +
        internalPhaseCoefficientTerm depth address := by
  rw [finiteInternalPhaseCoefficient,
    Finset.sum_range_succ]
  rfl

/-- One-step recurrence for the finite internal-coordinate phase. -/
theorem internalPhasePartialSum_succ
    (depth : ℕ)
    (address : CAPHierarchyAddress) :
    internalPhasePartialSum (depth + 1) address =
      internalPhasePartialSum depth address +
        etaConjReal ^ depth •
          internalHierarchyDigit address depth := by
  rw [internalPhasePartialSum,
    Finset.sum_range_succ]
  rfl

/-- The finite sum is exactly the published star image of its coefficient. -/
theorem internalPhasePartialSum_eq_projection
    (depth : ℕ)
    (address : CAPHierarchyAddress) :
    internalPhasePartialSum depth address =
      capInternalProjection
        (finiteInternalPhaseCoefficient depth address) := by
  simp only [finiteInternalPhaseCoefficient,
    internalPhasePartialSum, map_sum]
  apply Finset.sum_congr rfl
  intro index hindex
  exact internalPhaseTerm_eq_projection index address

/-! ## Continuity of finite observations -/

theorem continuous_addressLetter
    (depth : ℕ) :
    Continuous
      (fun address : CAPHierarchyAddress =>
        addressLetter address depth) := by
  exact
    (continuous_apply depth).comp
      continuous_subtype_val

theorem continuous_hierarchyOrientationBefore
    (depth : ℕ) :
    Continuous
      (fun address : CAPHierarchyAddress =>
        hierarchyOrientationBefore address depth) := by
  induction depth with
  | zero =>
      exact continuous_const
  | succ depth inductionHypothesis =>
      let appendOrientation :
          Fin 6 × CAPHierarchyLetter → Fin 6 :=
        fun input =>
          addOrientation input.1
            (hierarchyDigit input.2).childOrientation
      have hAppend :
          Continuous appendOrientation :=
        continuous_of_discreteTopology
      exact
        hAppend.comp
          (inductionHypothesis.prodMk
            (continuous_addressLetter depth))

theorem continuous_internalHierarchyDigit
    (depth : ℕ) :
    Continuous
      (fun address : CAPHierarchyAddress =>
        internalHierarchyDigit address depth) := by
  let realizeDigit :
      Fin 6 × CAPHierarchyLetter →
        CAPProjectionPlane :=
    fun input =>
      internalOrientedDigit input.1 input.2
  have hRealize :
      Continuous realizeDigit :=
    continuous_of_discreteTopology
  have hPair :
      Continuous
        (fun address : CAPHierarchyAddress =>
          (hierarchyOrientationBefore address depth,
            addressLetter address depth)) :=
    (continuous_hierarchyOrientationBefore depth).prodMk
      (continuous_addressLetter depth)
  have hComposition := hRealize.comp hPair
  simpa only [Function.comp_def, realizeDigit,
    internalHierarchyDigit] using hComposition

theorem continuous_internalPhaseTerm
    (depth : ℕ) :
    Continuous
      (internalPhaseTerm depth) := by
  change Continuous
    (fun address : CAPHierarchyAddress =>
      (etaConjReal ^ depth : ℝ) •
        internalHierarchyDigit address depth)
  exact
    (continuous_internalHierarchyDigit depth).const_smul
      (etaConjReal ^ depth)

theorem continuous_internalPhasePartialSum
    (depth : ℕ) :
    Continuous
      (internalPhasePartialSum depth) := by
  unfold internalPhasePartialSum
  exact
    continuous_finsetSum (Finset.range depth)
      (fun index _ =>
        continuous_internalPhaseTerm index)

/-! ## Uniform geometric control -/

/--
An explicit upper bound for the finite `6 × 22` oriented-digit alphabet:
the sum of all of its nonnegative norms.
-/
def internalHierarchyDigitBound : ℝ :=
  ∑ orientation : Fin 6,
    ∑ letter : CAPHierarchyLetter,
      ‖internalOrientedDigit orientation letter‖

theorem norm_internalOrientedDigit_le_bound
    (orientation : Fin 6)
    (letter : CAPHierarchyLetter) :
    ‖internalOrientedDigit orientation letter‖ ≤
      internalHierarchyDigitBound := by
  have hLetter :
      ‖internalOrientedDigit orientation letter‖ ≤
        ∑ candidate : CAPHierarchyLetter,
          ‖internalOrientedDigit orientation candidate‖ := by
    exact Finset.single_le_sum
      (fun _ _ => norm_nonneg _)
      (Finset.mem_univ letter)
  have hOrientation :
      (∑ candidate : CAPHierarchyLetter,
          ‖internalOrientedDigit orientation candidate‖) ≤
        internalHierarchyDigitBound := by
    rw [internalHierarchyDigitBound]
    exact Finset.single_le_sum
      (fun _ _ =>
        Finset.sum_nonneg
          (fun _ _ => norm_nonneg _))
      (Finset.mem_univ orientation)
  exact hLetter.trans hOrientation

theorem internalHierarchyDigitBound_nonneg :
    0 ≤ internalHierarchyDigitBound := by
  exact Finset.sum_nonneg
    (fun _ _ =>
      Finset.sum_nonneg
        (fun _ _ => norm_nonneg _))

theorem norm_internalHierarchyDigit_le_bound
    (address : CAPHierarchyAddress)
    (depth : ℕ) :
    ‖internalHierarchyDigit address depth‖ ≤
      internalHierarchyDigitBound := by
  exact
    norm_internalOrientedDigit_le_bound
      (hierarchyOrientationBefore address depth)
      (addressLetter address depth)

/-- The uniform scalar majorant for the depth-`n` internal term. -/
def internalPhaseMajorant (depth : ℕ) : ℝ :=
  internalHierarchyDigitBound *
    etaConjReal ^ depth

theorem internalPhaseMajorant_nonneg
    (depth : ℕ) :
    0 ≤ internalPhaseMajorant depth := by
  exact mul_nonneg
    internalHierarchyDigitBound_nonneg
    (pow_nonneg etaConjReal_pos.le depth)

theorem summable_internalPhaseMajorant :
    Summable internalPhaseMajorant := by
  exact
    (summable_geometric_of_lt_one
      etaConjReal_pos.le
      etaConjReal_lt_one).mul_left
        internalHierarchyDigitBound

theorem norm_internalPhaseTerm_le_majorant
    (depth : ℕ)
    (address : CAPHierarchyAddress) :
    ‖internalPhaseTerm depth address‖ ≤
      internalPhaseMajorant depth := by
  calc
    ‖internalPhaseTerm depth address‖ =
        etaConjReal ^ depth *
          ‖internalHierarchyDigit address depth‖ := by
      rw [internalPhaseTerm, norm_smul,
        Real.norm_eq_abs,
        abs_of_nonneg
          (pow_nonneg etaConjReal_pos.le depth)]
    _ ≤
        etaConjReal ^ depth *
          internalHierarchyDigitBound :=
      mul_le_mul_of_nonneg_left
        (norm_internalHierarchyDigit_le_bound
          address depth)
        (pow_nonneg etaConjReal_pos.le depth)
    _ = internalPhaseMajorant depth := by
      rw [internalPhaseMajorant, mul_comm]

theorem summable_internalPhaseTerm
    (address : CAPHierarchyAddress) :
    Summable
      (fun depth =>
        internalPhaseTerm depth address) :=
  summable_internalPhaseMajorant.of_norm_bounded
    (fun depth =>
      norm_internalPhaseTerm_le_majorant depth address)

/-! ## The continuous limiting internal phase -/

/-- The convergent internal/star phase of an infinite hierarchy address. -/
def internalHierarchyPhase
    (address : CAPHierarchyAddress) :
    CAPProjectionPlane :=
  ∑' depth : ℕ,
    internalPhaseTerm depth address

theorem hasSum_internalHierarchyPhase
    (address : CAPHierarchyAddress) :
    HasSum
        (fun depth =>
          internalPhaseTerm depth address)
        (internalHierarchyPhase address) :=
  (summable_internalPhaseTerm address).hasSum

theorem tendsto_internalPhasePartialSum
    (address : CAPHierarchyAddress) :
    Tendsto
        (fun depth =>
          internalPhasePartialSum depth address)
        atTop
        (𝓝 (internalHierarchyPhase address)) := by
  exact
    (hasSum_internalHierarchyPhase address).tendsto_sum_nat

/-- The convergence of finite internal phases is uniform in the address. -/
theorem tendstoUniformly_internalPhasePartialSum :
    TendstoUniformly
      internalPhasePartialSum
      internalHierarchyPhase
      atTop := by
  exact
    tendstoUniformly_tsum_nat
      summable_internalPhaseMajorant
      norm_internalPhaseTerm_le_majorant

/--
The limiting internal phase is continuous on the compact hierarchy
transversal.
-/
theorem continuous_internalHierarchyPhase :
    Continuous internalHierarchyPhase := by
  exact
    continuous_tsum
      continuous_internalPhaseTerm
      summable_internalPhaseMajorant
      norm_internalPhaseTerm_le_majorant

/-- The internal phase packaged as a continuous map on the transversal. -/
def internalHierarchyPhaseContinuous :
    C(CAPHierarchyAddress, CAPProjectionPlane) :=
  ⟨internalHierarchyPhase,
    continuous_internalHierarchyPhase⟩

/-! ## Explicit uniform tail and Cauchy estimates -/

/-- Closed-form geometric tail bound after `depth` letters. -/
def internalPhaseTailBound
    (depth : ℕ) : ℝ :=
  internalHierarchyDigitBound *
    etaConjReal ^ depth *
      (1 - etaConjReal)⁻¹

theorem internalPhaseTailBound_nonneg
    (depth : ℕ) :
    0 ≤ internalPhaseTailBound depth := by
  have hdenominator :
      0 < 1 - etaConjReal := by
    linarith [etaConjReal_lt_one]
  exact mul_nonneg
    (mul_nonneg internalHierarchyDigitBound_nonneg
      (pow_nonneg etaConjReal_pos.le depth))
    (inv_nonneg.mpr hdenominator.le)

/-- The uniform geometric tail envelope tends to zero. -/
theorem tendsto_internalPhaseTailBound_zero :
    Tendsto internalPhaseTailBound
      atTop (𝓝 0) := by
  change Tendsto
    (fun depth : ℕ =>
      internalHierarchyDigitBound *
        etaConjReal ^ depth *
          (1 - etaConjReal)⁻¹)
    atTop (𝓝 0)
  have hPower :
      Tendsto
        (fun depth : ℕ =>
          etaConjReal ^ depth)
        atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one
      etaConjReal_pos.le etaConjReal_lt_one
  simpa using
    (hPower.const_mul
      internalHierarchyDigitBound).mul_const
        (1 - etaConjReal)⁻¹

/-- Exact sum of the scalar majorant tail. -/
theorem tsum_internalPhaseMajorant_tail
    (depth : ℕ) :
    (∑' offset : ℕ,
      internalPhaseMajorant (depth + offset)) =
        internalPhaseTailBound depth := by
  rw [internalPhaseTailBound]
  simp_rw [internalPhaseMajorant, pow_add]
  simp_rw [← mul_assoc]
  rw [tsum_mul_left,
    tsum_geometric_of_lt_one
      etaConjReal_pos.le etaConjReal_lt_one]

/--
Uniform geometric error between a finite internal phase and its limit.
-/
theorem dist_internalPhasePartialSum_phase_le
    (depth : ℕ)
    (address : CAPHierarchyAddress) :
    dist
        (internalPhasePartialSum depth address)
        (internalHierarchyPhase address) ≤
      internalPhaseTailBound depth := by
  have hIncrement :
      ∀ index : ℕ,
        dist
            (internalPhasePartialSum index address)
            (internalPhasePartialSum
              (index + 1) address) ≤
          internalPhaseMajorant index := by
    intro index
    rw [internalPhasePartialSum_succ,
      dist_eq_norm]
    simpa [internalPhaseTerm, add_sub_cancel_left] using
      norm_internalPhaseTerm_le_majorant
        index address
  have hTail :=
    dist_le_tsum_of_dist_le_of_tendsto
      internalPhaseMajorant hIncrement
      summable_internalPhaseMajorant
      (tendsto_internalPhasePartialSum address)
      depth
  rw [tsum_internalPhaseMajorant_tail] at hTail
  exact hTail

/--
Uniform Cauchy bound for any two finite internal phases.
-/
theorem dist_internalPhasePartialSum_le
    (first second : ℕ)
    (address : CAPHierarchyAddress) :
    dist
        (internalPhasePartialSum first address)
        (internalPhasePartialSum second address) ≤
      internalPhaseTailBound first +
        internalPhaseTailBound second := by
  calc
    dist
        (internalPhasePartialSum first address)
        (internalPhasePartialSum second address) ≤
      dist
          (internalPhasePartialSum first address)
          (internalHierarchyPhase address) +
        dist
          (internalHierarchyPhase address)
          (internalPhasePartialSum second address) :=
      dist_triangle _ _ _
    _ ≤
        internalPhaseTailBound first +
          internalPhaseTailBound second := by
      apply add_le_add
      · exact
          dist_internalPhasePartialSum_phase_le
            first address
      · simpa [dist_comm] using
          dist_internalPhasePartialSum_phase_le
            second address

theorem cauchySeq_internalPhasePartialSum
    (address : CAPHierarchyAddress) :
    CauchySeq
      (fun depth =>
        internalPhasePartialSum depth address) :=
  (tendsto_internalPhasePartialSum address).cauchySeq

end

end CAPInternalHierarchyPhase
end HatHull
end EEPRH
