import EEPRH.HatHull.CAPAncestryTransversal
import EEPRH.HatHull.CAPInternalHierarchyPhase

/-!
# The canonical contracting star coordinate of CAP supertile ancestry

For an outward ancestry letter, the source table records a child inside its
parent.  Normalize the level-zero child orientation to zero.  If the source
relative orientation is `o`, then

`child orientation = parent orientation + o`,

so the next parent orientation is obtained by subtracting `o`.  The physical
control-point relation expanded through successively larger parents is

`x₀ - ηⁿ xₙ = Σ_{j<n} ηʲ R_{θ_{j+1}} dⱼ`.

Applying the published star map replaces the expanding `η` by the
contracting conjugate `η₋`.  This file constructs the resulting infinite
coordinate

`Σ_{j≥0} η₋ʲ (R_{θ_{j+1}} dⱼ)⋆`

and proves exact finite realization, uniform convergence, continuity, and
the same explicit geometric tail bound as the finite source alphabet.

Unlike the forward refinement series in `CAPInternalHierarchyPhase`, this
series is indexed in the outward pointed-tile ancestry direction.  It is
the canonical candidate for the transversal's internal coordinate.  A
physical hull, translation re-rooting, model-set window, and MEF theorem
still require separate geometric construction.
-/

namespace EEPRH
namespace HatHull
namespace CAPAncestryInternalPhase

open scoped BigOperators Topology
open Filter
open CAPReturnFourierModule
open CAPMinkowskiTorus
open CAPCutAndProjectDensity
open CAPSourceDisplacementTable
open CAPHierarchyTransversal
open CAPHierarchyDigits
open CAPInternalHierarchyPhase
open CAPAncestryTransversal
open AnalyticEEP
open AnalyticEEP.NativeHatFrequencyModule

noncomputable section

/-! ## Outward orientation transport -/

/-- The ancestry occurrence at one outward level. -/
def ancestryLetter
    (address : CAPAncestryAddress)
    (depth : ℕ) :
    CAPHierarchyLetter :=
  address.1 depth

/-- Subtraction in the sixfold orientation group. -/
def subtractAncestryOrientation
    (left right : Fin 6) : Fin 6 :=
  ⟨(left.1 + 6 - right.1) % 6,
    Nat.mod_lt _ (by decide)⟩

/--
Subtracting the relative child orientation recovers the unique parent
orientation: `parent + relative = child` in the sixfold group.
-/
theorem add_subtractAncestryOrientation
    (child relative : Fin 6) :
    addOrientation
        (subtractAncestryOrientation child relative)
        relative =
      child := by
  apply Fin.ext
  simp [addOrientation, subtractAncestryOrientation]
  omega

/--
Absolute orientation of the level-`depth` tile relative to the normalized
level-zero tile.
-/
def ancestryTileOrientation
    (address : CAPAncestryAddress) :
    ℕ → Fin 6
  | 0 => 0
  | depth + 1 =>
      subtractAncestryOrientation
        (ancestryTileOrientation address depth)
        (hierarchyDigit
          (ancestryLetter address depth)).childOrientation

@[simp] theorem ancestryTileOrientation_zero
    (address : CAPAncestryAddress) :
    ancestryTileOrientation address 0 = 0 :=
  rfl

@[simp] theorem ancestryTileOrientation_succ
    (address : CAPAncestryAddress)
    (depth : ℕ) :
    ancestryTileOrientation address (depth + 1) =
      subtractAncestryOrientation
        (ancestryTileOrientation address depth)
        (hierarchyDigit
          (ancestryLetter address depth)).childOrientation :=
  rfl

/-- Parent orientation used to rotate the source digit at one level. -/
def ancestryParentOrientation
    (address : CAPAncestryAddress)
    (depth : ℕ) :
    Fin 6 :=
  ancestryTileOrientation address (depth + 1)

/-- The transported orientations satisfy the source relative-orientation law. -/
theorem ancestry_parent_add_relative_eq_child
    (address : CAPAncestryAddress)
    (depth : ℕ) :
    addOrientation
        (ancestryParentOrientation address depth)
        (hierarchyDigit
          (ancestryLetter address depth)).childOrientation =
      ancestryTileOrientation address depth := by
  rw [ancestryParentOrientation,
    ancestryTileOrientation_succ]
  exact
    add_subtractAncestryOrientation _ _

/-! ## Exact finite ancestry coordinate -/

/-- The source digit at one level, rotated by its absolute parent. -/
def orientedAncestryDigitCoefficient
    (address : CAPAncestryAddress)
    (depth : ℕ) :
    CAPCoeff :=
  capXi ^
      (ancestryParentOrientation address depth).1 *
    (hierarchyDigit
      (ancestryLetter address depth)).coefficient

/-- The oriented source digit in the published internal plane. -/
def ancestryInternalDigit
    (address : CAPAncestryAddress)
    (depth : ℕ) :
    CAPProjectionPlane :=
  internalOrientedDigit
    (ancestryParentOrientation address depth)
    (ancestryLetter address depth)

/-- Depth-`n` coefficient term before applying the star projection. -/
def ancestryPhaseCoefficientTerm
    (depth : ℕ)
    (address : CAPAncestryAddress) :
    CAPCoeff :=
  (capInflate^[depth])
    (orientedAncestryDigitCoefficient address depth)

/-- Depth-`n` term in the contracting internal plane. -/
def ancestryPhaseTerm
    (depth : ℕ)
    (address : CAPAncestryAddress) :
    CAPProjectionPlane :=
  etaConjReal ^ depth •
    ancestryInternalDigit address depth

/-- Each finite term is exactly the star image of its CAP coefficient. -/
theorem ancestryPhaseTerm_eq_projection
    (depth : ℕ)
    (address : CAPAncestryAddress) :
    ancestryPhaseTerm depth address =
      capInternalProjection
        (ancestryPhaseCoefficientTerm depth address) := by
  rw [ancestryPhaseCoefficientTerm,
    capInternalProjection_iterate_inflate]
  rfl

/-- Exact finite physical-module ancestry difference. -/
def finiteAncestryPhaseCoefficient
    (depth : ℕ)
    (address : CAPAncestryAddress) :
    CAPCoeff :=
  ∑ index ∈ Finset.range depth,
    ancestryPhaseCoefficientTerm index address

/-- Finite internal coordinate of the first `depth` ancestry levels. -/
def ancestryPhasePartialSum
    (depth : ℕ)
    (address : CAPAncestryAddress) :
    CAPProjectionPlane :=
  ∑ index ∈ Finset.range depth,
    ancestryPhaseTerm index address

@[simp] theorem finiteAncestryPhaseCoefficient_zero
    (address : CAPAncestryAddress) :
    finiteAncestryPhaseCoefficient 0 address = 0 := by
  simp [finiteAncestryPhaseCoefficient]

@[simp] theorem ancestryPhasePartialSum_zero
    (address : CAPAncestryAddress) :
    ancestryPhasePartialSum 0 address = 0 := by
  simp [ancestryPhasePartialSum]

theorem finiteAncestryPhaseCoefficient_succ
    (depth : ℕ)
    (address : CAPAncestryAddress) :
    finiteAncestryPhaseCoefficient (depth + 1) address =
      finiteAncestryPhaseCoefficient depth address +
        ancestryPhaseCoefficientTerm depth address := by
  rw [finiteAncestryPhaseCoefficient,
    Finset.sum_range_succ]
  rfl

theorem ancestryPhasePartialSum_succ
    (depth : ℕ)
    (address : CAPAncestryAddress) :
    ancestryPhasePartialSum (depth + 1) address =
      ancestryPhasePartialSum depth address +
        etaConjReal ^ depth •
          ancestryInternalDigit address depth := by
  rw [ancestryPhasePartialSum,
    Finset.sum_range_succ]
  rfl

/-- The complete finite star coordinate is the star of the coefficient sum. -/
theorem ancestryPhasePartialSum_eq_projection
    (depth : ℕ)
    (address : CAPAncestryAddress) :
    ancestryPhasePartialSum depth address =
      capInternalProjection
        (finiteAncestryPhaseCoefficient depth address) := by
  simp only [finiteAncestryPhaseCoefficient,
    ancestryPhasePartialSum, map_sum]
  apply Finset.sum_congr rfl
  intro index hindex
  exact ancestryPhaseTerm_eq_projection index address

/-! ## Continuity of finite ancestry observations -/

theorem continuous_ancestryLetter
    (depth : ℕ) :
    Continuous
      (fun address : CAPAncestryAddress =>
        ancestryLetter address depth) := by
  exact
    (continuous_apply depth).comp
      continuous_subtype_val

theorem continuous_ancestryTileOrientation
    (depth : ℕ) :
    Continuous
      (fun address : CAPAncestryAddress =>
        ancestryTileOrientation address depth) := by
  induction depth with
  | zero =>
      exact continuous_const
  | succ depth inductionHypothesis =>
      let parentOrientation :
          Fin 6 × CAPHierarchyLetter → Fin 6 :=
        fun input =>
          subtractAncestryOrientation input.1
            (hierarchyDigit input.2).childOrientation
      have hParent :
          Continuous parentOrientation :=
        continuous_of_discreteTopology
      exact
        hParent.comp
          (inductionHypothesis.prodMk
            (continuous_ancestryLetter depth))

theorem continuous_ancestryInternalDigit
    (depth : ℕ) :
    Continuous
      (fun address : CAPAncestryAddress =>
        ancestryInternalDigit address depth) := by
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
        (fun address : CAPAncestryAddress =>
          (ancestryParentOrientation address depth,
            ancestryLetter address depth)) :=
    (continuous_ancestryTileOrientation
      (depth + 1)).prodMk
        (continuous_ancestryLetter depth)
  have hComposition := hRealize.comp hPair
  simpa only [Function.comp_def, realizeDigit,
    ancestryInternalDigit,
    ancestryParentOrientation] using hComposition

theorem continuous_ancestryPhaseTerm
    (depth : ℕ) :
    Continuous
      (ancestryPhaseTerm depth) := by
  change Continuous
    (fun address : CAPAncestryAddress =>
      (etaConjReal ^ depth : ℝ) •
        ancestryInternalDigit address depth)
  exact
    (continuous_ancestryInternalDigit depth).const_smul
      (etaConjReal ^ depth)

theorem continuous_ancestryPhasePartialSum
    (depth : ℕ) :
    Continuous
      (ancestryPhasePartialSum depth) := by
  unfold ancestryPhasePartialSum
  exact
    continuous_finsetSum (Finset.range depth)
      (fun index _ =>
        continuous_ancestryPhaseTerm index)

/-! ## Uniform convergence and the canonical ancestry phase -/

theorem norm_ancestryInternalDigit_le_bound
    (address : CAPAncestryAddress)
    (depth : ℕ) :
    ‖ancestryInternalDigit address depth‖ ≤
      internalHierarchyDigitBound := by
  exact
    norm_internalOrientedDigit_le_bound
      (ancestryParentOrientation address depth)
      (ancestryLetter address depth)

theorem norm_ancestryPhaseTerm_le_majorant
    (depth : ℕ)
    (address : CAPAncestryAddress) :
    ‖ancestryPhaseTerm depth address‖ ≤
      internalPhaseMajorant depth := by
  calc
    ‖ancestryPhaseTerm depth address‖ =
        etaConjReal ^ depth *
          ‖ancestryInternalDigit address depth‖ := by
      rw [ancestryPhaseTerm, norm_smul,
        Real.norm_eq_abs,
        abs_of_nonneg
          (pow_nonneg etaConjReal_pos.le depth)]
    _ ≤
        etaConjReal ^ depth *
          internalHierarchyDigitBound :=
      mul_le_mul_of_nonneg_left
        (norm_ancestryInternalDigit_le_bound
          address depth)
        (pow_nonneg etaConjReal_pos.le depth)
    _ = internalPhaseMajorant depth := by
      rw [internalPhaseMajorant, mul_comm]

theorem summable_ancestryPhaseTerm
    (address : CAPAncestryAddress) :
    Summable
      (fun depth =>
        ancestryPhaseTerm depth address) :=
  summable_internalPhaseMajorant.of_norm_bounded
    (fun depth =>
      norm_ancestryPhaseTerm_le_majorant
        depth address)

/-- Canonical contracting star coordinate of an infinite outward ancestry. -/
def ancestryInternalPhase
    (address : CAPAncestryAddress) :
    CAPProjectionPlane :=
  ∑' depth : ℕ,
    ancestryPhaseTerm depth address

theorem hasSum_ancestryInternalPhase
    (address : CAPAncestryAddress) :
    HasSum
        (fun depth =>
          ancestryPhaseTerm depth address)
        (ancestryInternalPhase address) :=
  (summable_ancestryPhaseTerm address).hasSum

theorem tendsto_ancestryPhasePartialSum
    (address : CAPAncestryAddress) :
    Tendsto
        (fun depth =>
          ancestryPhasePartialSum depth address)
        atTop
        (𝓝 (ancestryInternalPhase address)) := by
  exact
    (hasSum_ancestryInternalPhase address).tendsto_sum_nat

theorem tendstoUniformly_ancestryPhasePartialSum :
    TendstoUniformly
      ancestryPhasePartialSum
      ancestryInternalPhase
      atTop := by
  exact
    tendstoUniformly_tsum_nat
      summable_internalPhaseMajorant
      norm_ancestryPhaseTerm_le_majorant

theorem continuous_ancestryInternalPhase :
    Continuous ancestryInternalPhase := by
  exact
    continuous_tsum
      continuous_ancestryPhaseTerm
      summable_internalPhaseMajorant
      norm_ancestryPhaseTerm_le_majorant

def ancestryInternalPhaseContinuous :
    C(CAPAncestryAddress, CAPProjectionPlane) :=
  ⟨ancestryInternalPhase,
    continuous_ancestryInternalPhase⟩

/-- Uniform tail estimate inherited from the finite source alphabet. -/
theorem dist_ancestryPhasePartialSum_phase_le
    (depth : ℕ)
    (address : CAPAncestryAddress) :
    dist
        (ancestryPhasePartialSum depth address)
        (ancestryInternalPhase address) ≤
      internalPhaseTailBound depth := by
  have hIncrement :
      ∀ index : ℕ,
        dist
            (ancestryPhasePartialSum index address)
            (ancestryPhasePartialSum
              (index + 1) address) ≤
          internalPhaseMajorant index := by
    intro index
    rw [ancestryPhasePartialSum_succ,
      dist_eq_norm]
    simpa [ancestryPhaseTerm,
      add_sub_cancel_left] using
      norm_ancestryPhaseTerm_le_majorant
        index address
  have hTail :=
    dist_le_tsum_of_dist_le_of_tendsto
      internalPhaseMajorant hIncrement
      summable_internalPhaseMajorant
      (tendsto_ancestryPhasePartialSum address)
      depth
  rw [tsum_internalPhaseMajorant_tail] at hTail
  exact hTail

/-- Any two finite ancestry phases obey a uniform Cauchy estimate. -/
theorem dist_ancestryPhasePartialSum_le
    (first second : ℕ)
    (address : CAPAncestryAddress) :
    dist
        (ancestryPhasePartialSum first address)
        (ancestryPhasePartialSum second address) ≤
      internalPhaseTailBound first +
        internalPhaseTailBound second := by
  calc
    dist
        (ancestryPhasePartialSum first address)
        (ancestryPhasePartialSum second address) ≤
      dist
          (ancestryPhasePartialSum first address)
          (ancestryInternalPhase address) +
        dist
          (ancestryInternalPhase address)
          (ancestryPhasePartialSum second address) :=
      dist_triangle _ _ _
    _ ≤
        internalPhaseTailBound first +
          internalPhaseTailBound second := by
      apply add_le_add
      · exact
          dist_ancestryPhasePartialSum_phase_le
            first address
      · simpa [dist_comm] using
          dist_ancestryPhasePartialSum_phase_le
            second address

end

end CAPAncestryInternalPhase
end HatHull
end EEPRH
