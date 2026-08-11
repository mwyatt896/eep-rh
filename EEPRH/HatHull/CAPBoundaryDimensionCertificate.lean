import EEPRH.HatHull.CAPFiniteContactAutomaton
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Finite boundary-dimension certificates for CAP contacts

`CAPFiniteContactAutomaton` gives:

* a finite carrier of geometrically productive component-window contacts;
* a finite carrier of typed descent arrows;
* an exact affine branch map of contraction ratio `η₋`; and
* an exact finite graph-directed recursion, conditional only on the named
  physical-boundary bridge `ProductiveBranchClosure`.

This file packages the standard finite weighted certificate used to prove
that a graph-directed boundary has Hausdorff dimension below the ambient
dimension.

For an exponent `s`, the weighted transfer operator is

`(Tₛ w)(v) = Σ_{v → u} η₋^s w(u)`.

A certificate consists of a strictly positive weight vector `w`, an exponent
`0 < s < 2`, and a uniform factor `q < 1` such that

`Tₛ w ≤ q w`.

The finite algebraic part is proved here, including geometric decay of every
iterated transfer and the exact Lipschitz/Hausdorff-measure estimate for each
branch.  The graph-directed covering argument is also proved directly:
finite typed path cylinders cover at every depth, their diameters tend
uniformly to zero, and their total `s`-cost is squeezed to zero by the
superharmonic certificate.  Mathlib's general liminf covering bound then
gives vanishing critical Hausdorff measure and `dimH ≤ s`.

No contact table, floating-point geometry, or physical-boundary
identification is introduced.  The only remaining premise is
`ProductiveBranchClosure`, the separately documented geometric statement
identifying which abstract component-window branches remain genuine
physical CAP boundary contacts.
-/

namespace EEPRH
namespace HatHull
namespace CAPBoundaryDimensionCertificate

open scoped BigOperators MeasureTheory ENNReal NNReal Topology
open Set
open Filter
open MeasureTheory
open CAPCutAndProjectDensity
open CAPInternalHierarchyPhase
open CAPInternalWindowIFS
open CAPWindowContactScaffold
open CAPFiniteContactAutomaton
open AnalyticEEP.NativeHatFrequencyModule

noncomputable section

/-! ## Bounded productive overlap loci -/

/-- Every component-overlap locus lies inside its left compact window. -/
theorem componentWindowOverlapLocus_subset_left
    (state : CAPWindowContactState) :
    ComponentWindowOverlapLocus state ⊆
      capInternalWindows state.left := by
  intro point hpoint
  exact hpoint.1

/-- Every component-overlap locus is metrically bounded. -/
theorem isBounded_componentWindowOverlapLocus
    (state : CAPWindowContactState) :
    Bornology.IsBounded
      (ComponentWindowOverlapLocus state) := by
  exact
    (capInternalWindows state.left).isCompact.isBounded.subset
      (componentWindowOverlapLocus_subset_left state)

/-- Every component-overlap locus has finite extended diameter. -/
theorem ediam_componentWindowOverlapLocus_ne_top
    (state : CAPWindowContactState) :
    Metric.ediam (ComponentWindowOverlapLocus state) ≠ ∞ :=
  (isBounded_componentWindowOverlapLocus state).ediam_ne_top

/-! ## Exact branch contraction -/

/-- The nonnegative contraction ratio of every internal CAP branch. -/
def capBoundaryBranchRatio : ℝ≥0 :=
  ⟨etaConjReal, etaConjReal_pos.le⟩

theorem capBoundaryBranchRatio_pos :
    0 < capBoundaryBranchRatio :=
  etaConjReal_pos

theorem capBoundaryBranchRatio_lt_one :
    capBoundaryBranchRatio < 1 :=
  etaConjReal_lt_one

/-- Every productive contact branch uses the exact CAP contraction ratio. -/
theorem ProductiveContactEdge.lipschitzWith_branch
    {source target : ProductiveContactState}
    (edge : ProductiveContactEdge source target) :
    LipschitzWith capBoundaryBranchRatio
      (edgeAffine edge.leftEdge.1) := by
  exact lipschitzWith_edgeAffine edge.leftEdge.1

/-- Extended diameter contracts by at most the exact CAP branch ratio. -/
theorem ProductiveContactEdge.ediam_branchLocus_le
    {source target : ProductiveContactState}
    (edge : ProductiveContactEdge source target) :
    Metric.ediam edge.branchLocus ≤
      capBoundaryBranchRatio *
        Metric.ediam
          (ComponentWindowOverlapLocus target.1) := by
  exact
    (ProductiveContactEdge.lipschitzWith_branch edge).ediam_image_le _

/--
At every nonnegative Hausdorff exponent, the measure of one branch is
bounded by `η₋^s` times the measure of its target locus.
-/
theorem ProductiveContactEdge.hausdorffMeasure_branchLocus_le
    {source target : ProductiveContactState}
    (edge : ProductiveContactEdge source target)
    (exponent : ℝ)
    (hexponent : 0 ≤ exponent) :
    Measure.hausdorffMeasure exponent edge.branchLocus ≤
      (capBoundaryBranchRatio : ℝ≥0∞) ^ exponent *
        Measure.hausdorffMeasure exponent
          (ComponentWindowOverlapLocus target.1) := by
  exact
    (ProductiveContactEdge.lipschitzWith_branch edge).hausdorffMeasure_image_le
      hexponent _

/-! ## Finite productive paths and their geometric cylinders -/

/--
A length-`depth` path beginning at a fixed productive contact state.

The recursive sigma presentation keeps the endpoint and every typed edge in
the data while making finiteness automatic from the finite state and edge
carriers.
-/
def ProductiveContactPath
    (source : ProductiveContactState) :
    ℕ → Type
  | 0 => PUnit
  | depth + 1 =>
      Σ target : ProductiveContactState,
        ProductiveContactEdge source target ×
          ProductiveContactPath target depth

/-- Every fixed-depth productive path carrier is finite. -/
noncomputable instance productiveContactPathFintype
    (source : ProductiveContactState)
    (depth : ℕ) :
    Fintype (ProductiveContactPath source depth) := by
  induction depth generalizing source with
  | zero =>
      simp [ProductiveContactPath]
      infer_instance
  | succ depth inductionHypothesis =>
      simp only [ProductiveContactPath]
      infer_instance

/-- Terminal productive contact state of a finite path. -/
def ProductiveContactPath.terminal
    {source : ProductiveContactState} :
    (depth : ℕ) →
      ProductiveContactPath source depth →
        ProductiveContactState
  | 0, _ => source
  | depth + 1, path =>
      ProductiveContactPath.terminal depth path.2.2

/-- Affine CAP branch map obtained by composing all arrows of a path. -/
def ProductiveContactPath.branchMap
    {source : ProductiveContactState} :
    (depth : ℕ) →
      ProductiveContactPath source depth →
        CAPProjectionPlane → CAPProjectionPlane
  | 0, _ => id
  | depth + 1, path =>
      edgeAffine path.2.1.leftEdge.1 ∘
        ProductiveContactPath.branchMap depth path.2.2

/-- Geometric cylinder carried by one finite productive path. -/
def ProductiveContactPath.branchLocus
    {source : ProductiveContactState}
    {depth : ℕ}
    (path : ProductiveContactPath source depth) :
    Set CAPProjectionPlane :=
  ProductiveContactPath.branchMap depth path ''
    ComponentWindowOverlapLocus
      (ProductiveContactPath.terminal depth path).1

/-- A depth-`n` productive branch is `η₋^n`-Lipschitz. -/
theorem ProductiveContactPath.lipschitzWith_branchMap
    {source : ProductiveContactState}
    (depth : ℕ)
    (path : ProductiveContactPath source depth) :
    LipschitzWith (capBoundaryBranchRatio ^ depth)
      (ProductiveContactPath.branchMap depth path) := by
  induction depth generalizing source with
  | zero =>
      simpa [ProductiveContactPath.branchMap] using
        (LipschitzWith.id :
          LipschitzWith (1 : ℝ≥0)
            (id : CAPProjectionPlane → CAPProjectionPlane))
  | succ depth inductionHypothesis =>
      rcases path with ⟨target, edge, tail⟩
      simpa [ProductiveContactPath.branchMap, pow_succ, mul_comm] using
        (ProductiveContactEdge.lipschitzWith_branch edge).comp
          (inductionHypothesis tail)

/-- Exact path cylinders contract extended diameter geometrically. -/
theorem ProductiveContactPath.ediam_branchLocus_le
    {source : ProductiveContactState}
    {depth : ℕ}
    (path : ProductiveContactPath source depth) :
    Metric.ediam path.branchLocus ≤
      (capBoundaryBranchRatio ^ depth : ℝ≥0) *
        Metric.ediam
          (ComponentWindowOverlapLocus
            (ProductiveContactPath.terminal depth path).1) := by
  exact
    (ProductiveContactPath.lipschitzWith_branchMap depth path).ediam_image_le _

/--
At every depth, the path cylinders form an exact finite cover of the source
overlap locus.
-/
theorem productiveContactPath_cover
    (hclosure : ProductiveBranchClosure)
    (source : ProductiveContactState)
    (depth : ℕ) :
    ComponentWindowOverlapLocus source.1 =
      ⋃ path : ProductiveContactPath source depth,
        ProductiveContactPath.branchLocus path := by
  induction depth generalizing source with
  | zero =>
      ext point
      simp [ProductiveContactPath,
        ProductiveContactPath.branchLocus,
        ProductiveContactPath.branchMap,
        ProductiveContactPath.terminal]
  | succ depth inductionHypothesis =>
      ext point
      constructor
      · intro hpoint
        rw [productiveContact_graphDirected hclosure source] at hpoint
        rw [mem_iUnion] at hpoint
        rcases hpoint with ⟨target, hpoint⟩
        rw [mem_iUnion] at hpoint
        rcases hpoint with ⟨edge, middle, hmiddle, hpointEq⟩
        rw [inductionHypothesis target] at hmiddle
        rw [mem_iUnion] at hmiddle
        rcases hmiddle with ⟨tail, endpoint, hendpoint, hmiddleEq⟩
        rw [mem_iUnion]
        refine ⟨⟨target, edge, tail⟩, endpoint, hendpoint, ?_⟩
        change
          edgeAffine edge.leftEdge.1
              (ProductiveContactPath.branchMap depth tail endpoint) =
            point
        rw [hmiddleEq]
        exact hpointEq
      · intro hpoint
        rw [mem_iUnion] at hpoint
        rcases hpoint with
          ⟨⟨target, edge, tail⟩,
            endpoint, hendpoint, hpointEq⟩
        rw [productiveContact_graphDirected hclosure source]
        rw [mem_iUnion]
        refine ⟨target, ?_⟩
        rw [mem_iUnion]
        refine
          ⟨edge,
            ProductiveContactPath.branchMap depth tail endpoint,
            ?_, ?_⟩
        · rw [inductionHypothesis target]
          rw [mem_iUnion]
          exact ⟨tail, endpoint, hendpoint, rfl⟩
        · exact hpointEq

/-! ## Uniform cylinder diameters -/

/-- Finite nonnegative diameter of one productive overlap locus. -/
def productiveOverlapDiameter
    (state : ProductiveContactState) :
    ℝ≥0 :=
  (Metric.ediam
    (ComponentWindowOverlapLocus state.1)).toNNReal

/-- The NNReal diameter definition coerces back to the exact `ediam`. -/
theorem coe_productiveOverlapDiameter
    (state : ProductiveContactState) :
    (productiveOverlapDiameter state : ℝ≥0∞) =
      Metric.ediam
        (ComponentWindowOverlapLocus state.1) := by
  exact
    ENNReal.coe_toNNReal
      (ediam_componentWindowOverlapLocus_ne_top state.1)

/-- A finite global diameter majorant for all productive states. -/
def productiveOverlapDiameterSum : ℝ≥0 :=
  ∑ state : ProductiveContactState,
    productiveOverlapDiameter state

theorem productiveOverlapDiameter_le_sum
    (state : ProductiveContactState) :
    productiveOverlapDiameter state ≤
      productiveOverlapDiameterSum := by
  unfold productiveOverlapDiameterSum
  exact
    Finset.single_le_sum
      (fun _ _ => bot_le)
      (Finset.mem_univ state)

/-- Uniform maximum diameter scale for every depth-`n` cylinder. -/
def productiveCoverRadius
    (depth : ℕ) :
    ℝ≥0∞ :=
  ((capBoundaryBranchRatio ^ depth *
      productiveOverlapDiameterSum : ℝ≥0) : ℝ≥0∞)

/-- The uniform productive cover radius tends to zero. -/
theorem tendsto_productiveCoverRadius_zero :
    Tendsto productiveCoverRadius atTop (𝓝 0) := by
  change
    Tendsto
      (fun depth =>
        ((capBoundaryBranchRatio ^ depth *
            productiveOverlapDiameterSum : ℝ≥0) : ℝ≥0∞))
      atTop (𝓝 0)
  simpa only [zero_mul, ENNReal.coe_zero] using
    ENNReal.tendsto_coe.2
      ((NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
        capBoundaryBranchRatio_lt_one).mul_const
          productiveOverlapDiameterSum)

/-- Every depth-`n` path cylinder has diameter below the uniform radius. -/
theorem ProductiveContactPath.ediam_branchLocus_le_coverRadius
    {source : ProductiveContactState}
    {depth : ℕ}
    (path : ProductiveContactPath source depth) :
    Metric.ediam path.branchLocus ≤
      productiveCoverRadius depth := by
  calc
    Metric.ediam path.branchLocus
        ≤
          (capBoundaryBranchRatio ^ depth : ℝ≥0) *
            Metric.ediam
              (ComponentWindowOverlapLocus
                (ProductiveContactPath.terminal depth path).1) :=
      ProductiveContactPath.ediam_branchLocus_le path
    _ =
          ((capBoundaryBranchRatio ^ depth *
              productiveOverlapDiameter
                (ProductiveContactPath.terminal depth path) :
                ℝ≥0) : ℝ≥0∞) := by
      rw [← coe_productiveOverlapDiameter]
      norm_cast
    _ ≤
          ((capBoundaryBranchRatio ^ depth *
              productiveOverlapDiameterSum : ℝ≥0) : ℝ≥0∞) := by
      exact_mod_cast
        mul_le_mul_right
          (productiveOverlapDiameter_le_sum
            (ProductiveContactPath.terminal depth path))
          (capBoundaryBranchRatio ^ depth)
    _ = productiveCoverRadius depth :=
      rfl

/-! ## One-step Hausdorff-measure transfer -/

/-- The Hausdorff-measure version of the finite contact transfer operator. -/
def boundaryHausdorffTransfer
    (exponent : ℝ)
    (mass : ProductiveContactState → ℝ≥0∞)
    (source : ProductiveContactState) :
    ℝ≥0∞ :=
  ∑ target : ProductiveContactState,
    ∑ _edge : ProductiveContactEdge source target,
      (capBoundaryBranchRatio : ℝ≥0∞) ^ exponent *
        mass target

/--
Under the sole productive-branch closure bridge, Hausdorff measure of a
source locus is bounded by the finite weighted sum of target measures.
-/
theorem hausdorffMeasure_component_le_transfer
    (hclosure : ProductiveBranchClosure)
    (exponent : ℝ)
    (hexponent : 0 ≤ exponent)
    (source : ProductiveContactState) :
    Measure.hausdorffMeasure exponent
        (ComponentWindowOverlapLocus source.1) ≤
      boundaryHausdorffTransfer exponent
        (fun target =>
          Measure.hausdorffMeasure exponent
            (ComponentWindowOverlapLocus target.1))
        source := by
  rw [productiveContact_graphDirected hclosure source]
  calc
    Measure.hausdorffMeasure exponent
          (⋃ target : ProductiveContactState,
            ⋃ edge : ProductiveContactEdge source target,
              edge.branchLocus)
        ≤
          ∑' target : ProductiveContactState,
            Measure.hausdorffMeasure exponent
              (⋃ edge : ProductiveContactEdge source target,
                edge.branchLocus) :=
      measure_iUnion_le _
    _ ≤
          ∑' target : ProductiveContactState,
            ∑' edge : ProductiveContactEdge source target,
              Measure.hausdorffMeasure exponent
                edge.branchLocus :=
      ENNReal.tsum_le_tsum
        (fun target => measure_iUnion_le _)
    _ =
          ∑ target : ProductiveContactState,
            ∑ edge : ProductiveContactEdge source target,
              Measure.hausdorffMeasure exponent
                edge.branchLocus := by
      simp only [tsum_fintype]
    _ ≤
          ∑ target : ProductiveContactState,
            ∑ edge : ProductiveContactEdge source target,
              (capBoundaryBranchRatio : ℝ≥0∞) ^ exponent *
                Measure.hausdorffMeasure exponent
                  (ComponentWindowOverlapLocus target.1) := by
      apply Finset.sum_le_sum
      intro target _
      apply Finset.sum_le_sum
      intro edge _
      exact
        ProductiveContactEdge.hausdorffMeasure_branchLocus_le
          edge exponent hexponent
    _ = _ := rfl

/-! ## The finite weighted transfer operator -/

/--
Weighted outgoing branch mass at one productive contact state.

The inner finite sum counts the typed incoming-edge pairs realizing arrows
from `source` to `target`.
-/
def boundaryTransfer
    (exponent : ℝ)
    (mass : ProductiveContactState → ℝ≥0)
    (source : ProductiveContactState) :
    ℝ≥0 :=
  ∑ target : ProductiveContactState,
    ∑ _edge : ProductiveContactEdge source target,
      NNReal.rpow capBoundaryBranchRatio exponent *
        mass target

theorem boundaryTransfer_nonnegative
    (exponent : ℝ)
    (mass : ProductiveContactState → ℝ≥0)
    (source : ProductiveContactState) :
    0 ≤ boundaryTransfer exponent mass source :=
  bot_le

/-- The finite transfer operator is monotone in the state mass. -/
theorem boundaryTransfer_mono
    (exponent : ℝ)
    {left right : ProductiveContactState → ℝ≥0}
    (hle : ∀ state, left state ≤ right state)
    (source : ProductiveContactState) :
    boundaryTransfer exponent left source ≤
      boundaryTransfer exponent right source := by
  unfold boundaryTransfer
  apply Finset.sum_le_sum
  intro target _
  apply Finset.sum_le_sum
  intro edge _
  exact
    mul_le_mul_right
      (hle target)
      (NNReal.rpow capBoundaryBranchRatio exponent)

/-- Constant nonnegative scaling commutes with the finite transfer. -/
theorem boundaryTransfer_smul
    (exponent : ℝ)
    (scalar : ℝ≥0)
    (mass : ProductiveContactState → ℝ≥0)
    (source : ProductiveContactState) :
    boundaryTransfer exponent
        (fun state => scalar * mass state) source =
      scalar * boundaryTransfer exponent mass source := by
  unfold boundaryTransfer
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro target _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro edge _
  simp [mul_assoc, mul_comm]

/-- Iterate the finite weighted boundary transfer. -/
def boundaryTransferIterate
    (exponent : ℝ) :
    ℕ →
      (ProductiveContactState → ℝ≥0) →
        ProductiveContactState → ℝ≥0
  | 0, mass => mass
  | depth + 1, mass =>
      boundaryTransfer exponent
        (boundaryTransferIterate exponent depth mass)

@[simp] theorem boundaryTransferIterate_zero
    (exponent : ℝ)
    (mass : ProductiveContactState → ℝ≥0) :
    boundaryTransferIterate exponent 0 mass = mass :=
  rfl

@[simp] theorem boundaryTransferIterate_succ
    (exponent : ℝ)
    (depth : ℕ)
    (mass : ProductiveContactState → ℝ≥0) :
    boundaryTransferIterate exponent (depth + 1) mass =
      boundaryTransfer exponent
        (boundaryTransferIterate exponent depth mass) :=
  rfl

/-- Every transfer iterate is monotone in its terminal mass. -/
theorem boundaryTransferIterate_mono
    (exponent : ℝ)
    (depth : ℕ)
    {left right : ProductiveContactState → ℝ≥0}
    (hle : ∀ state, left state ≤ right state)
    (source : ProductiveContactState) :
    boundaryTransferIterate exponent depth left source ≤
      boundaryTransferIterate exponent depth right source := by
  induction depth generalizing source with
  | zero =>
      exact hle source
  | succ depth inductionHypothesis =>
      exact
        boundaryTransfer_mono exponent
          (fun state => inductionHypothesis state)
          source

/-- Constant scaling commutes with every transfer iterate. -/
theorem boundaryTransferIterate_smul
    (exponent : ℝ)
    (depth : ℕ)
    (scalar : ℝ≥0)
    (mass : ProductiveContactState → ℝ≥0)
    (source : ProductiveContactState) :
    boundaryTransferIterate exponent depth
        (fun state => scalar * mass state) source =
      scalar *
        boundaryTransferIterate exponent depth mass source := by
  induction depth generalizing source with
  | zero =>
      rfl
  | succ depth inductionHypothesis =>
      rw [boundaryTransferIterate_succ]
      calc
        boundaryTransfer exponent
              (boundaryTransferIterate exponent depth
                (fun state => scalar * mass state))
              source
            =
              boundaryTransfer exponent
                (fun state =>
                  scalar *
                    boundaryTransferIterate exponent depth mass state)
                source := by
          congr 1
          funext state
          exact inductionHypothesis state
        _ =
              scalar *
                boundaryTransfer exponent
                  (boundaryTransferIterate exponent depth mass)
                  source :=
          boundaryTransfer_smul exponent scalar
            (boundaryTransferIterate exponent depth mass)
            source
        _ = _ :=
          rfl

/-! ## Strict finite superharmonic certificates -/

/--
A finite nonnegative superharmonic boundary-dimension certificate.

Strict positivity of the state weights prevents a zero-weight state from
hiding a productive boundary component.  The factor `decay < 1` records a
uniform strict contraction of the weighted transfer.
-/
structure BoundaryDimensionCertificate where
  exponent : ℝ≥0
  exponent_pos : 0 < exponent
  exponent_lt_two : exponent < 2
  weight : ProductiveContactState → ℝ≥0
  weight_pos : ∀ state, 0 < weight state
  decay : ℝ≥0
  decay_lt_one : decay < 1
  superharmonic :
    ∀ source,
      boundaryTransfer (exponent : ℝ) weight source ≤
        decay * weight source

/--
The weighted mass of every depth-`n` branch family is bounded by
`q^n w(source)`.
-/
theorem BoundaryDimensionCertificate.iterate_weight_le
    (certificate : BoundaryDimensionCertificate)
    (depth : ℕ)
    (source : ProductiveContactState) :
    boundaryTransferIterate
        (certificate.exponent : ℝ)
        depth certificate.weight source ≤
      certificate.decay ^ depth *
        certificate.weight source := by
  induction depth generalizing source with
  | zero =>
      simp
  | succ depth inductionHypothesis =>
      rw [boundaryTransferIterate_succ]
      calc
        boundaryTransfer
              (certificate.exponent : ℝ)
              (boundaryTransferIterate
                (certificate.exponent : ℝ)
                depth certificate.weight)
              source
            ≤
              boundaryTransfer
                (certificate.exponent : ℝ)
                (fun state =>
                  certificate.decay ^ depth *
                    certificate.weight state)
                source :=
          boundaryTransfer_mono
            (certificate.exponent : ℝ)
            (fun state =>
              inductionHypothesis state)
            source
        _ =
            certificate.decay ^ depth *
              boundaryTransfer
                (certificate.exponent : ℝ)
                certificate.weight source :=
          boundaryTransfer_smul
            (certificate.exponent : ℝ)
            (certificate.decay ^ depth)
            certificate.weight source
        _ ≤
            certificate.decay ^ depth *
              (certificate.decay *
                certificate.weight source) :=
          mul_le_mul_right
            (certificate.superharmonic source)
            (certificate.decay ^ depth)
        _ =
            certificate.decay ^ (depth + 1) *
              certificate.weight source := by
          rw [pow_succ]
          ac_rfl

/-- The exact certificate majorant converges geometrically to zero. -/
theorem BoundaryDimensionCertificate.tendsto_majorant_zero
    (certificate : BoundaryDimensionCertificate)
    (source : ProductiveContactState) :
    Tendsto
      (fun depth =>
        certificate.decay ^ depth *
          certificate.weight source)
      atTop
      (𝓝 0) := by
  simpa using
    (NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
      certificate.decay_lt_one).mul_const
      (certificate.weight source)

/-! ## Terminal costs and exact finite path sums -/

/--
The `s`-power of the finite terminal diameter attached to one productive
state.
-/
def BoundaryDimensionCertificate.terminalCost
    (certificate : BoundaryDimensionCertificate)
    (state : ProductiveContactState) :
    ℝ≥0 :=
  NNReal.rpow (productiveOverlapDiameter state)
    (certificate.exponent : ℝ)

/--
Hausdorff cost of one typed path before coercion to `ℝ≥0∞`.

Each arrow contributes the exact factor `η₋^s`.
-/
def BoundaryDimensionCertificate.pathCost
    (certificate : BoundaryDimensionCertificate)
    {source : ProductiveContactState} :
    (depth : ℕ) →
      ProductiveContactPath source depth →
        ℝ≥0
  | 0, _ =>
      certificate.terminalCost source
  | depth + 1, path =>
      NNReal.rpow capBoundaryBranchRatio
          (certificate.exponent : ℝ) *
        certificate.pathCost depth path.2.2

/-- Closed form for the cost of a finite productive path. -/
theorem BoundaryDimensionCertificate.pathCost_eq
    (certificate : BoundaryDimensionCertificate)
    {source : ProductiveContactState}
    (depth : ℕ)
    (path : ProductiveContactPath source depth) :
    certificate.pathCost depth path =
      (NNReal.rpow capBoundaryBranchRatio
        (certificate.exponent : ℝ)) ^ depth *
        certificate.terminalCost
          (ProductiveContactPath.terminal depth path) := by
  induction depth generalizing source with
  | zero =>
      simp [BoundaryDimensionCertificate.pathCost,
        ProductiveContactPath.terminal]
  | succ depth inductionHypothesis =>
      rcases path with ⟨target, edge, tail⟩
      simp only [BoundaryDimensionCertificate.pathCost,
        ProductiveContactPath.terminal]
      rw [inductionHypothesis]
      rw [pow_succ]
      ac_rfl

/--
The `s`-power of a path-cylinder diameter is bounded by its exact finite
path cost.
-/
theorem BoundaryDimensionCertificate.ediam_branchLocus_rpow_le_pathCost
    (certificate : BoundaryDimensionCertificate)
    {source : ProductiveContactState}
    {depth : ℕ}
    (path : ProductiveContactPath source depth) :
    Metric.ediam path.branchLocus ^
        (certificate.exponent : ℝ) ≤
      (certificate.pathCost depth path : ℝ≥0∞) := by
  have hdiameter :
      Metric.ediam path.branchLocus ≤
        ((capBoundaryBranchRatio ^ depth *
            productiveOverlapDiameter
              (ProductiveContactPath.terminal depth path) :
              ℝ≥0) : ℝ≥0∞) := by
    calc
      Metric.ediam path.branchLocus
          ≤
            (capBoundaryBranchRatio ^ depth : ℝ≥0) *
              Metric.ediam
                (ComponentWindowOverlapLocus
                  (ProductiveContactPath.terminal depth path).1) :=
        ProductiveContactPath.ediam_branchLocus_le path
      _ =
            ((capBoundaryBranchRatio ^ depth *
                productiveOverlapDiameter
                  (ProductiveContactPath.terminal depth path) :
                  ℝ≥0) : ℝ≥0∞) := by
        rw [← coe_productiveOverlapDiameter]
        norm_cast
  calc
    Metric.ediam path.branchLocus ^
          (certificate.exponent : ℝ)
        ≤
          (((capBoundaryBranchRatio ^ depth *
              productiveOverlapDiameter
                (ProductiveContactPath.terminal depth path) :
                ℝ≥0) : ℝ≥0∞) ^
            (certificate.exponent : ℝ)) :=
      ENNReal.rpow_le_rpow hdiameter
        certificate.exponent_pos.le
    _ =
          (((capBoundaryBranchRatio ^ depth *
              productiveOverlapDiameter
                (ProductiveContactPath.terminal depth path) :
                ℝ≥0) ^
            (certificate.exponent : ℝ) : ℝ≥0) : ℝ≥0∞) := by
      exact
        (ENNReal.coe_rpow_of_nonneg _
          certificate.exponent_pos.le).symm
    _ =
          (((NNReal.rpow capBoundaryBranchRatio
              (certificate.exponent : ℝ)) ^ depth *
            certificate.terminalCost
              (ProductiveContactPath.terminal depth path) :
                ℝ≥0) : ℝ≥0∞) := by
      congr 1
      unfold BoundaryDimensionCertificate.terminalCost
      change
        (capBoundaryBranchRatio ^ depth *
            productiveOverlapDiameter
              (ProductiveContactPath.terminal depth path)) ^
              (certificate.exponent : ℝ) =
          (capBoundaryBranchRatio ^
              (certificate.exponent : ℝ)) ^ depth *
            productiveOverlapDiameter
              (ProductiveContactPath.terminal depth path) ^
                (certificate.exponent : ℝ)
      rw [NNReal.mul_rpow]
      congr 1
      calc
        (capBoundaryBranchRatio ^ depth) ^
              (certificate.exponent : ℝ)
            =
              capBoundaryBranchRatio ^
                ((depth : ℝ) *
                  (certificate.exponent : ℝ)) := by
          rw [NNReal.rpow_natCast_mul]
        _ =
              capBoundaryBranchRatio ^
                ((certificate.exponent : ℝ) *
                  (depth : ℝ)) := by
          rw [mul_comm]
        _ =
              (capBoundaryBranchRatio ^
                (certificate.exponent : ℝ)) ^ depth := by
          rw [NNReal.rpow_mul_natCast]
    _ =
          (certificate.pathCost depth path : ℝ≥0∞) := by
      rw [certificate.pathCost_eq depth path]

/--
Summing finite path costs is exactly the `depth`-fold boundary transfer of
the terminal-diameter costs.
-/
theorem BoundaryDimensionCertificate.sum_pathCost_eq_transferIterate
    (certificate : BoundaryDimensionCertificate)
    (source : ProductiveContactState)
    (depth : ℕ) :
    ∑ path : ProductiveContactPath source depth,
        certificate.pathCost depth path =
      boundaryTransferIterate
        (certificate.exponent : ℝ)
        depth certificate.terminalCost source := by
  induction depth generalizing source with
  | zero =>
      change
        ∑ _path : PUnit,
            certificate.terminalCost source =
          certificate.terminalCost source
      rw [Fintype.sum_unique]
  | succ depth inductionHypothesis =>
      simp only [ProductiveContactPath,
        BoundaryDimensionCertificate.pathCost,
        boundaryTransferIterate_succ,
        boundaryTransfer]
      simp_rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro target _
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro edge _
      rw [← inductionHypothesis target]
      rw [Finset.mul_sum]

/--
Finite scaling constant which makes the strictly positive certificate
weights dominate every terminal-diameter cost.
-/
def BoundaryDimensionCertificate.diameterScale
    (certificate : BoundaryDimensionCertificate) :
    ℝ≥0 :=
  ∑ state : ProductiveContactState,
    certificate.terminalCost state /
      certificate.weight state

/-- Every terminal-diameter cost is dominated by the scaled weight. -/
theorem BoundaryDimensionCertificate.terminalCost_le_scaledWeight
    (certificate : BoundaryDimensionCertificate)
    (state : ProductiveContactState) :
    certificate.terminalCost state ≤
      certificate.diameterScale *
        certificate.weight state := by
  have hratio :
      certificate.terminalCost state /
          certificate.weight state ≤
        certificate.diameterScale := by
    unfold BoundaryDimensionCertificate.diameterScale
    exact
      Finset.single_le_sum
        (fun candidate _ =>
          show
            0 ≤
              certificate.terminalCost candidate /
                certificate.weight candidate
          from bot_le)
        (Finset.mem_univ state)
  calc
    certificate.terminalCost state
        =
          certificate.terminalCost state /
              certificate.weight state *
            certificate.weight state := by
      rw [div_mul_cancel₀ _
        (ne_of_gt (certificate.weight_pos state))]
    _ ≤
          certificate.diameterScale *
            certificate.weight state :=
      mul_le_mul_left hratio
        (certificate.weight state)

/--
Total cost of all depth-`n` path cylinders has the geometric certificate
majorant `C q^n w(source)`.
-/
theorem BoundaryDimensionCertificate.sum_pathCost_le_majorant
    (certificate : BoundaryDimensionCertificate)
    (source : ProductiveContactState)
    (depth : ℕ) :
    ∑ path : ProductiveContactPath source depth,
        certificate.pathCost depth path ≤
      certificate.diameterScale *
        (certificate.decay ^ depth *
          certificate.weight source) := by
  rw [certificate.sum_pathCost_eq_transferIterate source depth]
  calc
    boundaryTransferIterate
          (certificate.exponent : ℝ)
          depth certificate.terminalCost source
        ≤
          boundaryTransferIterate
            (certificate.exponent : ℝ)
            depth
            (fun state =>
              certificate.diameterScale *
                certificate.weight state)
            source :=
      boundaryTransferIterate_mono
        (certificate.exponent : ℝ) depth
        certificate.terminalCost_le_scaledWeight source
    _ =
          certificate.diameterScale *
            boundaryTransferIterate
              (certificate.exponent : ℝ)
              depth certificate.weight source :=
      boundaryTransferIterate_smul
        (certificate.exponent : ℝ) depth
        certificate.diameterScale certificate.weight source
    _ ≤
          certificate.diameterScale *
            (certificate.decay ^ depth *
              certificate.weight source) :=
      mul_le_mul_right
        (certificate.iterate_weight_le depth source)
        certificate.diameterScale

/-! ## Direct Hausdorff-content passage -/

/--
The total `s`-Hausdorff cost of all depth-`n` path cylinders tends to zero.

This is the analytic heart of the graph-directed covering proof.  It is a
direct squeeze between the exact cylinder costs and the finite certificate
majorant `C q^n w(source)`.
-/
theorem BoundaryDimensionCertificate.tendsto_pathCylinderCost_zero
    (certificate : BoundaryDimensionCertificate)
    (source : ProductiveContactState) :
    Tendsto
      (fun depth =>
        ∑ path : ProductiveContactPath source depth,
          Metric.ediam path.branchLocus ^
            (certificate.exponent : ℝ))
      atTop
      (𝓝 0) := by
  have hmajorantNN :
      Tendsto
        (fun depth =>
          certificate.diameterScale *
            (certificate.decay ^ depth *
              certificate.weight source))
        atTop
        (𝓝 0) := by
    simpa only [mul_zero] using
      (certificate.tendsto_majorant_zero source).const_mul
        certificate.diameterScale
  have hmajorant :
      Tendsto
        (fun depth =>
          ((certificate.diameterScale *
            (certificate.decay ^ depth *
              certificate.weight source) : ℝ≥0) : ℝ≥0∞))
        atTop
        (𝓝 0) := by
    exact ENNReal.tendsto_coe.2 hmajorantNN
  refine
    tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds hmajorant
      (fun _ => bot_le) ?_
  intro depth
  calc
    (∑ path : ProductiveContactPath source depth,
        Metric.ediam path.branchLocus ^
          (certificate.exponent : ℝ))
        ≤
          ∑ path : ProductiveContactPath source depth,
            (certificate.pathCost depth path : ℝ≥0∞) :=
      Finset.sum_le_sum
        (fun path _ =>
          certificate.ediam_branchLocus_rpow_le_pathCost path)
    _ =
          ((∑ path : ProductiveContactPath source depth,
              certificate.pathCost depth path : ℝ≥0) :
            ℝ≥0∞) := by
      rw [ENNReal.ofNNReal_finsetSum]
    _ ≤
          ((certificate.diameterScale *
            (certificate.decay ^ depth *
              certificate.weight source) : ℝ≥0) :
            ℝ≥0∞) := by
      exact_mod_cast
        certificate.sum_pathCost_le_majorant source depth

/--
The depth-path covers prove that the critical Hausdorff measure of every
productive component vanishes.
-/
theorem hausdorffMeasure_component_eq_zero
    (hclosure : ProductiveBranchClosure)
    (certificate : BoundaryDimensionCertificate)
    (source : ProductiveContactState) :
    Measure.hausdorffMeasure
        (certificate.exponent : ℝ)
        (ComponentWindowOverlapLocus source.1) = 0 := by
  apply le_zero_iff.mp
  calc
    Measure.hausdorffMeasure
          (certificate.exponent : ℝ)
          (ComponentWindowOverlapLocus source.1)
        ≤
          liminf
            (fun depth =>
              ∑ path : ProductiveContactPath source depth,
                Metric.ediam path.branchLocus ^
                  (certificate.exponent : ℝ))
            atTop := by
      exact
        Measure.hausdorffMeasure_le_liminf_sum
          (X := CAPProjectionPlane)
          (β := ℕ)
          (ι := fun depth =>
            ProductiveContactPath source depth)
          (l := atTop)
          (certificate.exponent : ℝ)
          (ComponentWindowOverlapLocus source.1)
          productiveCoverRadius
          tendsto_productiveCoverRadius_zero
          (fun (_depth : ℕ) path => path.branchLocus)
          (Eventually.of_forall
            (fun _depth path =>
              ProductiveContactPath.ediam_branchLocus_le_coverRadius
                path))
          (Eventually.of_forall
            (fun depth => by
              rw [← productiveContactPath_cover
                hclosure source depth]))
    _ = 0 :=
      (certificate.tendsto_pathCylinderCost_zero source).liminf_eq

/--
The generic finite graph-directed weighted-cover theorem, specialized to the
CAP productive contact automaton and proved from first principles above.
-/
theorem dimH_component_le_certificate
    (hclosure : ProductiveBranchClosure)
    (certificate : BoundaryDimensionCertificate)
    (state : ProductiveContactState) :
    dimH (ComponentWindowOverlapLocus state.1) ≤
      (certificate.exponent : ℝ≥0∞) := by
  apply dimH_le_of_hausdorffMeasure_ne_top
  rw [hausdorffMeasure_component_eq_zero
    hclosure certificate state]
  exact ENNReal.zero_ne_top

/-- The union of all productive component-overlap loci. -/
def ProductiveBoundaryLocus :
    Set CAPProjectionPlane :=
  ⋃ state : ProductiveContactState,
    ComponentWindowOverlapLocus state.1

/-! ## Dimension and planar-volume consequences -/

/--
The direct path-cover theorem and a strict certificate put every productive
component below ambient dimension two.
-/
theorem dimH_component_lt_two
    (hclosure : ProductiveBranchClosure)
    (certificate : BoundaryDimensionCertificate)
    (state : ProductiveContactState) :
    dimH (ComponentWindowOverlapLocus state.1) <
      (2 : ℝ≥0∞) := by
  exact
    (dimH_component_le_certificate
      hclosure certificate state).trans_lt
      (by
        exact_mod_cast certificate.exponent_lt_two)

/-- Every productive component-overlap locus has zero planar volume. -/
theorem volume_component_eq_zero
    (hclosure : ProductiveBranchClosure)
    (certificate : BoundaryDimensionCertificate)
    (state : ProductiveContactState) :
    volume (ComponentWindowOverlapLocus state.1) = 0 := by
  rw [← hausdorffMeasure_prod_real]
  exact
    hausdorffMeasure_of_dimH_lt
      (X := CAPCutAndProjectDensity.CAPProjectionPlane)
      (d := (2 : ℝ≥0))
      (dimH_component_lt_two
        hclosure certificate state)

/-- The finite union of all productive loci has dimension at most `s`. -/
theorem dimH_productiveBoundaryLocus_le
    (hclosure : ProductiveBranchClosure)
    (certificate : BoundaryDimensionCertificate) :
    dimH ProductiveBoundaryLocus ≤
      (certificate.exponent : ℝ≥0∞) := by
  rw [ProductiveBoundaryLocus, dimH_iUnion]
  exact
    iSup_le
      (fun state =>
        dimH_component_le_certificate
          hclosure certificate state)

/-- The full finite productive boundary union has Hausdorff dimension `< 2`. -/
theorem dimH_productiveBoundaryLocus_lt_two
    (hclosure : ProductiveBranchClosure)
    (certificate : BoundaryDimensionCertificate) :
    dimH ProductiveBoundaryLocus < (2 : ℝ≥0∞) := by
  exact
    (dimH_productiveBoundaryLocus_le
      hclosure certificate).trans_lt
      (by
        exact_mod_cast certificate.exponent_lt_two)

/-- The complete productive boundary union has zero planar volume. -/
theorem volume_productiveBoundaryLocus_eq_zero
    (hclosure : ProductiveBranchClosure)
    (certificate : BoundaryDimensionCertificate) :
    volume ProductiveBoundaryLocus = 0 := by
  rw [← hausdorffMeasure_prod_real]
  exact
    hausdorffMeasure_of_dimH_lt
      (X := CAPCutAndProjectDensity.CAPProjectionPlane)
      (d := (2 : ℝ≥0))
      (dimH_productiveBoundaryLocus_lt_two
        hclosure certificate)

end
end CAPBoundaryDimensionCertificate
end HatHull
end EEPRH
