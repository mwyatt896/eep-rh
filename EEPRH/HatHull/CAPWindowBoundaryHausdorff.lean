import EEPRH.HatHull.CAPWindowBoundaryStrictDimension

/-!
# Strict Hausdorff dimension of CAP component frontiers

This file iterates the exact deleted-cylinder block constructed in
`CAPWindowBoundaryStrictDimension`.  The finite block transfer contracts at
one exponent strictly below two.  Exact affine path cylinders then give
Hausdorff covers whose total cost tends to zero.
-/

namespace EEPRH
namespace HatHull
namespace CAPWindowBoundaryHausdorff

open scoped BigOperators MeasureTheory ENNReal NNReal Topology
open Set
open Filter
open MeasureTheory
open CAPCutAndProjectDensity
open CAPInternalHierarchyPhase
open CAPInternalWindowIFS
open CAPFWindowRenewalMarkov
open CAPFWindowNonreturnTailNull
open CAPWindowBoundaryStrictDimension
open CAPTotalInternalWindow
open AnalyticEEP.NativeHatFrequencyModule

noncomputable section

/-! ## Finite allowed-block paths -/

/-- A path of `blocks` allowed common-depth prefixes from one component. -/
def AllowedBlockPath
    (block : UniformInteriorBlock)
    (source : CAPWindowClass) : ℕ → Type
  | 0 => PUnit
  | blocks + 1 =>
      Σ route : AllowedBlock block source,
        AllowedBlockPath block
          (backwardPrefixTerminal route.1) blocks

noncomputable instance allowedBlockPathFintype
    (block : UniformInteriorBlock)
    (source : CAPWindowClass)
    (blocks : ℕ) :
    Fintype (AllowedBlockPath block source blocks) := by
  induction blocks generalizing source with
  | zero =>
      simp [AllowedBlockPath]
      infer_instance
  | succ blocks inductionHypothesis =>
      simp only [AllowedBlockPath]
      infer_instance

/-- Terminal component of an allowed block path. -/
def AllowedBlockPath.terminal
    {block : UniformInteriorBlock}
    {source : CAPWindowClass} :
    (blocks : ℕ) →
      AllowedBlockPath block source blocks →
        CAPWindowClass
  | 0, _ => source
  | blocks + 1, path =>
      AllowedBlockPath.terminal blocks path.2

/-- Affine composition carried by an allowed block path. -/
def AllowedBlockPath.branchMap
    {block : UniformInteriorBlock}
    {source : CAPWindowClass} :
    (blocks : ℕ) →
      AllowedBlockPath block source blocks →
        CAPProjectionPlane → CAPProjectionPlane
  | 0, _ => id
  | blocks + 1, path =>
      backwardPrefixAffine path.1.1 ∘
        AllowedBlockPath.branchMap blocks path.2

/-- Terminal-frontier cylinder carried by an allowed block path. -/
def AllowedBlockPath.branchLocus
    {block : UniformInteriorBlock}
    {source : CAPWindowClass}
    {blocks : ℕ}
    (path : AllowedBlockPath block source blocks) :
    Set CAPProjectionPlane :=
  AllowedBlockPath.branchMap blocks path ''
    frontier
      (capInternalWindows
        (AllowedBlockPath.terminal blocks path) :
          Set CAPProjectionPlane)

/-- Every finite backward prefix has its exact contraction constant. -/
def prefixRatio (depth : ℕ) : ℝ≥0 :=
  ⟨etaConjReal ^ depth,
    pow_nonneg etaConjReal_pos.le depth⟩

@[simp] theorem coe_prefixRatio
    (depth : ℕ) :
    (prefixRatio depth : ℝ) = etaConjReal ^ depth := rfl

theorem lipschitzWith_backwardPrefixAffine
    {depth : ℕ}
    {target : CAPWindowClass}
    (route : BackwardPrefix depth target) :
    LipschitzWith (prefixRatio depth)
      (backwardPrefixAffine route) := by
  induction depth generalizing target with
  | zero =>
      have hid :=
        (LipschitzWith.id :
          LipschitzWith (1 : ℝ≥0)
            (id : CAPProjectionPlane → CAPProjectionPlane))
      have hcoeff : prefixRatio 0 = 1 := by
        apply NNReal.eq
        rfl
      rw [hcoeff]
      simpa only [backwardPrefixAffine] using hid
  | succ depth inductionHypothesis =>
      rcases route with ⟨edge, tail⟩
      have hedge :
          LipschitzWith (prefixRatio 1)
            (edgeAffine edge.1) := by
        apply LipschitzWith.of_dist_le_mul
        intro left right
        simp only [edgeAffine, dist_add_right]
        rw [dist_smul₀]
        simp only [Real.norm_eq_abs,
          abs_of_pos etaConjReal_pos,
          coe_prefixRatio, pow_one]
        exact le_rfl
      have hcomp :=
        hedge.comp
          (inductionHypothesis tail)
      have hcoeff :
          prefixRatio (depth + 1) =
            prefixRatio 1 *
              prefixRatio depth := by
        apply NNReal.eq
        rw [coe_prefixRatio, NNReal.coe_mul,
          coe_prefixRatio, coe_prefixRatio]
        rw [pow_succ]
        ring
      rw [hcoeff]
      simpa only [backwardPrefixAffine] using hcomp

/-- A path of `n` common blocks contracts by `blockRatio ^ n`. -/
theorem AllowedBlockPath.lipschitzWith_branchMap
    {block : UniformInteriorBlock}
    {source : CAPWindowClass}
    (blocks : ℕ)
    (path : AllowedBlockPath block source blocks) :
    LipschitzWith (prefixRatio block.depth ^ blocks)
      (AllowedBlockPath.branchMap blocks path) := by
  induction blocks generalizing source with
  | zero =>
      have hid :=
        (LipschitzWith.id :
          LipschitzWith (1 : ℝ≥0)
            (id : CAPProjectionPlane → CAPProjectionPlane))
      rw [pow_zero]
      simpa only [AllowedBlockPath.branchMap] using hid
  | succ blocks inductionHypothesis =>
      rcases path with ⟨route, tail⟩
      have hcomp :=
        (lipschitzWith_backwardPrefixAffine route.1).comp
          (inductionHypothesis tail)
      have hcoeff :
          prefixRatio block.depth ^ (blocks + 1) =
            prefixRatio block.depth *
              prefixRatio block.depth ^ blocks := by
        rw [pow_succ]
        exact mul_comm _ _
      rw [hcoeff]
      simpa only [AllowedBlockPath.branchMap] using hcomp

theorem AllowedBlockPath.ediam_branchLocus_le
    {block : UniformInteriorBlock}
    {source : CAPWindowClass}
    {blocks : ℕ}
    (path : AllowedBlockPath block source blocks) :
    Metric.ediam path.branchLocus ≤
      (prefixRatio block.depth ^ blocks : ℝ≥0) *
        Metric.ediam
          (frontier
            (capInternalWindows
              (AllowedBlockPath.terminal blocks path) :
                Set CAPProjectionPlane)) := by
  exact
    (AllowedBlockPath.lipschitzWith_branchMap
      blocks path).ediam_image_le _

/-- At every depth, allowed path cylinders cover the source frontier. -/
theorem frontier_subset_allowedBlockPathCover
    (block : UniformInteriorBlock)
    (source : CAPWindowClass)
    (blocks : ℕ) :
    frontier
        (capInternalWindows source :
          Set CAPProjectionPlane) ⊆
      ⋃ path : AllowedBlockPath block source blocks,
        AllowedBlockPath.branchLocus path := by
  induction blocks generalizing source with
  | zero =>
      intro point hpoint
      rw [Set.mem_iUnion]
      refine ⟨PUnit.unit, ?_⟩
      exact ⟨point, hpoint, rfl⟩
  | succ blocks inductionHypothesis =>
      intro point hpoint
      obtain ⟨route, middle, hmiddleFrontier, hpointEq⟩ :=
        Set.mem_iUnion.mp
          (frontier_subset_allowedBlockFrontiers
            block source hpoint)
      obtain ⟨tail, endpoint, hendpoint, hmiddleEq⟩ :=
        Set.mem_iUnion.mp
          (inductionHypothesis
            (backwardPrefixTerminal route.1)
            hmiddleFrontier)
      rw [Set.mem_iUnion]
      refine ⟨⟨route, tail⟩, endpoint, hendpoint, ?_⟩
      change
        backwardPrefixAffine route.1
            (AllowedBlockPath.branchMap blocks tail endpoint) =
          point
      rw [hmiddleEq]
      exact hpointEq

/-! ## Uniform shrinking radii -/

def componentFrontierDiameter
    (target : CAPWindowClass) : ℝ≥0 :=
  (Metric.ediam
    (frontier
      (capInternalWindows target :
        Set CAPProjectionPlane))).toNNReal

theorem coe_componentFrontierDiameter
    (target : CAPWindowClass) :
    (componentFrontierDiameter target : ℝ≥0∞) =
      Metric.ediam
        (frontier
          (capInternalWindows target :
            Set CAPProjectionPlane)) := by
  exact ENNReal.coe_toNNReal
    (isCompact_componentFrontier target).isBounded.ediam_ne_top

def componentFrontierDiameterSum : ℝ≥0 :=
  ∑ target : CAPWindowClass,
    componentFrontierDiameter target

theorem componentFrontierDiameter_le_sum
    (target : CAPWindowClass) :
    componentFrontierDiameter target ≤
      componentFrontierDiameterSum := by
  unfold componentFrontierDiameterSum
  exact Finset.single_le_sum
    (fun _ _ => bot_le) (Finset.mem_univ target)

def frontierCoverRadius
    (block : UniformInteriorBlock)
    (blocks : ℕ) : ℝ≥0∞ :=
  ((prefixRatio block.depth ^ blocks *
    componentFrontierDiameterSum : ℝ≥0) : ℝ≥0∞)

theorem tendsto_frontierCoverRadius_zero
    (block : UniformInteriorBlock) :
    Tendsto (frontierCoverRadius block) atTop (nhds 0) := by
  change Tendsto
    (fun blocks =>
      ((prefixRatio block.depth ^ blocks *
        componentFrontierDiameterSum : ℝ≥0) : ℝ≥0∞))
    atTop (nhds 0)
  simpa only [zero_mul, ENNReal.coe_zero] using
    ENNReal.tendsto_coe.2
      ((NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
        (by
          change prefixRatio block.depth < 1
          rw [← NNReal.coe_lt_coe]
          rw [coe_prefixRatio]
          exact pow_lt_one₀ etaConjReal_pos.le etaConjReal_lt_one
            (Nat.ne_of_gt block.depth_pos))).mul_const
          componentFrontierDiameterSum)

theorem AllowedBlockPath.ediam_branchLocus_le_coverRadius
    {block : UniformInteriorBlock}
    {source : CAPWindowClass}
    {blocks : ℕ}
    (path : AllowedBlockPath block source blocks) :
    Metric.ediam path.branchLocus ≤
      frontierCoverRadius block blocks := by
  calc
    Metric.ediam path.branchLocus ≤
        (prefixRatio block.depth ^ blocks : ℝ≥0) *
          Metric.ediam
            (frontier
              (capInternalWindows
                (AllowedBlockPath.terminal blocks path) :
                  Set CAPProjectionPlane)) :=
      AllowedBlockPath.ediam_branchLocus_le path
    _ =
        ((prefixRatio block.depth ^ blocks *
          componentFrontierDiameter
            (AllowedBlockPath.terminal blocks path) : ℝ≥0) :
              ℝ≥0∞) := by
      rw [← coe_componentFrontierDiameter]
      norm_cast
    _ ≤
          ((prefixRatio block.depth ^ blocks *
          componentFrontierDiameterSum : ℝ≥0) : ℝ≥0∞) := by
      exact_mod_cast mul_le_mul_right
        (componentFrontierDiameter_le_sum
          (AllowedBlockPath.terminal blocks path))
          (prefixRatio block.depth ^ blocks)
    _ = frontierCoverRadius block blocks := rfl

/-! ## Finite weighted transfer and iteration -/

def boundaryBlockTransfer
    (block : UniformInteriorBlock)
    (exponent : ℝ)
    (mass : CAPWindowClass → ℝ≥0)
    (source : CAPWindowClass) : ℝ≥0 :=
  NNReal.rpow (prefixRatio block.depth) exponent *
    ∑ route : AllowedBlock block source,
      mass (backwardPrefixTerminal route.1)

theorem boundaryBlockTransfer_mono
    (block : UniformInteriorBlock)
    (exponent : ℝ)
    {left right : CAPWindowClass → ℝ≥0}
    (hle : ∀ state, left state ≤ right state)
    (source : CAPWindowClass) :
    boundaryBlockTransfer block exponent left source ≤
      boundaryBlockTransfer block exponent right source := by
  unfold boundaryBlockTransfer
  exact mul_le_mul_right
    (Finset.sum_le_sum fun
      (route : AllowedBlock block source) _ =>
        hle (backwardPrefixTerminal route.1)) _

theorem boundaryBlockTransfer_smul
    (block : UniformInteriorBlock)
    (exponent : ℝ)
    (scalar : ℝ≥0)
    (mass : CAPWindowClass → ℝ≥0)
    (source : CAPWindowClass) :
    boundaryBlockTransfer block exponent
        (fun state => scalar * mass state) source =
      scalar * boundaryBlockTransfer block exponent mass source := by
  unfold boundaryBlockTransfer
  rw [← Finset.mul_sum]
  ring

def boundaryBlockTransferIterate
    (block : UniformInteriorBlock)
    (exponent : ℝ) :
    ℕ →
      (CAPWindowClass → ℝ≥0) →
        CAPWindowClass → ℝ≥0
  | 0, mass => mass
  | blocks + 1, mass =>
      boundaryBlockTransfer block exponent
        (boundaryBlockTransferIterate block exponent blocks mass)

@[simp] theorem boundaryBlockTransferIterate_zero
    (block : UniformInteriorBlock)
    (exponent : ℝ)
    (mass : CAPWindowClass → ℝ≥0) :
    boundaryBlockTransferIterate block exponent 0 mass = mass := rfl

theorem boundaryBlockTransferIterate_succ
    (block : UniformInteriorBlock)
    (exponent : ℝ)
    (blocks : ℕ)
    (mass : CAPWindowClass → ℝ≥0) :
    boundaryBlockTransferIterate block exponent
        (blocks + 1) mass =
      boundaryBlockTransfer block exponent
        (boundaryBlockTransferIterate
          block exponent blocks mass) := rfl

theorem boundaryBlockTransferIterate_mono
    (block : UniformInteriorBlock)
    (exponent : ℝ)
    (blocks : ℕ)
    {left right : CAPWindowClass → ℝ≥0}
    (hle : ∀ state, left state ≤ right state)
    (source : CAPWindowClass) :
    boundaryBlockTransferIterate block exponent
        blocks left source ≤
      boundaryBlockTransferIterate block exponent
        blocks right source := by
  induction blocks generalizing source with
  | zero => exact hle source
  | succ blocks inductionHypothesis =>
      rw [boundaryBlockTransferIterate_succ,
        boundaryBlockTransferIterate_succ]
      exact boundaryBlockTransfer_mono block exponent
        (fun state => inductionHypothesis state) source

theorem boundaryBlockTransferIterate_smul
    (block : UniformInteriorBlock)
    (exponent : ℝ)
    (blocks : ℕ)
    (scalar : ℝ≥0)
    (mass : CAPWindowClass → ℝ≥0)
    (source : CAPWindowClass) :
    boundaryBlockTransferIterate block exponent blocks
        (fun state => scalar * mass state) source =
      scalar *
        boundaryBlockTransferIterate block exponent
          blocks mass source := by
  induction blocks generalizing source with
  | zero => rfl
  | succ blocks inductionHypothesis =>
      rw [boundaryBlockTransferIterate_succ]
      calc
        boundaryBlockTransfer block exponent
              (boundaryBlockTransferIterate block exponent blocks
                (fun state => scalar * mass state)) source =
            boundaryBlockTransfer block exponent
              (fun state => scalar *
                boundaryBlockTransferIterate block exponent blocks
                  mass state) source := by
          congr 1
          funext state
          exact inductionHypothesis state
        _ = scalar *
              boundaryBlockTransfer block exponent
                (boundaryBlockTransferIterate block exponent blocks mass)
                source :=
          boundaryBlockTransfer_smul block exponent scalar _ source
        _ = _ := rfl

theorem boundaryBlockTransfer_weight_eq
    (block : UniformInteriorBlock)
    (exponent : ℝ)
    (source : CAPWindowClass) :
    boundaryBlockTransfer block exponent
        renewalStateWeightNN source =
      allowedBlockTransferNN block exponent
        renewalStateWeightNN source := by
  have hrpow :
      ((NNReal.rpow (prefixRatio block.depth) exponent : ℝ≥0) : ℝ) =
        blockContraction block ^ exponent := by
    unfold NNReal.rpow
    change (prefixRatio block.depth : ℝ) ^ exponent =
      blockContraction block ^ exponent
    rw [coe_prefixRatio]
    unfold blockContraction
    rfl
  have hsum :
      ((∑ route : AllowedBlock block source,
          renewalStateWeightNN
            (backwardPrefixTerminal route.1) : ℝ≥0) : ℝ) =
        ∑ route : AllowedBlock block source,
          renewalStateWeight
            (backwardPrefixTerminal route.1) := by
    rw [NNReal.coe_sum]
    rfl
  apply NNReal.eq
  unfold boundaryBlockTransfer
  rw [NNReal.coe_mul, hrpow, hsum,
    coe_allowedBlockTransferNN_weight]
  unfold allowedBlockTransfer
  rfl

theorem StrictDimensionCertificate.iterate_weight_le
    {block : UniformInteriorBlock}
    (certificate : StrictDimensionCertificate block)
    (blocks : ℕ)
    (source : CAPWindowClass) :
    boundaryBlockTransferIterate block
        (certificate.exponent : ℝ) blocks
        renewalStateWeightNN source ≤
      certificate.decay ^ blocks *
        renewalStateWeightNN source := by
  induction blocks generalizing source with
  | zero => simp
  | succ blocks inductionHypothesis =>
      rw [boundaryBlockTransferIterate_succ]
      calc
        boundaryBlockTransfer block (certificate.exponent : ℝ)
              (boundaryBlockTransferIterate block
                (certificate.exponent : ℝ) blocks
                renewalStateWeightNN) source ≤
            boundaryBlockTransfer block (certificate.exponent : ℝ)
              (fun state => certificate.decay ^ blocks *
                renewalStateWeightNN state) source :=
          boundaryBlockTransfer_mono block _
            (fun state => inductionHypothesis state) source
        _ = certificate.decay ^ blocks *
              boundaryBlockTransfer block
                (certificate.exponent : ℝ)
                renewalStateWeightNN source :=
          boundaryBlockTransfer_smul block _ _ _ source
        _ = certificate.decay ^ blocks *
              allowedBlockTransferNN block
                (certificate.exponent : ℝ)
                renewalStateWeightNN source := by
          rw [boundaryBlockTransfer_weight_eq]
        _ ≤ certificate.decay ^ blocks *
              (certificate.decay * renewalStateWeightNN source) :=
          mul_le_mul_right
            (certificate.superharmonic source)
            (certificate.decay ^ blocks)
        _ = certificate.decay ^ (blocks + 1) *
              renewalStateWeightNN source := by
          rw [pow_succ]
          ac_rfl

theorem StrictDimensionCertificate.tendsto_majorant_zero
    {block : UniformInteriorBlock}
    (certificate : StrictDimensionCertificate block)
    (source : CAPWindowClass) :
    Tendsto
      (fun blocks => certificate.decay ^ blocks *
        renewalStateWeightNN source)
      atTop (nhds 0) := by
  simpa using
    (NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
      certificate.decay_lt_one).mul_const
        (renewalStateWeightNN source)

/-! ## Terminal costs and exact finite path sums -/

/-- The `s`-power of the finite terminal frontier diameter. -/
def StrictDimensionCertificate.terminalCost
    {block : UniformInteriorBlock}
    (certificate : StrictDimensionCertificate block)
    (state : CAPWindowClass) : ℝ≥0 :=
  NNReal.rpow (componentFrontierDiameter state)
    (certificate.exponent : ℝ)

/-- Exact Hausdorff cost of one finite allowed-block path. -/
def StrictDimensionCertificate.pathCost
    {block : UniformInteriorBlock}
    (certificate : StrictDimensionCertificate block)
    {source : CAPWindowClass} :
    (blocks : ℕ) →
      AllowedBlockPath block source blocks → ℝ≥0
  | 0, _ => StrictDimensionCertificate.terminalCost certificate source
  | blocks + 1, path =>
      NNReal.rpow (prefixRatio block.depth)
          (certificate.exponent : ℝ) *
        StrictDimensionCertificate.pathCost certificate blocks path.2

/-- Closed form for the cost of a finite allowed-block path. -/
theorem StrictDimensionCertificate.pathCost_eq
    {block : UniformInteriorBlock}
    (certificate : StrictDimensionCertificate block)
    {source : CAPWindowClass}
    (blocks : ℕ)
    (path : AllowedBlockPath block source blocks) :
    StrictDimensionCertificate.pathCost certificate blocks path =
      (NNReal.rpow (prefixRatio block.depth)
        (certificate.exponent : ℝ)) ^ blocks *
        StrictDimensionCertificate.terminalCost certificate
          (AllowedBlockPath.terminal blocks path) := by
  induction blocks generalizing source with
  | zero =>
      simp [StrictDimensionCertificate.pathCost,
        AllowedBlockPath.terminal]
  | succ blocks inductionHypothesis =>
      rcases path with ⟨route, tail⟩
      simp only [StrictDimensionCertificate.pathCost,
        AllowedBlockPath.terminal]
      rw [inductionHypothesis]
      rw [pow_succ]
      ac_rfl

/-- The `s`-power of a path-cylinder diameter is bounded by its path cost. -/
theorem StrictDimensionCertificate.ediam_branchLocus_rpow_le_pathCost
    {block : UniformInteriorBlock}
    (certificate : StrictDimensionCertificate block)
    {source : CAPWindowClass}
    {blocks : ℕ}
    (path : AllowedBlockPath block source blocks) :
    Metric.ediam path.branchLocus ^
        (certificate.exponent : ℝ) ≤
      (StrictDimensionCertificate.pathCost certificate blocks path : ℝ≥0∞) := by
  have hdiameter :
      Metric.ediam path.branchLocus ≤
        ((prefixRatio block.depth ^ blocks *
            componentFrontierDiameter
              (AllowedBlockPath.terminal blocks path) : ℝ≥0) :
              ℝ≥0∞) := by
    calc
      Metric.ediam path.branchLocus ≤
          (prefixRatio block.depth ^ blocks : ℝ≥0) *
            Metric.ediam
              (frontier
                (capInternalWindows
                  (AllowedBlockPath.terminal blocks path) :
                    Set CAPProjectionPlane)) :=
        AllowedBlockPath.ediam_branchLocus_le path
      _ =
          ((prefixRatio block.depth ^ blocks *
              componentFrontierDiameter
                (AllowedBlockPath.terminal blocks path) : ℝ≥0) :
                ℝ≥0∞) := by
        rw [← coe_componentFrontierDiameter]
        norm_cast
  calc
    Metric.ediam path.branchLocus ^
          (certificate.exponent : ℝ) ≤
        (((prefixRatio block.depth ^ blocks *
            componentFrontierDiameter
              (AllowedBlockPath.terminal blocks path) : ℝ≥0) :
              ℝ≥0∞) ^
          (certificate.exponent : ℝ)) :=
      ENNReal.rpow_le_rpow hdiameter
        certificate.exponent_pos.le
    _ =
        (((prefixRatio block.depth ^ blocks *
            componentFrontierDiameter
              (AllowedBlockPath.terminal blocks path) : ℝ≥0) ^
          (certificate.exponent : ℝ) : ℝ≥0) : ℝ≥0∞) := by
      exact
        (ENNReal.coe_rpow_of_nonneg _
          certificate.exponent_pos.le).symm
    _ =
        (((NNReal.rpow (prefixRatio block.depth)
              (certificate.exponent : ℝ)) ^ blocks *
            StrictDimensionCertificate.terminalCost certificate
              (AllowedBlockPath.terminal blocks path) : ℝ≥0) :
              ℝ≥0∞) := by
      congr 1
      unfold StrictDimensionCertificate.terminalCost
      change
        (prefixRatio block.depth ^ blocks *
            componentFrontierDiameter
              (AllowedBlockPath.terminal blocks path)) ^
              (certificate.exponent : ℝ) =
          (prefixRatio block.depth ^
              (certificate.exponent : ℝ)) ^ blocks *
            componentFrontierDiameter
              (AllowedBlockPath.terminal blocks path) ^
                (certificate.exponent : ℝ)
      rw [NNReal.mul_rpow]
      congr 1
      calc
        (prefixRatio block.depth ^ blocks) ^
              (certificate.exponent : ℝ) =
            prefixRatio block.depth ^
              ((blocks : ℝ) *
                (certificate.exponent : ℝ)) := by
          rw [NNReal.rpow_natCast_mul]
        _ =
            prefixRatio block.depth ^
              ((certificate.exponent : ℝ) *
                (blocks : ℝ)) := by
          rw [mul_comm]
        _ =
            (prefixRatio block.depth ^
              (certificate.exponent : ℝ)) ^ blocks := by
          rw [NNReal.rpow_mul_natCast]
    _ = (StrictDimensionCertificate.pathCost certificate blocks path : ℝ≥0∞) := by
      rw [StrictDimensionCertificate.pathCost_eq certificate blocks path]

/-- Summing path costs is exactly the iterated finite block transfer. -/
theorem StrictDimensionCertificate.sum_pathCost_eq_transferIterate
    {block : UniformInteriorBlock}
    (certificate : StrictDimensionCertificate block)
    (source : CAPWindowClass)
    (blocks : ℕ) :
    ∑ path : AllowedBlockPath block source blocks,
        StrictDimensionCertificate.pathCost certificate blocks path =
      boundaryBlockTransferIterate block
        (certificate.exponent : ℝ) blocks
        (StrictDimensionCertificate.terminalCost certificate) source := by
  induction blocks generalizing source with
  | zero =>
      change
        ∑ _path : PUnit,
            StrictDimensionCertificate.terminalCost certificate source =
          StrictDimensionCertificate.terminalCost certificate source
      rw [Fintype.sum_unique]
  | succ blocks inductionHypothesis =>
      simp only [AllowedBlockPath,
        StrictDimensionCertificate.pathCost,
        boundaryBlockTransferIterate_succ,
        boundaryBlockTransfer]
      simp_rw [Fintype.sum_sigma]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro route _
      rw [← inductionHypothesis
        (backwardPrefixTerminal route.1)]
      rw [Finset.mul_sum]

/-- Finite scale making the positive renewal weights dominate terminal costs. -/
def StrictDimensionCertificate.diameterScale
    {block : UniformInteriorBlock}
    (certificate : StrictDimensionCertificate block) : ℝ≥0 :=
  ∑ state : CAPWindowClass,
    StrictDimensionCertificate.terminalCost certificate state /
      renewalStateWeightNN state

theorem StrictDimensionCertificate.terminalCost_le_scaledWeight
    {block : UniformInteriorBlock}
    (certificate : StrictDimensionCertificate block)
    (state : CAPWindowClass) :
    StrictDimensionCertificate.terminalCost certificate state ≤
      StrictDimensionCertificate.diameterScale certificate *
        renewalStateWeightNN state := by
  have hratio :
      StrictDimensionCertificate.terminalCost certificate state /
          renewalStateWeightNN state ≤
        StrictDimensionCertificate.diameterScale certificate := by
    unfold StrictDimensionCertificate.diameterScale
    exact
      Finset.single_le_sum
        (fun candidate _ =>
          show 0 ≤
            StrictDimensionCertificate.terminalCost certificate candidate /
              renewalStateWeightNN candidate from bot_le)
        (Finset.mem_univ state)
  calc
    StrictDimensionCertificate.terminalCost certificate state =
        StrictDimensionCertificate.terminalCost certificate state /
            renewalStateWeightNN state *
          renewalStateWeightNN state := by
      rw [div_mul_cancel₀ _
        (ne_of_gt (renewalStateWeightNN_pos state))]
    _ ≤ StrictDimensionCertificate.diameterScale certificate *
          renewalStateWeightNN state :=
      mul_le_mul_left hratio (renewalStateWeightNN state)

/-- Total depth-`n` path cost has a geometrically decaying majorant. -/
theorem StrictDimensionCertificate.sum_pathCost_le_majorant
    {block : UniformInteriorBlock}
    (certificate : StrictDimensionCertificate block)
    (source : CAPWindowClass)
    (blocks : ℕ) :
    ∑ path : AllowedBlockPath block source blocks,
        StrictDimensionCertificate.pathCost certificate blocks path ≤
      StrictDimensionCertificate.diameterScale certificate *
        (certificate.decay ^ blocks *
          renewalStateWeightNN source) := by
  rw [StrictDimensionCertificate.sum_pathCost_eq_transferIterate
    certificate source blocks]
  calc
    boundaryBlockTransferIterate block
          (certificate.exponent : ℝ) blocks
          (StrictDimensionCertificate.terminalCost certificate) source ≤
        boundaryBlockTransferIterate block
          (certificate.exponent : ℝ) blocks
          (fun state =>
            StrictDimensionCertificate.diameterScale certificate *
            renewalStateWeightNN state) source :=
      boundaryBlockTransferIterate_mono block _ blocks
        (StrictDimensionCertificate.terminalCost_le_scaledWeight
          certificate) source
    _ = StrictDimensionCertificate.diameterScale certificate *
          boundaryBlockTransferIterate block
            (certificate.exponent : ℝ) blocks
            renewalStateWeightNN source :=
      boundaryBlockTransferIterate_smul block _ blocks
        (StrictDimensionCertificate.diameterScale certificate)
        renewalStateWeightNN source
    _ ≤ StrictDimensionCertificate.diameterScale certificate *
          (certificate.decay ^ blocks *
            renewalStateWeightNN source) :=
      mul_le_mul_right
        (StrictDimensionCertificate.iterate_weight_le
          certificate blocks source)
        (StrictDimensionCertificate.diameterScale certificate)

/-- The total `s`-cost of all finite path cylinders tends to zero. -/
theorem StrictDimensionCertificate.tendsto_pathCylinderCost_zero
    {block : UniformInteriorBlock}
    (certificate : StrictDimensionCertificate block)
    (source : CAPWindowClass) :
    Tendsto
      (fun blocks =>
        ∑ path : AllowedBlockPath block source blocks,
          Metric.ediam path.branchLocus ^
            (certificate.exponent : ℝ))
      atTop (nhds 0) := by
  have hmajorantNN :
      Tendsto
        (fun blocks =>
          StrictDimensionCertificate.diameterScale certificate *
          (certificate.decay ^ blocks *
            renewalStateWeightNN source))
        atTop (nhds 0) := by
    simpa only [mul_zero] using
      (StrictDimensionCertificate.tendsto_majorant_zero
        certificate source).const_mul
        (StrictDimensionCertificate.diameterScale certificate)
  have hmajorant :
      Tendsto
        (fun blocks =>
          ((StrictDimensionCertificate.diameterScale certificate *
            (certificate.decay ^ blocks *
              renewalStateWeightNN source) : ℝ≥0) : ℝ≥0∞))
        atTop (nhds 0) := by
    exact ENNReal.tendsto_coe.2 hmajorantNN
  refine
    tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds hmajorant
      (fun _ => bot_le) ?_
  intro blocks
  calc
    (∑ path : AllowedBlockPath block source blocks,
        Metric.ediam path.branchLocus ^
          (certificate.exponent : ℝ)) ≤
        ∑ path : AllowedBlockPath block source blocks,
          (StrictDimensionCertificate.pathCost certificate
            blocks path : ℝ≥0∞) :=
      Finset.sum_le_sum
        (fun path _ =>
          StrictDimensionCertificate.ediam_branchLocus_rpow_le_pathCost
            certificate path)
    _ =
        ((∑ path : AllowedBlockPath block source blocks,
            StrictDimensionCertificate.pathCost certificate
              blocks path : ℝ≥0) : ℝ≥0∞) := by
      rw [ENNReal.ofNNReal_finsetSum]
    _ ≤
        ((StrictDimensionCertificate.diameterScale certificate *
          (certificate.decay ^ blocks *
            renewalStateWeightNN source) : ℝ≥0) : ℝ≥0∞) := by
      exact_mod_cast
        StrictDimensionCertificate.sum_pathCost_le_majorant
          certificate source blocks

/-! ## Hausdorff measure and component dimension -/

/-- The allowed path covers have zero Hausdorff measure at the certificate exponent. -/
theorem hausdorffMeasure_componentFrontier_eq_zero
    {block : UniformInteriorBlock}
    (certificate : StrictDimensionCertificate block)
    (source : CAPWindowClass) :
    Measure.hausdorffMeasure
        (certificate.exponent : ℝ)
        (frontier
          (capInternalWindows source :
            Set CAPProjectionPlane)) = 0 := by
  apply le_zero_iff.mp
  calc
    Measure.hausdorffMeasure
          (certificate.exponent : ℝ)
          (frontier
            (capInternalWindows source :
              Set CAPProjectionPlane)) ≤
        liminf
          (fun blocks =>
            ∑ path : AllowedBlockPath block source blocks,
              Metric.ediam path.branchLocus ^
                (certificate.exponent : ℝ))
          atTop := by
      exact
        Measure.hausdorffMeasure_le_liminf_sum
          (X := CAPProjectionPlane)
          (β := ℕ)
          (ι := fun blocks =>
            AllowedBlockPath block source blocks)
          (l := atTop)
          (certificate.exponent : ℝ)
          (frontier
            (capInternalWindows source :
              Set CAPProjectionPlane))
          (frontierCoverRadius block)
          (tendsto_frontierCoverRadius_zero block)
          (fun (_blocks : ℕ) path => path.branchLocus)
          (Eventually.of_forall
            (fun _blocks path =>
              AllowedBlockPath.ediam_branchLocus_le_coverRadius path))
          (Eventually.of_forall
            (fun blocks =>
              frontier_subset_allowedBlockPathCover
                block source blocks))
    _ = 0 :=
      (StrictDimensionCertificate.tendsto_pathCylinderCost_zero
        certificate source).liminf_eq

/-- Every component frontier has dimension at most the strict certificate exponent. -/
theorem dimH_componentFrontier_le_certificate
    {block : UniformInteriorBlock}
    (certificate : StrictDimensionCertificate block)
    (source : CAPWindowClass) :
    dimH
        (frontier
          (capInternalWindows source :
            Set CAPProjectionPlane)) ≤
      (certificate.exponent : ℝ≥0∞) := by
  apply dimH_le_of_hausdorffMeasure_ne_top
  rw [hausdorffMeasure_componentFrontier_eq_zero
    certificate source]
  exact ENNReal.zero_ne_top

/-- Every oriented CAP component frontier has Hausdorff dimension strictly below two. -/
theorem dimH_componentFrontier_lt_two
    {block : UniformInteriorBlock}
    (certificate : StrictDimensionCertificate block)
    (source : CAPWindowClass) :
    dimH
        (frontier
          (capInternalWindows source :
            Set CAPProjectionPlane)) <
      (2 : ℝ≥0∞) := by
  exact
    (dimH_componentFrontier_le_certificate
      certificate source).trans_lt
      (by exact_mod_cast certificate.exponent_lt_two)

/-- Strict dimension gives componentwise planar Lebesgue nullity. -/
theorem volume_componentFrontier_eq_zero_of_certificate
    {block : UniformInteriorBlock}
    (certificate : StrictDimensionCertificate block)
    (source : CAPWindowClass) :
    volume
        (frontier
          (capInternalWindows source :
            Set CAPProjectionPlane)) = 0 := by
  rw [← hausdorffMeasure_prod_real]
  exact
    hausdorffMeasure_of_dimH_lt
      (X := CAPProjectionPlane)
      (d := (2 : ℝ≥0))
      (dimH_componentFrontier_lt_two certificate source)

/-- One nonempty component interior supplies the strict dimension theorem for all components. -/
theorem exists_componentFrontier_strictDimensionCertificate
    (seed : CAPWindowClass)
    (hseed :
      (interior
        (capInternalWindows seed :
          Set CAPProjectionPlane)).Nonempty) :
    ∃ (block : UniformInteriorBlock)
      (certificate : StrictDimensionCertificate block),
      ∀ source : CAPWindowClass,
        dimH
            (frontier
              (capInternalWindows source :
                Set CAPProjectionPlane)) ≤
          (certificate.exponent : ℝ≥0∞) ∧
        (certificate.exponent : ℝ≥0∞) < 2 := by
  obtain ⟨block⟩ := exists_uniformInteriorBlock seed hseed
  obtain ⟨certificate⟩ :=
    exists_strictDimensionCertificate block
  exact ⟨block, certificate, fun source =>
    ⟨dimH_componentFrontier_le_certificate
      certificate source,
      by exact_mod_cast certificate.exponent_lt_two⟩⟩

/-! ## Total-window consequences -/

/-- The boundary of the finite total window lies in the union of component boundaries. -/
theorem frontier_capTotalInternalWindow_subset_componentFrontiers :
    frontier
        (capTotalInternalWindow :
          Set CAPProjectionPlane) ⊆
      ⋃ source : CAPWindowClass,
        frontier
          (capInternalWindows source :
            Set CAPProjectionPlane) := by
  intro point hpoint
  have htotalMembership :
      point ∈
        (capTotalInternalWindow :
          Set CAPProjectionPlane) := by
    rw [← isClosed_capTotalInternalWindow.closure_eq]
    exact hpoint.1
  rw [mem_capTotalInternalWindow_iff] at htotalMembership
  obtain ⟨source, hsource⟩ := htotalMembership
  rw [Set.mem_iUnion]
  refine ⟨source, ?_⟩
  constructor
  · exact subset_closure hsource
  · intro hinterior
    exact hpoint.2
      (interior_mono
        (capInternalWindows_subset_total source)
        hinterior)

/-- The total compact-window boundary has dimension at most the common exponent. -/
theorem dimH_totalWindowFrontier_le_certificate
    {block : UniformInteriorBlock}
    (certificate : StrictDimensionCertificate block) :
    dimH
        (frontier
          (capTotalInternalWindow :
            Set CAPProjectionPlane)) ≤
      (certificate.exponent : ℝ≥0∞) := by
  calc
    dimH
          (frontier
            (capTotalInternalWindow :
              Set CAPProjectionPlane)) ≤
        dimH
          (⋃ source : CAPWindowClass,
            frontier
              (capInternalWindows source :
                Set CAPProjectionPlane)) :=
      dimH_mono
        frontier_capTotalInternalWindow_subset_componentFrontiers
    _ =
        ⨆ source : CAPWindowClass,
          dimH
            (frontier
              (capInternalWindows source :
                Set CAPProjectionPlane)) := by
      rw [dimH_iUnion]
    _ ≤ (certificate.exponent : ℝ≥0∞) :=
      iSup_le
        (fun source =>
          dimH_componentFrontier_le_certificate
            certificate source)

/-- The full finite CAP total-window boundary has Hausdorff dimension below two. -/
theorem dimH_totalWindowFrontier_lt_two
    {block : UniformInteriorBlock}
    (certificate : StrictDimensionCertificate block) :
    dimH
        (frontier
          (capTotalInternalWindow :
            Set CAPProjectionPlane)) <
      (2 : ℝ≥0∞) := by
  exact
    (dimH_totalWindowFrontier_le_certificate certificate).trans_lt
      (by exact_mod_cast certificate.exponent_lt_two)

/-- The total compact-window boundary has zero planar Lebesgue measure. -/
theorem volume_totalWindowFrontier_eq_zero_of_certificate
    {block : UniformInteriorBlock}
    (certificate : StrictDimensionCertificate block) :
    volume
        (frontier
          (capTotalInternalWindow :
            Set CAPProjectionPlane)) = 0 := by
  rw [← hausdorffMeasure_prod_real]
  exact
    hausdorffMeasure_of_dimH_lt
      (X := CAPProjectionPlane)
      (d := (2 : ℝ≥0))
      (dimH_totalWindowFrontier_lt_two certificate)

/-- One seed interior propagates the total-window strict dimension theorem. -/
theorem dimH_totalWindowFrontier_lt_two_of_seed
    (seed : CAPWindowClass)
    (hseed :
      (interior
        (capInternalWindows seed :
          Set CAPProjectionPlane)).Nonempty) :
    dimH
        (frontier
          (capTotalInternalWindow :
            Set CAPProjectionPlane)) <
      (2 : ℝ≥0∞) := by
  obtain ⟨block⟩ := exists_uniformInteriorBlock seed hseed
  obtain ⟨certificate⟩ :=
    exists_strictDimensionCertificate block
  exact dimH_totalWindowFrontier_lt_two certificate

/-- Seed interior also gives total-window planar boundary nullity. -/
theorem volume_totalWindowFrontier_eq_zero_of_seed
    (seed : CAPWindowClass)
    (hseed :
      (interior
        (capInternalWindows seed :
          Set CAPProjectionPlane)).Nonempty) :
    volume
        (frontier
          (capTotalInternalWindow :
            Set CAPProjectionPlane)) = 0 := by
  rw [← hausdorffMeasure_prod_real]
  exact
    hausdorffMeasure_of_dimH_lt
      (X := CAPProjectionPlane)
      (d := (2 : ℝ≥0))
      (dimH_totalWindowFrontier_lt_two_of_seed seed hseed)

end
end CAPWindowBoundaryHausdorff
end HatHull
end EEPRH
