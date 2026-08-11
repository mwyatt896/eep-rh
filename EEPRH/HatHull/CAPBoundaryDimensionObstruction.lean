import EEPRH.HatHull.CAPWindowVolumeEquations

/-!
# Obstruction to a dimension certificate on the unpruned CAP contact carrier

The finite carrier in `CAPFiniteContactAutomaton` contains every productive
geometric overlap, including the trivial zero-shift self-overlap of each of
the twenty-four window components.  Those diagonal states carry a copy of
the complete CAP occurrence graph: using the same incoming edge on the left
and right gives a productive diagonal descent arrow.

That subsystem already has expansion factor `η₊²`.  Since every branch
contracts internally by `η₋ = η₊⁻¹`, its weighted transfer has factor

`η₋^s η₊² > 1`

for every `s < 2`.  Consequently the current unpruned carrier cannot support a
`BoundaryDimensionCertificate`.

This theorem does not use or refute `ProductiveBranchClosure`.  It identifies
the exact modelling issue: full self-overlap loci are two-dimensional window
pieces, not boundary contacts.  A strict dimension certificate can exist
only after the automaton is restricted to a proper off-diagonal or
boundary-labelled carrier.
-/

namespace EEPRH
namespace HatHull
namespace CAPBoundaryDimensionObstruction

open scoped BigOperators NNReal
open Set
open MetaTile
open CAPInternalWindowIFS
open CAPWindowContactScaffold
open CAPGeometricContactBound
open CAPFiniteContactAutomaton
open CAPBoundaryDimensionCertificate
open CAPWindowVolumeEquations
open AnalyticEEP
open AnalyticEEP.NativeHatFrequencyModule

noncomputable section

/-! ## The diagonal contact subsystem -/

/-- Zero-shift self-contact of one oriented CAP window component. -/
def diagonalContactState
    (target : CAPWindowClass) :
    CAPWindowContactState where
  left := target
  right := target
  shift := 0

/-- Every diagonal contact is a genuine abstract window overlap. -/
theorem diagonalContactState_genuine
    (target : CAPWindowClass) :
    GenuineWindowOverlap
      (diagonalContactState target) := by
  obtain ⟨point, hpoint⟩ :=
    (capInternalWindows target).nonempty
  exact
    ⟨point, hpoint, point, hpoint, by
      simp [diagonalContactState]⟩

/-- Every diagonal contact also lies in the conservative physical envelope. -/
theorem diagonalContactState_geometric
    (target : CAPWindowClass) :
    GeometricContact
      (diagonalContactState target) := by
  refine ⟨0, ?_, ?_⟩
  · simp [placedClassSupportEnvelope, diagonalContactState,
      Metric.mem_closedBall,
      capPolygonalEnvelopeRadius_nonnegative]
  · simp [placedClassSupportEnvelope,
      Metric.mem_closedBall,
      capPolygonalEnvelopeRadius_nonnegative]

/-- The corresponding vertex of the present productive carrier. -/
def productiveDiagonalState
    (target : CAPWindowClass) :
    ProductiveContactState :=
  ⟨diagonalContactState target,
    diagonalContactState_genuine target,
    diagonalContactState_geometric target⟩

/--
Using the same occurrence edge on both sides descends one diagonal state to
the diagonal state of the source component.
-/
def diagonalProductiveEdge
    {target : CAPWindowClass}
    (edge : IncomingEdge target) :
    ProductiveContactEdge
      (productiveDiagonalState target)
      (productiveDiagonalState
        (edgeSource edge.1)) where
  leftEdge := edge
  rightEdge := edge
  target_eq := by
    simp [productiveDiagonalState,
      diagonalContactState, descendContact,
      descendShift]

/-- Distinct occurrence edges give distinct diagonal productive arrows. -/
theorem diagonalProductiveEdge_injective
    {target : CAPWindowClass} :
    Function.Injective
      (fun edge : IncomingEdge target =>
        (⟨productiveDiagonalState
              (edgeSource edge.1),
            diagonalProductiveEdge edge⟩ :
          Σ next : ProductiveContactState,
            ProductiveContactEdge
              (productiveDiagonalState target)
              next)) := by
  intro left right hequality
  exact
    congrArg
      (fun arrow =>
        arrow.2.leftEdge)
      hequality

/-! ## Transfer lower bound from the diagonal subsystem -/

/-- Outgoing productive arrows from one fixed source vertex. -/
abbrev OutgoingProductiveEdge
    (source : ProductiveContactState) :=
  Σ target : ProductiveContactState,
    ProductiveContactEdge source target

/--
The full productive transfer dominates the sum over same-edge diagonal
arrows.  No branch-closure premise enters this finite inequality.
-/
theorem diagonal_boundaryTransfer_lower
    (exponent : ℝ)
    (mass : ProductiveContactState → ℝ≥0)
    (target : CAPWindowClass) :
    NNReal.rpow capBoundaryBranchRatio exponent *
        ∑ edge : IncomingEdge target,
          mass
            (productiveDiagonalState
              (edgeSource edge.1)) ≤
      boundaryTransfer exponent mass
        (productiveDiagonalState target) := by
  classical
  let embed :
      IncomingEdge target →
        OutgoingProductiveEdge
          (productiveDiagonalState target) :=
    fun edge =>
      ⟨productiveDiagonalState
          (edgeSource edge.1),
        diagonalProductiveEdge edge⟩
  have hinjective : Function.Injective embed := by
    exact diagonalProductiveEdge_injective
  let selected :
      Finset
        (OutgoingProductiveEdge
          (productiveDiagonalState target)) :=
    Finset.univ.image embed
  have hselected :
      ∑ edge : IncomingEdge target,
          NNReal.rpow capBoundaryBranchRatio exponent *
            mass
              (productiveDiagonalState
                (edgeSource edge.1)) =
        ∑ arrow ∈ selected,
          NNReal.rpow capBoundaryBranchRatio exponent *
            mass arrow.1 := by
    dsimp [selected]
    symm
    apply Finset.sum_image
    intro left _ right _ hequality
    exact hinjective hequality
  calc
    NNReal.rpow capBoundaryBranchRatio exponent *
          ∑ edge : IncomingEdge target,
            mass
              (productiveDiagonalState
                (edgeSource edge.1)) =
        ∑ edge : IncomingEdge target,
          NNReal.rpow capBoundaryBranchRatio exponent *
            mass
              (productiveDiagonalState
                (edgeSource edge.1)) := by
      rw [Finset.mul_sum]
    _ =
        ∑ arrow ∈ selected,
          NNReal.rpow capBoundaryBranchRatio exponent *
            mass arrow.1 :=
      hselected
    _ ≤
        ∑ arrow :
            OutgoingProductiveEdge
              (productiveDiagonalState target),
          NNReal.rpow capBoundaryBranchRatio exponent *
            mass arrow.1 := by
      exact
        Finset.sum_le_sum_of_subset
          (Finset.subset_univ selected)
    _ =
        boundaryTransfer exponent mass
          (productiveDiagonalState target) := by
      rw [Fintype.sum_sigma]
      rfl

/-! ## Exact Perron--Frobenius aggregation -/

/-- Positive right PF weight, packaged as a nonnegative real. -/
def pfWeightNNReal
    (kind : MetaTile) : ℝ≥0 :=
  ⟨AnalyticEEP.pfWeight kind,
    (AnalyticEEP.pfWeight_pos kind).le⟩

/-- CAP area inflation, packaged as a nonnegative real. -/
def capAreaScaleNNReal : ℝ≥0 :=
  ⟨etaReal ^ 2, sq_nonneg etaReal⟩

/--
Adjoint PF identity for the explicit four-state transpose-incidence action.
-/
theorem sum_pfWeight_incidenceMassAction
    (mass : MetaTile → ℝ≥0) :
    (∑ child : MetaTile,
        pfWeightNNReal child *
          incidenceMassAction mass child) =
      capAreaScaleNNReal *
        ∑ parent : MetaTile,
          pfWeightNNReal parent * mass parent := by
  rw [
    CAPWindowVolumeEquations.sum_metaTile
      (fun child =>
        pfWeightNNReal child *
          incidenceMassAction mass child),
    CAPWindowVolumeEquations.sum_metaTile
      (fun parent =>
        pfWeightNNReal parent * mass parent)]
  rw [NNReal.eq_iff]
  simp only [NNReal.coe_add, NNReal.coe_mul]
  simp [pfWeightNNReal, capAreaScaleNNReal,
    incidenceMassAction, AnalyticEEP.pfWeight,
    nsmul_eq_mul]
  change
    1 *
          (3 * (mass H : ℝ) + (mass T : ℝ) +
            2 * (mass P : ℝ) + 2 * (mass F : ℝ)) +
        (8 - 3 * etaReal) * (mass H : ℝ) +
        (2 * etaReal - 14 / 3) *
          (3 * (mass H : ℝ) + (mass P : ℝ) +
            (mass F : ℝ)) +
        (2 / 3) *
          (3 * (mass H : ℝ) + 2 * (mass P : ℝ) +
            3 * (mass F : ℝ)) =
      etaReal ^ 2 *
        (1 * (mass H : ℝ) +
          (8 - 3 * etaReal) * (mass T : ℝ) +
          (2 * etaReal - 14 / 3) * (mass P : ℝ) +
          (2 / 3) * (mass F : ℝ))
  linear_combination
    (-(mass H : ℝ) +
        (3 * etaReal + 1) * (mass T : ℝ) -
        (2 * etaReal + 4 / 3) * (mass P : ℝ) -
        (2 / 3) * (mass F : ℝ)) *
      etaReal_relation

/-- The contracting and expanding CAP roots give reciprocal area scales. -/
theorem capBoundaryBranchRatio_sq_mul_areaScale :
    capBoundaryBranchRatio ^ (2 : ℕ) *
        capAreaScaleNNReal =
      1 := by
  rw [NNReal.eq_iff]
  change
    etaConjReal ^ 2 * etaReal ^ 2 = 1
  calc
    etaConjReal ^ 2 * etaReal ^ 2 =
        (etaConjReal * etaReal) ^ 2 := by
      ring
    _ = 1 := by
      rw [mul_comm, etaReal_mul_etaConjReal]
      norm_num

/-! ## No strict certificate below ambient dimension -/

/-- Diagonal restriction of a putative certificate weight. -/
def certificateDiagonalMass
    (certificate : BoundaryDimensionCertificate)
    (target : CAPWindowClass) : ℝ≥0 :=
  certificate.weight
    (productiveDiagonalState target)

/-- Six-orientation aggregate of the diagonal certificate mass. -/
def certificateDiagonalKindMass
    (certificate : BoundaryDimensionCertificate)
    (kind : MetaTile) : ℝ≥0 :=
  kindMass (certificateDiagonalMass certificate) kind

/-- PF-weighted total diagonal mass. -/
def certificateDiagonalPFMass
    (certificate : BoundaryDimensionCertificate) :
    ℝ≥0 :=
  ∑ kind : MetaTile,
    pfWeightNNReal kind *
      certificateDiagonalKindMass certificate kind

/-- Every kind has strictly positive diagonal certificate mass. -/
theorem certificateDiagonalKindMass_pos
    (certificate : BoundaryDimensionCertificate)
    (kind : MetaTile) :
    0 <
      certificateDiagonalKindMass certificate kind := by
  unfold certificateDiagonalKindMass kindMass
  apply Finset.sum_pos'
  · intro orientation _
    exact bot_le
  · refine
      ⟨(0 : Fin 6), Finset.mem_univ _, ?_⟩
    exact
      certificate.weight_pos
        (productiveDiagonalState (kind, 0))

/-- The PF-weighted diagonal mass is strictly positive. -/
theorem certificateDiagonalPFMass_pos
    (certificate : BoundaryDimensionCertificate) :
    0 < certificateDiagonalPFMass certificate := by
  unfold certificateDiagonalPFMass
  apply Finset.sum_pos'
  · intro kind _
    exact bot_le
  · refine ⟨H, Finset.mem_univ _, ?_⟩
    exact
      mul_pos
        (AnalyticEEP.pfWeight_pos H)
        (certificateDiagonalKindMass_pos
          certificate H)

/--
The superharmonic inequality, restricted to diagonal arrows and summed over
all six orientations of one metatile kind.
-/
theorem certificate_diagonal_kind_inequality
    (certificate : BoundaryDimensionCertificate)
    (child : MetaTile) :
    NNReal.rpow capBoundaryBranchRatio
          (certificate.exponent : ℝ) *
        incidenceMassAction
          (certificateDiagonalKindMass certificate)
          child ≤
      certificate.decay *
        certificateDiagonalKindMass certificate child := by
  have hpointwise :
      ∀ orientation : Fin 6,
        NNReal.rpow capBoundaryBranchRatio
              (certificate.exponent : ℝ) *
            ∑ edge : IncomingEdge (child, orientation),
              certificateDiagonalMass certificate
                (edgeSource edge.1) ≤
          certificate.decay *
            certificateDiagonalMass certificate
              (child, orientation) := by
    intro orientation
    exact
      (diagonal_boundaryTransfer_lower
        (certificate.exponent : ℝ)
        certificate.weight
        (child, orientation)).trans
          (certificate.superharmonic
            (productiveDiagonalState
              (child, orientation)))
  calc
    NNReal.rpow capBoundaryBranchRatio
          (certificate.exponent : ℝ) *
        incidenceMassAction
          (certificateDiagonalKindMass certificate)
          child =
      NNReal.rpow capBoundaryBranchRatio
          (certificate.exponent : ℝ) *
        ∑ orientation : Fin 6,
          ∑ edge : IncomingEdge (child, orientation),
            certificateDiagonalMass certificate
              (edgeSource edge.1) := by
      congr 1
      change
        incidenceMassAction
            (kindMass
              (certificateDiagonalMass certificate))
            child =
          ∑ orientation : Fin 6,
            ∑ edge :
                IncomingEdge (child, orientation),
              certificateDiagonalMass certificate
                (edgeSource edge.1)
      exact
        (sum_incoming_source_mass_eq_incidenceMassAction
          (certificateDiagonalMass certificate)
          child).symm
    _ =
        ∑ orientation : Fin 6,
          NNReal.rpow capBoundaryBranchRatio
              (certificate.exponent : ℝ) *
            ∑ edge : IncomingEdge (child, orientation),
              certificateDiagonalMass certificate
                (edgeSource edge.1) := by
      rw [Finset.mul_sum]
    _ ≤
        ∑ orientation : Fin 6,
          certificate.decay *
            certificateDiagonalMass certificate
              (child, orientation) := by
      exact
        Finset.sum_le_sum
          (fun orientation _ =>
            hpointwise orientation)
    _ =
        certificate.decay *
          certificateDiagonalKindMass certificate child := by
      unfold certificateDiagonalKindMass kindMass
      rw [Finset.mul_sum]

/--
PF aggregation forces the diagonal subsystem's factor
`η₋^s η₊²` to be no larger than the certificate decay.
-/
theorem certificate_diagonal_factor_le_decay
    (certificate : BoundaryDimensionCertificate) :
    NNReal.rpow capBoundaryBranchRatio
          (certificate.exponent : ℝ) *
        capAreaScaleNNReal ≤
      certificate.decay := by
  let mass : MetaTile → ℝ≥0 :=
    certificateDiagonalKindMass certificate
  let total : ℝ≥0 :=
    certificateDiagonalPFMass certificate
  have hweighted :
      NNReal.rpow capBoundaryBranchRatio
            (certificate.exponent : ℝ) *
          (∑ child : MetaTile,
            pfWeightNNReal child *
              incidenceMassAction mass child) ≤
        certificate.decay *
          (∑ child : MetaTile,
            pfWeightNNReal child * mass child) := by
    calc
      NNReal.rpow capBoundaryBranchRatio
            (certificate.exponent : ℝ) *
          (∑ child : MetaTile,
            pfWeightNNReal child *
              incidenceMassAction mass child) =
        ∑ child : MetaTile,
          pfWeightNNReal child *
            (NNReal.rpow capBoundaryBranchRatio
                (certificate.exponent : ℝ) *
              incidenceMassAction mass child) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro child _
          ring
      _ ≤
        ∑ child : MetaTile,
          pfWeightNNReal child *
            (certificate.decay * mass child) := by
        apply Finset.sum_le_sum
        intro child _
        have hscaled :=
          mul_le_mul_left
            (certificate_diagonal_kind_inequality
              certificate child)
            (pfWeightNNReal child)
        simpa [mass, mul_comm, mul_left_comm,
          mul_assoc] using hscaled
      _ =
        certificate.decay *
          (∑ child : MetaTile,
            pfWeightNNReal child * mass child) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro child _
        ring
  have htotal_pos : 0 < total := by
    exact certificateDiagonalPFMass_pos certificate
  have hfactor_total :
      (NNReal.rpow capBoundaryBranchRatio
            (certificate.exponent : ℝ) *
          capAreaScaleNNReal) *
        total ≤
      certificate.decay * total := by
    dsimp [total, mass] at hweighted ⊢
    calc
      (NNReal.rpow capBoundaryBranchRatio
              (certificate.exponent : ℝ) *
            capAreaScaleNNReal) *
          certificateDiagonalPFMass certificate =
        NNReal.rpow capBoundaryBranchRatio
              (certificate.exponent : ℝ) *
            (capAreaScaleNNReal *
              certificateDiagonalPFMass certificate) := by
          ring
      _ =
        NNReal.rpow capBoundaryBranchRatio
              (certificate.exponent : ℝ) *
            (∑ child : MetaTile,
              pfWeightNNReal child *
                incidenceMassAction
                  (certificateDiagonalKindMass certificate)
                  child) := by
          unfold certificateDiagonalPFMass
          rw [sum_pfWeight_incidenceMassAction]
      _ ≤
        certificate.decay *
          (∑ child : MetaTile,
            pfWeightNNReal child *
              certificateDiagonalKindMass certificate child) :=
        hweighted
      _ =
        certificate.decay *
          certificateDiagonalPFMass certificate := by
        unfold certificateDiagonalPFMass
        congr 1
  exact
    le_of_mul_le_mul_right
      hfactor_total htotal_pos

/--
At every exponent strictly below two, the diagonal subsystem expands rather
than contracts.
-/
theorem one_lt_diagonal_factor
    (exponent : ℝ≥0)
    (hexponent_lt_two : exponent < 2) :
    1 <
      NNReal.rpow capBoundaryBranchRatio
          (exponent : ℝ) *
        capAreaScaleNNReal := by
  have hrpow :
      capBoundaryBranchRatio ^ (2 : ℝ) <
        NNReal.rpow capBoundaryBranchRatio
          (exponent : ℝ) := by
    exact
      NNReal.rpow_lt_rpow_of_exponent_gt
        capBoundaryBranchRatio_pos
        capBoundaryBranchRatio_lt_one
        (by exact_mod_cast hexponent_lt_two)
  have hscaled :
      capBoundaryBranchRatio ^ (2 : ℝ) *
          capAreaScaleNNReal <
        NNReal.rpow capBoundaryBranchRatio
            (exponent : ℝ) *
          capAreaScaleNNReal := by
    exact
      mul_lt_mul_of_pos_right hrpow
        (by
          exact
            pow_pos etaReal_pos 2)
  have hpow :
      capBoundaryBranchRatio ^ (2 : ℝ) =
        capBoundaryBranchRatio ^ (2 : ℕ) := by
    norm_num
  rw [hpow,
    capBoundaryBranchRatio_sq_mul_areaScale] at hscaled
  exact hscaled

/--
The present productive-contact carrier admits no boundary-dimension
certificate.  The contradiction is entirely finite and does not assume
`ProductiveBranchClosure`.
-/
theorem not_nonempty_boundaryDimensionCertificate :
    ¬ Nonempty BoundaryDimensionCertificate := by
  rintro ⟨certificate⟩
  have hone :
      1 <
        NNReal.rpow capBoundaryBranchRatio
            (certificate.exponent : ℝ) *
          capAreaScaleNNReal :=
    one_lt_diagonal_factor
      certificate.exponent
      certificate.exponent_lt_two
  have hdecay :
      NNReal.rpow capBoundaryBranchRatio
            (certificate.exponent : ℝ) *
          capAreaScaleNNReal <
        1 :=
    (certificate_diagonal_factor_le_decay
      certificate).trans_lt
        certificate.decay_lt_one
  exact (not_lt_of_ge hone.le) hdecay

end
end CAPBoundaryDimensionObstruction
end HatHull
end EEPRH
