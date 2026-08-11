import EEPRH.HatHull.CAPWindowCodeSpace
import EEPRH.HatHull.CAPMinkowskiTopologicalLattice

/-!
# Exact CAP window contacts and overlap descent

This file starts the contact reduction for the graph-directed CAP internal
windows.  A contact state remembers two oriented window colours together with
the **full rank-four CAP coefficient** translating the right window to the
left window.  Keeping the coefficient, rather than only its dense internal
projection, is essential: finiteness can only follow after bounding both the
physical and internal Minkowski coordinates.

For incoming edges `e` and `f`, the exact child-overlap recurrence is

`z' = η⁻¹ (z + d_f - d_e)`.

The proof below derives this identity directly from the fixed-window equation.
No floating-point geometry or precomputed contact table is used.
-/

namespace EEPRH
namespace HatHull
namespace CAPWindowContactScaffold

open Set
open CAPReturnFourierModule
open CAPMinkowskiTorus
open CAPMinkowskiTopologicalLattice
open CAPCutAndProjectDensity
open CAPSourceDisplacementTable
open CAPInternalHierarchyPhase
open CAPInternalWindowIFS
open CAPInternalWindowCoding
open AnalyticEEP
open AnalyticEEP.NativeHatFrequencyModule

noncomputable section

/-! ## Typed exact contact states -/

/--
The exact coefficient translation carried by an oriented substitution edge.
Its internal projection is the affine translation used by the window IFS;
its physical projection remains available for the joint Minkowski bound.
-/
def edgeCoefficientTranslation
    (edge : CAPWindowEdge) : CAPCoeff :=
  capXi ^ edge.1.2.1 *
    sourceChildDisplacementCoefficient edge.1.1 edge.2

@[simp] theorem capInternalProjection_edgeCoefficientTranslation
    (edge : CAPWindowEdge) :
    capInternalProjection (edgeCoefficientTranslation edge) =
      edgeInternalTranslation edge := by
  rfl

/--
A typed CAP window contact.  `shift` is not merely an internal vector: it is
the integral rank-four CAP coefficient whose two Minkowski projections are
the physical and internal translations.
-/
structure CAPWindowContactState where
  left : CAPWindowClass
  right : CAPWindowClass
  shift : CAPCoeff
  deriving DecidableEq

/--
The contact convention is

`leftPoint = rightPoint + shift⋆`.

With this sign convention, pulling the two points back through incoming edges
gives exactly `η⁻¹ (shift + d_f - d_e)`.
-/
def GenuineWindowOverlap
    (state : CAPWindowContactState) : Prop :=
  ∃ leftPoint ∈ capInternalWindows state.left,
    ∃ rightPoint ∈ capInternalWindows state.right,
      leftPoint =
        rightPoint +
          capInternalProjection state.shift

/--
The exact coefficient recurrence obtained by pulling an overlap back through
incoming edges `leftEdge` and `rightEdge`.
-/
def descendShift
    (shift : CAPCoeff)
    (leftEdge rightEdge : CAPWindowEdge) :
    CAPCoeff :=
  capDeflate
    (shift +
      edgeCoefficientTranslation rightEdge -
      edgeCoefficientTranslation leftEdge)

@[simp] theorem descendShift_eq
    (shift : CAPCoeff)
    (leftEdge rightEdge : CAPWindowEdge) :
    descendShift shift leftEdge rightEdge =
      capEtaInv *
        (shift +
          edgeCoefficientTranslation rightEdge -
          edgeCoefficientTranslation leftEdge) := by
  rfl

/-- Source-level typed contact produced by one overlap-descent step. -/
def descendContact
    (state : CAPWindowContactState)
    (leftEdge : IncomingEdge state.left)
    (rightEdge : IncomingEdge state.right) :
    CAPWindowContactState where
  left := edgeSource leftEdge.1
  right := edgeSource rightEdge.1
  shift :=
    descendShift state.shift leftEdge.1 rightEdge.1

/-! ## Exact internal covariance under deflation -/

/--
CAP deflation acts by `η₋⁻¹` on the internal plane.  This is derived from the
already-proved inflation covariance and the exact unit identity
`η η⁻¹ = 1`.
-/
theorem capInternalProjection_deflate
    (coefficient : CAPCoeff) :
    capInternalProjection (capDeflate coefficient) =
      etaConjReal⁻¹ •
        capInternalProjection coefficient := by
  have hinflate :=
    capInternalProjection_inflate
      (capDeflate coefficient)
  rw [capInflate_capDeflate] at hinflate
  have heta : etaConjReal ≠ 0 :=
    ne_of_gt etaConjReal_pos
  calc
    capInternalProjection (capDeflate coefficient) =
        1 • capInternalProjection (capDeflate coefficient) := by
          rw [one_smul]
    _ =
        (etaConjReal⁻¹ * etaConjReal) •
          capInternalProjection (capDeflate coefficient) := by
          simp [heta]
    _ =
        etaConjReal⁻¹ •
          (etaConjReal •
            capInternalProjection (capDeflate coefficient)) := by
          rw [mul_smul]
    _ =
        etaConjReal⁻¹ •
          capInternalProjection coefficient := by
          rw [← hinflate]

/-- Internal-coordinate form of the exact contact recurrence. -/
theorem capInternalProjection_descendShift
    (shift : CAPCoeff)
    (leftEdge rightEdge : CAPWindowEdge) :
    capInternalProjection
        (descendShift shift leftEdge rightEdge) =
      etaConjReal⁻¹ •
        (capInternalProjection shift +
          edgeInternalTranslation rightEdge -
          edgeInternalTranslation leftEdge) := by
  rw [descendShift, capInternalProjection_deflate]
  simp only [map_sub, map_add,
    capInternalProjection_edgeCoefficientTranslation]

/-! ## Genuine overlaps descend exactly -/

/--
An explicit overlap between two child affine images descends to a genuine
overlap between their source windows with the exact coefficient recurrence.
-/
theorem genuineWindowOverlap_descend_of_affine
    (state : CAPWindowContactState)
    (leftEdge : IncomingEdge state.left)
    (rightEdge : IncomingEdge state.right)
    (leftSource rightSource : CAPProjectionPlane)
    (hleft :
      leftSource ∈
        capInternalWindows (edgeSource leftEdge.1))
    (hright :
      rightSource ∈
        capInternalWindows (edgeSource rightEdge.1))
    (hoverlap :
      edgeAffine leftEdge.1 leftSource =
        edgeAffine rightEdge.1 rightSource +
          capInternalProjection state.shift) :
    GenuineWindowOverlap
      (descendContact state leftEdge rightEdge) := by
  refine
    ⟨leftSource, hleft,
      rightSource, hright, ?_⟩
  rw [descendContact,
    capInternalProjection_descendShift]
  simp only [edgeAffine] at hoverlap
  have heta : etaConjReal ≠ 0 :=
    ne_of_gt etaConjReal_pos
  apply Prod.ext
  ·
    have hcoord :=
      congrArg (fun point : CAPProjectionPlane => point.1)
        hoverlap
    simp only [Prod.smul_fst, Prod.fst_add,
      Prod.fst_sub, smul_eq_mul] at hcoord ⊢
    field_simp [heta]
    linarith
  · have hcoord :=
      congrArg (fun point : CAPProjectionPlane => point.2)
        hoverlap
    simp only [Prod.smul_snd, Prod.snd_add,
      Prod.snd_sub, smul_eq_mul] at hcoord ⊢
    field_simp [heta]
    linarith

/--
Every genuine target-window overlap admits a pair of incoming source edges
whose source windows overlap with the exact descended coefficient.
-/
theorem genuineWindowOverlap_descends
    (state : CAPWindowContactState)
    (hoverlap : GenuineWindowOverlap state) :
    ∃ (leftEdge : IncomingEdge state.left)
      (rightEdge : IncomingEdge state.right),
      GenuineWindowOverlap
        (descendContact state leftEdge rightEdge) := by
  rcases hoverlap with
    ⟨leftPoint, hleftPoint,
      rightPoint, hrightPoint, heq⟩
  rw [mem_capInternalWindows_iff] at hleftPoint
  rw [mem_capInternalWindows_iff] at hrightPoint
  rcases hleftPoint with
    ⟨leftEdge, leftSource, hleftSource, hleftEq⟩
  rcases hrightPoint with
    ⟨rightEdge, rightSource, hrightSource, hrightEq⟩
  refine
    ⟨leftEdge, rightEdge,
      genuineWindowOverlap_descend_of_affine
        state leftEdge rightEdge
        leftSource rightSource
        hleftSource hrightSource ?_⟩
  simpa [hleftEq, hrightEq] using heq

/-! ## Joint Minkowski boundedness and finite contact reduction -/

/--
The ambient Minkowski norm is controlled by the larger of the physical and
internal projection norms.  This is the exact point where both conjugate
planes enter the contact reduction.
-/
theorem norm_capMinkowskiEmbedding_le_max_projections
    (coefficient : CAPCoeff) :
    ‖capMinkowskiEmbedding coefficient‖ ≤
      max ‖capPhysicalProjection coefficient‖
        ‖capInternalProjection coefficient‖ := by
  have hmaxNonnegative :
      0 ≤
        max ‖capPhysicalProjection coefficient‖
          ‖capInternalProjection coefficient‖ :=
    (norm_nonneg _).trans (le_max_left _ _)
  rw [pi_norm_le_iff_of_nonneg hmaxNonnegative]
  intro index
  fin_cases index
  · change
      ‖(capPhysicalProjection coefficient).1‖ ≤
        max ‖capPhysicalProjection coefficient‖
          ‖capInternalProjection coefficient‖
    exact
      (norm_fst_le
        (capPhysicalProjection coefficient)).trans
          (le_max_left _ _)
  · change
      ‖(capPhysicalProjection coefficient).2‖ ≤
        max ‖capPhysicalProjection coefficient‖
          ‖capInternalProjection coefficient‖
    exact
      (norm_snd_le
        (capPhysicalProjection coefficient)).trans
          (le_max_left _ _)
  · change
      ‖(capInternalProjection coefficient).1‖ ≤
        max ‖capPhysicalProjection coefficient‖
          ‖capInternalProjection coefficient‖
    exact
      (norm_fst_le
        (capInternalProjection coefficient)).trans
          (le_max_right _ _)
  · change
      ‖(capInternalProjection coefficient).2‖ ≤
        max ‖capPhysicalProjection coefficient‖
          ‖capInternalProjection coefficient‖
    exact
      (norm_snd_le
        (capInternalProjection coefficient)).trans
          (le_max_right _ _)

/-- CAP coefficients bounded simultaneously in both Minkowski planes. -/
def JointlyBoundedCAPCoefficients
    (physicalBound internalBound : ℝ) :
    Set CAPCoeff :=
  {coefficient |
    ‖capPhysicalProjection coefficient‖ ≤ physicalBound ∧
    ‖capInternalProjection coefficient‖ ≤ internalBound}

/--
The full-rank CAP Minkowski lattice has only finitely many points in a closed
ambient ball.  This combines compactness of the ball with discreteness and
closedness of the exact published rank-four lattice.
-/
theorem finite_capMinkowskiLattice_closedBall
    (radius : ℝ) :
    Set.Finite
      (Metric.closedBall
          (0 : CAPMinkowskiSpace) radius ∩
        (capMinkowskiLattice :
          Set CAPMinkowskiSpace)) := by
  have hcompact :
      IsCompact
        (Metric.closedBall
            (0 : CAPMinkowskiSpace) radius ∩
          (capMinkowskiLattice :
            Set CAPMinkowskiSpace)) :=
    (isCompact_closedBall
      (0 : CAPMinkowskiSpace) radius).inter_right
        capMinkowskiLattice_isClosed
  have hlatticeDiscrete :
      IsDiscrete
        (capMinkowskiLattice :
          Set CAPMinkowskiSpace) := by
    rw [← capMinkowskiZLattice_toAddSubgroup]
    exact
      SetLike.isDiscrete_iff_discreteTopology.mpr
        capMinkowskiZLattice_discrete
  have hinterDiscrete :
      IsDiscrete
        (Metric.closedBall
            (0 : CAPMinkowskiSpace) radius ∩
          (capMinkowskiLattice :
            Set CAPMinkowskiSpace)) := by
    rw [isDiscrete_iff_forall_mem_exists_isOpen] at hlatticeDiscrete
    rw [isDiscrete_iff_forall_mem_exists_isOpen]
    intro point hpoint
    obtain ⟨neighborhood, hopen, hisolates⟩ :=
      hlatticeDiscrete point hpoint.2
    refine ⟨neighborhood, hopen, ?_⟩
    ext candidate
    constructor
    · rintro ⟨hcandidateNeighborhood,
          hcandidateBall, hcandidateLattice⟩
      have hsingleton :
          candidate ∈ ({point} :
            Set CAPMinkowskiSpace) := by
        rw [← hisolates]
        exact
          ⟨hcandidateNeighborhood,
            hcandidateLattice⟩
      simpa using hsingleton
    · intro hcandidate
      have heq : candidate = point := by
        simpa using hcandidate
      subst candidate
      have hpointNeighborhood :
          point ∈ neighborhood := by
        have :
            point ∈ ({point} :
              Set CAPMinkowskiSpace) := by
          simp
        rw [← hisolates] at this
        exact this.1
      exact
        ⟨hpointNeighborhood,
          hpoint.1, hpoint.2⟩
  exact hcompact.finite hinterDiscrete

/--
Joint physical and internal bounds cut out a finite subset of the exact
rank-four CAP coefficient lattice.

Internal boundedness alone is deliberately not used: the internal projection
is dense, whereas the joint Minkowski embedding is discrete.
-/
theorem finite_jointlyBoundedCAPCoefficients
    (physicalBound internalBound : ℝ) :
    Set.Finite
      (JointlyBoundedCAPCoefficients
        physicalBound internalBound) := by
  let radius := max physicalBound internalBound
  let latticeBall : Set CAPMinkowskiSpace :=
    Metric.closedBall
        (0 : CAPMinkowskiSpace) radius ∩
      (capMinkowskiLattice :
        Set CAPMinkowskiSpace)
  have hfiniteLatticeBall :
      latticeBall.Finite :=
    finite_capMinkowskiLattice_closedBall radius
  have hfinitePreimage :
      (capMinkowskiEmbedding ⁻¹'
        latticeBall).Finite :=
    hfiniteLatticeBall.preimage
      capMinkowskiEmbedding_injective.injOn
  apply hfinitePreimage.subset
  intro coefficient hcoefficient
  rcases hcoefficient with
    ⟨hphysical, hinternal⟩
  constructor
  · rw [Metric.mem_closedBall, dist_zero_right]
    exact
      (norm_capMinkowskiEmbedding_le_max_projections
        coefficient).trans
        (max_le_max hphysical hinternal)
  · rw [capMinkowskiLattice_eq_range_capMinkowskiEmbedding]
    exact ⟨coefficient, rfl⟩

/-- Equivalence exposing the finite colour pair and coefficient of a contact. -/
def contactStateEquiv :
    CAPWindowContactState ≃
      CAPWindowClass × CAPWindowClass × CAPCoeff where
  toFun state :=
    (state.left, state.right, state.shift)
  invFun value :=
    { left := value.1
      right := value.2.1
      shift := value.2.2 }
  left_inv state := by
    cases state
    rfl
  right_inv value := by
    rcases value with ⟨left, right, shift⟩
    rfl

/-- Typed contact states whose coefficient is jointly Minkowski bounded. -/
def JointlyBoundedContactStates
    (physicalBound internalBound : ℝ) :
    Set CAPWindowContactState :=
  {state |
    ‖capPhysicalProjection state.shift‖ ≤ physicalBound ∧
    ‖capInternalProjection state.shift‖ ≤ internalBound}

/--
There are finitely many typed contact states under joint physical/internal
bounds.  The two oriented colour components are finite, and the coefficient
component is finite by the full Minkowski-lattice argument above.
-/
theorem finite_jointlyBoundedContactStates
    (physicalBound internalBound : ℝ) :
    Set.Finite
      (JointlyBoundedContactStates
        physicalBound internalBound) := by
  let coefficientSet :=
    JointlyBoundedCAPCoefficients
      physicalBound internalBound
  have hcoefficientSet :
      coefficientSet.Finite :=
    finite_jointlyBoundedCAPCoefficients
      physicalBound internalBound
  let productSet :
      Set
        (CAPWindowClass ×
          CAPWindowClass × CAPCoeff) :=
    Set.univ ×ˢ (Set.univ ×ˢ coefficientSet)
  have hproductSet : productSet.Finite :=
    Set.finite_univ.prod
      (Set.finite_univ.prod hcoefficientSet)
  have hpreimage :
      (contactStateEquiv ⁻¹' productSet).Finite :=
    hproductSet.preimage
      contactStateEquiv.injective.injOn
  apply hpreimage.subset
  intro state hstate
  change contactStateEquiv state ∈ productSet
  exact
    ⟨Set.mem_univ state.left,
      Set.mem_univ state.right,
      hstate⟩

/-! ## The automatic internal bound and the exact missing premise -/

/--
If every abstract CAP internal window lies in the norm ball of radius
`windowBound`, then a genuine overlap has internal translation norm at most
`2 * windowBound`.
-/
theorem internal_shift_norm_le_two_mul_of_overlap
    (windowBound : ℝ)
    (hwindowBound :
      ∀ (target : CAPWindowClass)
        (point : CAPProjectionPlane),
        point ∈ capInternalWindows target →
          ‖point‖ ≤ windowBound)
    (state : CAPWindowContactState)
    (hoverlap : GenuineWindowOverlap state) :
    ‖capInternalProjection state.shift‖ ≤
      2 * windowBound := by
  rcases hoverlap with
    ⟨leftPoint, hleftPoint,
      rightPoint, hrightPoint, heq⟩
  have hshift :
      capInternalProjection state.shift =
        leftPoint - rightPoint := by
    rw [heq]
    abel
  rw [hshift]
  calc
    ‖leftPoint - rightPoint‖ ≤
        ‖leftPoint‖ + ‖rightPoint‖ :=
      norm_sub_le leftPoint rightPoint
    _ ≤ windowBound + windowBound :=
      add_le_add
        (hwindowBound state.left leftPoint
          hleftPoint)
        (hwindowBound state.right rightPoint
          hrightPoint)
    _ = 2 * windowBound := by ring

/--
The sharp extra premise required to promote internal overlaps to a finite
contact table: genuine contacts must also have a uniform physical
translation bound.
-/
def UniformPhysicalOverlapBound
    (physicalBound : ℝ) : Prop :=
  ∀ state : CAPWindowContactState,
    GenuineWindowOverlap state →
      ‖capPhysicalProjection state.shift‖ ≤
        physicalBound

/--
Conditional finite-contact theorem.  Compactness of the abstract internal
windows supplies the internal bound automatically.  A uniform physical bound
then puts every genuine contact in a compact subset of the full rank-four
Minkowski space, so lattice discreteness makes the contact set finite.

This theorem does not assume a precomputed productive contact table.
-/
theorem finite_genuineWindowOverlaps_of_uniformPhysicalBound
    (physicalBound : ℝ)
    (hphysicalBound :
      UniformPhysicalOverlapBound physicalBound) :
    Set.Finite
      {state : CAPWindowContactState |
        GenuineWindowOverlap state} := by
  obtain
    ⟨windowBound, hwindowBoundPositive,
      hwindowBound⟩ :=
    exists_uniform_capInternalWindows_norm_bound
  have hfinite :
      Set.Finite
        (JointlyBoundedContactStates
          physicalBound (2 * windowBound)) :=
    finite_jointlyBoundedContactStates
      physicalBound (2 * windowBound)
  apply hfinite.subset
  intro state hoverlap
  exact
    ⟨hphysicalBound state hoverlap,
      internal_shift_norm_le_two_mul_of_overlap
        windowBound hwindowBound state hoverlap⟩

end
end CAPWindowContactScaffold
end HatHull
end EEPRH
