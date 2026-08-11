import EEPRH.HatHull.CAPFWindowFirstPassageCodeInjectivity
import EEPRH.HatHull.CAPFWindowFirstReturnWindowSeparation
import EEPRH.HatHull.CAPFWindowFirstReturnTopology
import EEPRH.HatHull.CAPFWindowTriangleVertices

/-!
# Geometric separation closes first-passage coefficient collisions

The preceding reduction shows that the sharp zero-collision question is
exactly injectivity of the integral finite-word coefficient on stopped
first-passage pairs.  This file supplies the strongest currently available
symbolic sufficient theorem.

Two stopped paths have different first occurrence edges.  Unconditional CAP
sibling-interior separation therefore makes the interiors of their complete
window cylinders disjoint.  If their integral codes were equal, their affine
maps (and hence their terminal `F0` cylinders) would be equal.  Whenever the
canonical `F0` window has nonempty interior, those cylinders have nonempty
interior because every finite-word affine map is a homeomorphism.  Equality
would then contradict sibling separation.

Thus nonempty `F0` interior implies exact first-passage zero-collision freedom
at every depth.  The final specialization records that an independently
proved source-triangle fill certificate supplies that premise.  No finite
enumeration, depth cutoff, floating-point approximation, or cryptographic
assumption occurs here.
-/

namespace EEPRH.HatHull.CAPFWindowFirstPassageCodeSeparation

open Set
open CAPReturnFourierModule
open CAPCutAndProjectDensity
open CAPInternalWindowIFS
open CAPWindowContactScaffold
open CAPWindowFiniteCoding
open CAPWindowFiniteCoefficientCoding
open CAPWindowPrimitivity
open CAPFWindowTriangleVertices
open CAPFWindowFirstReturn
open CAPFWindowFirstReturnTopology
open CAPFWindowFirstReturnWindowSeparation
open CAPFWindowFirstPassageTerminalPacking
open CAPFWindowFirstPassageTerminalHexTable
open CAPFWindowFirstPassageZeroCollision
open CAPFWindowFirstPassageCodeInjectivity

noncomputable section

/-! ## Cylinder containment under terminal extension -/

/-- Appending one terminal occurrence refines, rather than enlarges, a
finite-word window cylinder. -/
theorem windowWordCylinder_appendWindowEdge_subset
    {depth : ℕ}
    {initial terminal next : CAPWindowClass}
    (word : CAPWindowFiniteWord depth initial terminal)
    (edge : CAPWindowEdge)
    (target_eq : edgeTarget edge = terminal)
    (source_eq : edgeSource edge = next) :
    windowWordCylinder
        (appendWindowEdge word edge target_eq source_eq) ⊆
      windowWordCylinder word := by
  induction word with
  | nil component =>
      simpa [appendWindowEdge, windowWordCylinder,
        windowWordAffine, target_eq, source_eq] using
        (edgeAffine_image_subset edge)
  | @cons tailDepth initial middle terminal head
      headTarget headSource tail inductionHypothesis =>
      simpa [appendWindowEdge, windowWordCylinder,
        windowWordAffine, Set.image_image] using
        (Set.image_mono (inductionHypothesis target_eq) :
          edgeAffine head ''
              windowWordCylinder
                (appendWindowEdge tail edge target_eq source_eq) ⊆
            edgeAffine head '' windowWordCylinder tail)

/-! ## Complete stopped cylinders retain first-edge separation -/

/-- The complete left stopped cylinder lies inside the sibling image selected
by its first edge. -/
theorem stoppedLeftCylinder_subset_headSibling
    {depth : ℕ}
    {leftCurrent rightCurrent : CAPWindowClass}
    (pair : StoppedDivergentPathPair
      depth leftCurrent rightCurrent) :
    windowWordCylinder (stoppedLeftWord pair) ⊆
      edgeAffine (stoppedLeftHeadEdge pair) ''
        (capInternalWindows
          (edgeSource (stoppedLeftHeadEdge pair)) :
            Set CAPProjectionPlane) := by
  induction pair with
  | first leftEdge rightEdge sameTarget different =>
      exact Set.Subset.rfl
  | @step depth leftCurrent rightCurrent path
      left_not_terminal right_not_terminal
      leftEdge rightEdge inductionHypothesis =>
      exact
        (windowWordCylinder_appendWindowEdge_subset
          (stoppedLeftWord path) leftEdge.1 leftEdge.2 rfl).trans
          inductionHypothesis

/-- The complete right stopped cylinder lies inside the sibling image selected
by its first edge. -/
theorem stoppedRightCylinder_subset_headSibling
    {depth : ℕ}
    {leftCurrent rightCurrent : CAPWindowClass}
    (pair : StoppedDivergentPathPair
      depth leftCurrent rightCurrent) :
    windowWordCylinder (stoppedRightWord pair) ⊆
      edgeAffine (stoppedRightHeadEdge pair) ''
        (capInternalWindows
          (edgeSource (stoppedRightHeadEdge pair)) :
            Set CAPProjectionPlane) := by
  induction pair with
  | first leftEdge rightEdge sameTarget different =>
      exact Set.Subset.rfl
  | @step depth leftCurrent rightCurrent path
      left_not_terminal right_not_terminal
      leftEdge rightEdge inductionHypothesis =>
      exact
        (windowWordCylinder_appendWindowEdge_subset
          (stoppedRightWord path) rightEdge.1 rightEdge.2 rfl).trans
          inductionHypothesis

/-- The retained left head edge targets the common initial component. -/
theorem edgeTarget_stoppedLeftHeadEdge
    {depth : ℕ}
    {leftCurrent rightCurrent : CAPWindowClass}
    (pair : StoppedDivergentPathPair
      depth leftCurrent rightCurrent) :
    edgeTarget (stoppedLeftHeadEdge pair) =
      stoppedPairInitial pair := by
  induction pair with
  | first leftEdge rightEdge sameTarget different => rfl
  | step path left_not_terminal right_not_terminal
      leftEdge rightEdge inductionHypothesis =>
      exact inductionHypothesis

/-- The retained right head edge targets the same common initial component. -/
theorem edgeTarget_stoppedRightHeadEdge
    {depth : ℕ}
    {leftCurrent rightCurrent : CAPWindowClass}
    (pair : StoppedDivergentPathPair
      depth leftCurrent rightCurrent) :
    edgeTarget (stoppedRightHeadEdge pair) =
      stoppedPairInitial pair := by
  induction pair with
  | first leftEdge rightEdge sameTarget different =>
      exact sameTarget.symm
  | step path left_not_terminal right_not_terminal
      leftEdge rightEdge inductionHypothesis =>
      exact inductionHypothesis

/-- The two complete stopped cylinders have disjoint interiors.  This theorem
is unconditional: it uses only authenticated CAP sibling separation and the
built-in inequality of the first occurrence edges. -/
theorem stoppedWindowCylinderInteriors_disjoint
    {depth : ℕ}
    {leftCurrent rightCurrent : CAPWindowClass}
    (pair : StoppedDivergentPathPair
      depth leftCurrent rightCurrent) :
    Disjoint
      (interior (windowWordCylinder (stoppedLeftWord pair)))
      (interior (windowWordCylinder (stoppedRightWord pair))) := by
  have hsibling :=
    disjoint_edgeAffine_windowBodies_of_edge_ne
      (stoppedLeftHeadEdge pair)
      (stoppedRightHeadEdge pair)
      (edgeTarget_stoppedLeftHeadEdge pair)
      (edgeTarget_stoppedRightHeadEdge pair)
      (capInternalWindows
        (edgeSource (stoppedLeftHeadEdge pair)) :
          Set CAPProjectionPlane)
      (capInternalWindows
        (edgeSource (stoppedRightHeadEdge pair)) :
          Set CAPProjectionPlane)
      Set.Subset.rfl Set.Subset.rfl
      (stoppedHeadEdges_ne pair)
  exact hsibling.mono
    (interior_mono (stoppedLeftCylinder_subset_headSibling pair))
    (interior_mono (stoppedRightCylinder_subset_headSibling pair))

/-! ## Equal codes force equal cylinders -/

/-- Equal integral coefficients at equal depth give equal finite-word affine
maps. -/
theorem stoppedWindowAffine_eq_of_coefficient_eq
    {depth : ℕ}
    (pair : StoppedDivergentPathPair
      depth f0WindowClass f0WindowClass)
    (equality :
      windowWordCoefficient (stoppedLeftWord pair) =
        windowWordCoefficient (stoppedRightWord pair)) :
    windowWordAffine (stoppedLeftWord pair) =
      windowWordAffine (stoppedRightWord pair) := by
  funext point
  rw [windowWordAffine_eq_integralCode,
    windowWordAffine_eq_integralCode, equality]

/-- Equal codes of a terminal `F0/F0` stopped pair give literally equal
window cylinders. -/
theorem stoppedWindowCylinders_eq_of_coefficient_eq
    {depth : ℕ}
    (pair : StoppedDivergentPathPair
      depth f0WindowClass f0WindowClass)
    (equality :
      windowWordCoefficient (stoppedLeftWord pair) =
        windowWordCoefficient (stoppedRightWord pair)) :
    windowWordCylinder (stoppedLeftWord pair) =
      windowWordCylinder (stoppedRightWord pair) := by
  unfold windowWordCylinder
  rw [stoppedWindowAffine_eq_of_coefficient_eq pair equality]

/-- Nonempty interior of the terminal window is preserved by every finite
word cylinder because the word affine map is a homeomorphism. -/
theorem windowWordCylinder_interior_nonempty
    {depth : ℕ}
    {initial terminal : CAPWindowClass}
    (word : CAPWindowFiniteWord depth initial terminal)
    (terminalInterior :
      (interior
        (capInternalWindows terminal :
          Set CAPProjectionPlane)).Nonempty) :
    (interior (windowWordCylinder word)).Nonempty := by
  rw [windowWordCylinder,
    ← (isHomeomorph_windowWordAffine word).image_interior]
  exact terminalInterior.image (windowWordAffine word)

/-! ## Exact sufficient theorem -/

/-- Nonempty interior of the canonical `F0` window rules out every exact
first-passage coefficient collision, at arbitrary depth. -/
theorem firstPassageFiniteWordCodeInjective_of_f0_interior_nonempty
    (f0Interior :
      (interior
        (capInternalWindows f0WindowClass :
          Set CAPProjectionPlane)).Nonempty) :
    FirstPassageFiniteWordCodeInjective := by
  intro depth pair equality
  have hcylinders :=
    stoppedWindowCylinders_eq_of_coefficient_eq pair equality
  have hdisjoint := stoppedWindowCylinderInteriors_disjoint pair
  have hnonempty :
      (interior
        (windowWordCylinder (stoppedLeftWord pair))).Nonempty :=
    windowWordCylinder_interior_nonempty
      (stoppedLeftWord pair) f0Interior
  rw [hcylinders] at hdisjoint
  rcases hnonempty with ⟨point, pointMembership⟩
  rw [hcylinders] at pointMembership
  exact hdisjoint.notMem_of_mem_left pointMembership pointMembership

/-- Nonempty `F0` interior closes the sharp zero-collision state. -/
theorem firstPassageZeroCollisionFree_of_f0_interior_nonempty
    (f0Interior :
      (interior
        (capInternalWindows f0WindowClass :
          Set CAPProjectionPlane)).Nonempty) :
    FirstPassageZeroCollisionFree :=
  firstPassageZeroCollisionFree_of_finiteWordCodeInjective
    (firstPassageFiniteWordCodeInjective_of_f0_interior_nonempty
      f0Interior)

/-- An independently established exact source-triangle fill certificate
supplies the required nonempty interior and hence closes zero collision. -/
theorem firstPassageZeroCollisionFree_of_sourceTriangleFill
    (certificate : CAPF0SourceTriangleFillCertificate) :
    FirstPassageZeroCollisionFree :=
  firstPassageZeroCollisionFree_of_f0_interior_nonempty
    certificate.f0_interior_nonempty

end

end EEPRH.HatHull.CAPFWindowFirstPassageCodeSeparation
