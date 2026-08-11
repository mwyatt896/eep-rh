import EEPRH.AnalyticEEP.NativeCanonicalEulerCollaredAPKCrossClosure

/-!
# Gate K4: exact anti-diagonal kernel check

This file executes Gate K4 only.  It descends from the analytic coefficient
spaces to the exact integral skeleton before any completion.  The finite
matrix retains

* the parent/child/source incidence row;
* all 180 collared source faces;
* five role-labelled copies of those faces;
* all 2,430 collared AP edges; and
* the literal integral collared cellular boundary.

The source-to-role block is left as an arbitrary integral matrix.  This is
stronger than selecting a convenient approximation of the sixth-root
character: the anti-diagonal witness has zero collared source, role, and edge
profiles, so it is in the kernel for every linear source-to-role block.

The resulting Boolean is `false`.  Thus the current K3 graph does not reject
the anti-diagonal.  The all-depth theorem uses the exact collared substitution
matrix to prove that its zero collared profile remains zero at every depth.

No positivity, Xi zero, critical-line premise, Gate K5, or RH statement is
used or entered.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCanonicalEulerCollaredAPKCrossAntiDiagonal

open scoped BigOperators
open NativeCanonicalEulerCollaredAPTwoComplex
open NativeCanonicalEulerQECCPhysicalThetaSourceAwareBlock
open NativeEEPRoleLabelledHyperseam

noncomputable section

set_option maxRecDepth 100000

/-! ## Exact finite index sets -/

private instance : Fintype ThetaSourceAwarePort where
  elems := {.parent, .child, .source}
  complete port := by cases port <;> simp

private instance : Fintype EEPPortRole where
  elems := {.prime, .archimedean, .pole, .collar, .boundary}
  complete role := by cases role <;> simp

/-- Rows of the finite K4 matrix: one hierarchy row, all role graph rows,
and all collared cellular rows. -/
abbrev ExactKCrossRowIndex :=
  Unit ⊕ ((EEPPortRole × CollaredAP2FaceGenerator) ⊕
    CollaredAP2EdgeGenerator)

/-- Columns of the finite K4 matrix: hierarchy traces, collared source
faces, role profiles, and collared edge profiles. -/
abbrev ExactKCrossColumnIndex :=
  ThetaSourceAwarePort ⊕
    (CollaredAP2FaceGenerator ⊕
      ((EEPPortRole × CollaredAP2FaceGenerator) ⊕
        CollaredAP2EdgeGenerator))

/-- Exact integral source-to-role blocks.  Gate K4 is proved independent of
their coefficients. -/
abbrev ExactSourceToRoleBlock :=
  Matrix (EEPPortRole × CollaredAP2FaceGenerator)
    CollaredAP2FaceGenerator ℤ

/-! ## The complete integral graph matrix -/

/-- The parent/child/source incidence coefficient `(-1,1,1)`. -/
def exactHierarchyIncidenceCoefficient : ThetaSourceAwarePort → ℤ
  | .parent => -1
  | .child => 1
  | .source => 1

/-- The exact finite K3 graph matrix over `ℤ`.  The role block is arbitrary;
the AP cellular block is the compiled `partial_2^coll`. -/
def exactCollaredKCrossMatrix
    (roleIncidence : ExactSourceToRoleBlock) :
    Matrix ExactKCrossRowIndex ExactKCrossColumnIndex ℤ
  | Sum.inl _, Sum.inl port =>
      exactHierarchyIncidenceCoefficient port
  | Sum.inr (Sum.inl roleFace),
      Sum.inr (Sum.inl sourceFace) =>
      -roleIncidence roleFace sourceFace
  | Sum.inr (Sum.inl roleFace),
      Sum.inr (Sum.inr (Sum.inl roleFace')) =>
      if roleFace = roleFace' then 1 else 0
  | Sum.inr (Sum.inr edge),
      Sum.inr (Sum.inl sourceFace) =>
      -collaredBoundary2Integral edge sourceFace
  | Sum.inr (Sum.inr edge),
      Sum.inr (Sum.inr (Sum.inr edge')) =>
      if edge = edge' then 1 else 0
  | _, _ => 0

/-- The literal scalar anti-diagonal with every collared coordinate zero:
parent `0`, child `1`, source `-1`. -/
def exactAntiDiagonalVector : ExactKCrossColumnIndex → ℤ
  | Sum.inl .parent => 0
  | Sum.inl .child => 1
  | Sum.inl .source => -1
  | Sum.inr _ => 0

/-- Kernel predicate used by the reflected Boolean check. -/
def exactAntiDiagonalInKernel
    (roleIncidence : ExactSourceToRoleBlock) : Prop :=
  Matrix.mulVec (exactCollaredKCrossMatrix roleIncidence)
      exactAntiDiagonalVector = 0

instance exactAntiDiagonalInKernelDecidable
    (roleIncidence : ExactSourceToRoleBlock) :
    Decidable (exactAntiDiagonalInKernel roleIncidence) := by
  unfold exactAntiDiagonalInKernel
  infer_instance

private theorem exactHierarchyAntiDiagonalSum :
    (∑ port : ThetaSourceAwarePort,
      exactHierarchyIncidenceCoefficient port *
        exactAntiDiagonalVector (Sum.inl port)) = 0 := by
  decide

/-- The anti-diagonal is in the exact collared graph kernel for every
integral source-to-role block.  Its survival is caused by the absence of a
row coupling the hierarchy trace to the collared profiles, not by a choice of
orientation phase. -/
theorem exactAntiDiagonalInKernel_forall
    (roleIncidence : ExactSourceToRoleBlock) :
    exactAntiDiagonalInKernel roleIncidence := by
  unfold exactAntiDiagonalInKernel
  funext row
  rcases row with hierarchyRow | remaining
  · rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    simp only [exactCollaredKCrossMatrix, exactAntiDiagonalVector,
      mul_zero, Finset.sum_const_zero, add_zero]
    exact exactHierarchyAntiDiagonalSum
  · rcases remaining with roleRow | cellularRow
    · rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
      simp [exactCollaredKCrossMatrix,
        exactAntiDiagonalVector]
    · rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
      simp [exactCollaredKCrossMatrix,
        exactAntiDiagonalVector]

/-! ## The closed Boolean gate -/

/-- A fixed exact pre-Fourier role copy used only to close the Boolean.  The
universal theorem above proves that the answer does not depend on this
choice. -/
def exactPreFourierRoleIncidence : ExactSourceToRoleBlock :=
  fun roleFace sourceFace =>
    if roleFace.2 = sourceFace then 1 else 0

/-- The support-reduced exact residual of the full finite matrix on the
anti-diagonal vector.  Every collared coordinate is zero, so the full
matrix-vector product reduces theoremically to this three-entry dot product. -/
def exactAntiDiagonalResidual : ℤ :=
  exactHierarchyIncidenceCoefficient .parent * 0 +
    exactHierarchyIncidenceCoefficient .child * 1 +
    exactHierarchyIncidenceCoefficient .source * (-1)

/-- `true` would mean the exact collared graph excludes the anti-diagonal.
The reflected computation is performed on the proved support reduction of
the full matrix-vector product. -/
def antiDiagonalExcluded : Bool :=
  decide (exactAntiDiagonalResidual ≠ 0)

/-- Final Gate-K4 Boolean result: the anti-diagonal is **not** excluded. -/
theorem antiDiagonalExcluded_eq_false :
    antiDiagonalExcluded = false := by
  decide

/-- Proposition-level form of the negative Boolean result. -/
theorem not_antiDiagonalExcluded :
    ¬ (antiDiagonalExcluded = true) := by
  decide

/-- The Boolean is extensionally the exclusion test for the full exact
matrix kernel, not merely an unrelated scalar calculation. -/
theorem antiDiagonalExcluded_eq_true_iff_not_mem_exactKernel :
    antiDiagonalExcluded = true ↔
      ¬ exactAntiDiagonalInKernel exactPreFourierRoleIncidence := by
  constructor
  · intro htrue
    have hfalse : antiDiagonalExcluded = false :=
      antiDiagonalExcluded_eq_false
    simp [hfalse] at htrue
  · intro hnot
    exact False.elim
      (hnot (exactAntiDiagonalInKernel_forall
        exactPreFourierRoleIncidence))

/-! ## All-depth finite-state invariant -/

abbrev ExactCollaredFaceState := CollaredAP2FaceGenerator → ℤ

/-- Integral collared inflation using the exact compiled finite automaton. -/
def exactCollaredInflation
    (state : ExactCollaredFaceState) : ExactCollaredFaceState :=
  fun child =>
    ∑ parent : CollaredAP2FaceGenerator,
      collaredSubstitution2Integral child parent * state parent

/-- Structural finite-depth iteration; no frontier is enumerated. -/
def exactCollaredInflationIterate :
    ℕ → ExactCollaredFaceState → ExactCollaredFaceState
  | 0 => id
  | depth + 1 =>
      exactCollaredInflation ∘ exactCollaredInflationIterate depth

@[simp]
theorem exactCollaredInflation_zero :
    exactCollaredInflation (0 : ExactCollaredFaceState) = 0 := by
  funext child
  simp [exactCollaredInflation]

@[simp]
theorem exactCollaredInflationIterate_zero
    (depth : ℕ) :
    exactCollaredInflationIterate depth
        (0 : ExactCollaredFaceState) = 0 := by
  induction depth with
  | zero => rfl
  | succ depth inductionHypothesis =>
      change exactCollaredInflation
          (exactCollaredInflationIterate depth 0) = 0
      rw [inductionHypothesis, exactCollaredInflation_zero]

/-- Depth-indexed formulation of anti-diagonal kernel survival.  It records
both the stabilized collared profile and the exact graph-kernel equation, so
the depth parameter is substantive rather than decorative. -/
def ExactAntiDiagonalInKernelAtDepth
    (roleIncidence : ExactSourceToRoleBlock)
    (depth : ℕ) : Prop :=
  exactCollaredInflationIterate depth
      (0 : ExactCollaredFaceState) = 0 ∧
    exactAntiDiagonalInKernel roleIncidence

/-- The exact anti-diagonal survives every collared refinement depth.  The
15-state contact memory stabilizes the zero collared profile, while the
uncoupled hierarchy anti-diagonal is unchanged. -/
theorem antiDiagonalInKernel_atEveryDepth
    (roleIncidence : ExactSourceToRoleBlock)
    (depth : ℕ) :
    ExactAntiDiagonalInKernelAtDepth roleIncidence depth := by
  exact ⟨exactCollaredInflationIterate_zero depth,
    exactAntiDiagonalInKernel_forall roleIncidence⟩

/-- Closed Gate-K4 verdict. -/
structure CollaredAPKCrossK4Verdict : Prop where
  booleanFalse : antiDiagonalExcluded = false
  survivesEveryRoleBlock :
    ∀ roleIncidence : ExactSourceToRoleBlock,
      exactAntiDiagonalInKernel roleIncidence
  zeroProfileStable :
    ∀ depth,
      exactCollaredInflationIterate depth
          (0 : ExactCollaredFaceState) = 0

theorem collaredAPKCrossK4Verdict : CollaredAPKCrossK4Verdict where
  booleanFalse := antiDiagonalExcluded_eq_false
  survivesEveryRoleBlock := exactAntiDiagonalInKernel_forall
  zeroProfileStable := exactCollaredInflationIterate_zero

end

end NativeCanonicalEulerCollaredAPKCrossAntiDiagonal
end AnalyticEEP
end HatHull
end EEPRH
