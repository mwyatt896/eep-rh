import EEPRH.HatHull.HierarchyTopologicalRing
import EEPRH.HatHull.PadicHierarchyArithmetic
import EEPRH.AnalyticEEP.NativeScaleCompatibility

/-!
# The native unified analytic EEP diagram

This file packages the strongest *proved* connection between the arithmetic,
hierarchy, and analytic EEP carriers already constructed in the project.

The diagram has four honest layers.

1. Quadratic `3`-adic coefficients are encoded by canonical, legal, all-`H`
   hierarchy branches.
2. Forgetting canonicality gives a cofinal source-visible Hat hierarchy
   branch, and hence an element of the completed source hierarchy quotient.
3. Real Hat coefficients form the coefficient line of finite legal
   `L²`-cylinders.
4. Those cylinders embed isometrically into the native Hilbert completion,
   where PF scale refinement is identified exactly.

The finite arithmetic Fold, chirality, and inflation maps are retained at
the levels on which they are already proved.  Two stronger descents are *not*
silently assumed:

* the canonical quadratic `3`-adic Fold need not agree with the independent
  binary-series Fold after forgetting to the source hierarchy quotient; and
* pointwise cylinder Fold does not automatically descend through
  PF-normalized refinement to the Hilbert direct limit.

Both boundaries are stated as typed interfaces.  Thus this module is an
explicit coherence diagram rather than an import aggregator, and it contains
no Gamma, zeta, Xi, or Riemann-hypothesis object.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP

open EulerPatchSystem

noncomputable section

/-! ## Canonical quadratic branches inside the source hierarchy -/

/-- Every source depth fits inside the corresponding two-trit p-adic depth. -/
theorem sourceDepth_le_padicHierarchyDepth
    (depth : ℕ) :
    depth ≤ padicHierarchyDepth depth := by
  simp [padicHierarchyDepth]
  omega

/--
Forgetting canonicality commutes exactly with restriction between p-adic
levels.  The codomain depths are the doubled raw Hat depths.
-/
theorem forgetPadicHierarchyPatch_project
    {inner outer : ℕ}
    (hio : inner ≤ outer)
    (patch : padicHierarchySystem.LegalPatch outer) :
    forgetPadicHierarchyPatch inner
        (padicHierarchySystem.legalProject hio patch) =
      hierarchySystem.legalProject
        (padicHierarchyDepth_mono hio)
        (forgetPadicHierarchyPatch outer patch) := by
  apply Subtype.ext
  rfl

/--
View a canonical p-adic patch at level `depth` as a source hierarchy patch at
ordinary depth `depth`.  The extra canonical trit steps are deliberately
forgotten only after first certifying source legality.
-/
def padicPatchToSourcePatch
    (depth : ℕ)
    (patch : padicHierarchySystem.LegalPatch depth) :
    hierarchySystem.LegalPatch depth :=
  hierarchySystem.legalProject
    (sourceDepth_le_padicHierarchyDepth depth)
    (forgetPadicHierarchyPatch depth patch)

/-- The finite forgetful map is natural for all hierarchy restrictions. -/
theorem padicPatchToSourcePatch_project
    {inner outer : ℕ}
    (hio : inner ≤ outer)
    (patch : padicHierarchySystem.LegalPatch outer) :
    hierarchySystem.legalProject hio
        (padicPatchToSourcePatch outer patch) =
      padicPatchToSourcePatch inner
        (padicHierarchySystem.legalProject hio patch) := by
  unfold padicPatchToSourcePatch
  rw [forgetPadicHierarchyPatch_project]
  rw [hierarchySystem.legalProject_trans]
  rw [hierarchySystem.legalProject_trans]

/--
A canonical quadratic p-adic hierarchy branch determines one honest
source-visible Hat hierarchy branch.
-/
def padicBranchToSourceBranch
    (branch : padicHierarchySystem.Branch) :
    hierarchySystem.Branch where
  patch depth :=
    padicPatchToSourcePatch depth (branch.patch depth)
  projective hio := by
    rw [padicPatchToSourcePatch_project]
    rw [branch.projective hio]

/-- Encode a quadratic `3`-adic state as a completed source hierarchy branch. -/
def padicStateToSourceBranch
    (state : Hat.PadicState 3) :
    hierarchySystem.Branch :=
  padicBranchToSourceBranch
    (padicStateToHierarchyBranch state)

/--
The canonical map from quadratic `3`-adic states into the source hierarchy
completion.  This records carrier coherence only; it does not identify the
two independently defined semantic quotient algebras.
-/
def padicStateToSourceCompletion
    (state : Hat.PadicState 3) :
    HatCompleteEEP :=
  HatCompleteEEP.ofBranch
    (padicStateToSourceBranch state)

/--
The p-adic multiplication/Fold square commutes exactly before the forgetful
map to the independent source-series quotient.
-/
theorem canonicalPadic_fold_square
    (left right : Hat.PadicState 3) :
    padicStateEquivHierarchyBranch
        (Hat.PadicState.mul left right) =
      hierarchyPadicArithmetic.foldBranch
        (padicStateEquivHierarchyBranch left)
        (padicStateEquivHierarchyBranch right) :=
  padicStateToHierarchyBranch_mul left right

/-- The p-adic chirality square commutes exactly on canonical branches. -/
theorem canonicalPadic_chirality_square
    (state : Hat.PadicState 3) :
    padicStateEquivHierarchyBranch
        (Hat.PadicState.conjugate state) =
      conjugateHierarchyBranch
        (padicStateEquivHierarchyBranch state) :=
  padicStateToHierarchyBranch_conjugate state

/-- The p-adic inflation square commutes exactly on canonical branches. -/
theorem canonicalPadic_inflation_square
    (state : Hat.PadicState 3) :
    padicStateEquivHierarchyBranch
        (Hat.PadicState.inflate state) =
      inflateHierarchyBranch
        (padicStateEquivHierarchyBranch state) :=
  padicStateToHierarchyBranch_inflate state

/-! ## Native real Hat cells and finite analytic cylinders -/

/-- The native Archimedean Hat cell, without projecting to a complex line. -/
abbrev NativeAnalyticCell :=
  Hat.Coeff ℝ

/-- Real scalars embed as the scalar line of the native Hat coefficient ring. -/
def nativeAnalyticScalar :
    ℝ →+* NativeAnalyticCell :=
  algebraMap ℝ NativeAnalyticCell

/-- The real Hat cell and the native positive-energy sector are linearly equal. -/
def nativeAnalyticCellEnergyEquiv :
    NativeAnalyticCell ≃ₗ[ℝ] Hat.RealEnergySector :=
  Hat.RealEnergySector.linearEquivCoeff.symm

@[simp]
theorem nativeAnalyticCellEnergyEquiv_coeff
    (cell : NativeAnalyticCell) :
    (nativeAnalyticCellEnergyEquiv cell).coeff = cell :=
  rfl

/-- A native Hat cell as a constant finite `L²` hierarchy cylinder. -/
def nativeAnalyticCellCylinder
    (level : ℕ)
    (cell : NativeAnalyticCell) :
    AnalyticTowerObject level :=
  WithLp.toLp 2
    (constant level.succ
      (nativeAnalyticCellEnergyEquiv cell))

@[simp]
theorem nativeAnalyticCellCylinder_apply
    (level : ℕ)
    (cell : NativeAnalyticCell)
    (patch : hierarchySystem.LegalPatch level.succ) :
    (nativeAnalyticCellCylinder level cell patch).coeff = cell :=
  rfl

/-- The image of one finite cell in the completed native analytic carrier. -/
def nativeAnalyticCellInHilbert
    (level : ℕ)
    (cell : NativeAnalyticCell) :
    AnalyticHilbertCompletion :=
  cylinderToAnalyticHilbertCompletion level
    (nativeAnalyticCellCylinder level cell)

/--
PF refinement and Hilbert completion form a commuting square for every
finite native Hat cell.
-/
theorem nativeAnalyticCell_scale_square
    {source target : ℕ}
    (h : source ≤ target)
    (cell : NativeAnalyticCell) :
    completedNativeScaleOperator
        (cylinderToAnalyticHilbertCompletion target
          (finiteNativeScaleOperator h
            (nativeAnalyticCellCylinder source cell))) =
      nativeAnalyticCellInHilbert source cell :=
  cylinderToAnalyticHilbertCompletion_finiteNativeScaleOperator
    h (nativeAnalyticCellCylinder source cell)

/-! ## Finite Fold and chirality coherence -/

/-- Pointwise Fold on genuine finite Hat `L²` cylinders. -/
def cylinderL2Fold
    {depth : ℕ}
    (left right : CylinderL2 depth) :
    CylinderL2 depth :=
  WithLp.toLp 2
    (fold
      (cylinderL2Function left)
      (cylinderL2Function right))

@[simp]
theorem cylinderL2Fold_apply_coeff
    {depth : ℕ}
    (left right : CylinderL2 depth)
    (patch : hierarchySystem.LegalPatch depth) :
    (cylinderL2Fold left right patch).coeff =
      (left patch).coeff * (right patch).coeff :=
  rfl

/-- Pointwise chirality on genuine finite Hat `L²` cylinders. -/
def cylinderL2Conjugate
    {depth : ℕ}
    (state : CylinderL2 depth) :
    CylinderL2 depth :=
  WithLp.toLp 2
    (reflect
      (cylinderL2Function state))

@[simp]
theorem cylinderL2Conjugate_apply_coeff
    {depth : ℕ}
    (state : CylinderL2 depth)
    (patch : hierarchySystem.LegalPatch depth) :
    (cylinderL2Conjugate state patch).coeff =
      Hat.conj (state patch).coeff :=
  rfl

/-- Finite chirality is involutive. -/
theorem cylinderL2Conjugate_involutive
    {depth : ℕ}
    (state : CylinderL2 depth) :
    cylinderL2Conjugate
        (cylinderL2Conjugate state) =
      state := by
  change
    WithLp.toLp 2
        (reflect
          (reflect (cylinderL2Function state))) =
      WithLp.toLp 2 (cylinderL2Function state)
  rw [reflect_reflect]

/-- Finite chirality preserves pointwise native Fold. -/
theorem cylinderL2Conjugate_fold
    {depth : ℕ}
    (left right : CylinderL2 depth) :
    cylinderL2Conjugate
        (cylinderL2Fold left right) =
      cylinderL2Fold
        (cylinderL2Conjugate left)
        (cylinderL2Conjugate right) := by
  change
    WithLp.toLp 2
        (reflect
          (fold
            (cylinderL2Function left)
            (cylinderL2Function right))) =
      WithLp.toLp 2
        (fold
          (reflect (cylinderL2Function left))
          (reflect (cylinderL2Function right)))
  rw [reflect_fold]

/-- One PF refinement commutes with native Hat chirality. -/
theorem towerRefineL2_conjugate
    (depth : ℕ)
    (state : CylinderL2 depth.succ) :
    towerRefineL2 depth
        (cylinderL2Conjugate state) =
      cylinderL2Conjugate
        (towerRefineL2 depth state) := by
  apply PiLp.ext
  intro next
  apply Hat.RealEnergySector.equivCoeff.injective
  change
    (Real.sqrt
          (slotProbability
            (terminalParent
              (legalPatchSuccEquiv depth next).1.1)
            (legalPatchSuccEquiv depth next).2) •
        Hat.RealEnergySector.mk
          (Hat.conj
            (state
              (legalPatchSuccEquiv depth next).1).coeff)).coeff =
      Hat.conj
        ((Real.sqrt
              (slotProbability
                (terminalParent
                  (legalPatchSuccEquiv depth next).1.1)
                (legalPatchSuccEquiv depth next).2) •
            state
              (legalPatchSuccEquiv depth next).1).coeff)
  simp only [Hat.RealEnergySector.coeff_smul]
  exact
    (Hat.conj_real_smul
      (Real.sqrt
        (slotProbability
          (terminalParent
            (legalPatchSuccEquiv depth next).1.1)
          (legalPatchSuccEquiv depth next).2))
      (state
        (legalPatchSuccEquiv depth next).1).coeff).symm

/-- Every iterated finite PF scale map commutes with chirality. -/
theorem finiteNativeScaleOperator_conjugate
    {source target : ℕ}
    (h : source ≤ target)
    (state : AnalyticTowerObject source) :
    finiteNativeScaleOperator h
        (cylinderL2Conjugate state) =
      cylinderL2Conjugate
        (finiteNativeScaleOperator h state) := by
  induction target, h using Nat.le_induction with
  | base =>
      rw [finiteNativeScaleOperator_refl]
      rfl
  | succ target h ih =>
      change
        analyticTowerMap (Nat.le.step h)
            (cylinderL2Conjugate state) =
          cylinderL2Conjugate
            (analyticTowerMap (Nat.le.step h) state)
      rw [analyticTowerMap_succ h,
        LinearMap.comp_apply,
        LinearMap.comp_apply]
      change
        analyticTowerMap h
            (cylinderL2Conjugate state) =
          cylinderL2Conjugate
            (analyticTowerMap h state) at ih
      rw [ih, towerRefineL2_conjugate]

/-- The finite cell embedding preserves the native Hat multiplication. -/
theorem nativeAnalyticCellCylinder_fold
    (level : ℕ)
    (left right : NativeAnalyticCell) :
    cylinderL2Fold
        (nativeAnalyticCellCylinder level left)
        (nativeAnalyticCellCylinder level right) =
      nativeAnalyticCellCylinder level (left * right) := by
  apply PiLp.ext
  intro patch
  change
    Hat.RealEnergySector.mk (left * right) =
      Hat.RealEnergySector.mk (left * right)
  rfl

/-- The finite cell embedding preserves Hat chirality. -/
theorem nativeAnalyticCellCylinder_conjugate
    (level : ℕ)
    (cell : NativeAnalyticCell) :
    cylinderL2Conjugate
        (nativeAnalyticCellCylinder level cell) =
      nativeAnalyticCellCylinder level (Hat.conj cell) := by
  apply PiLp.ext
  intro patch
  change
    Hat.RealEnergySector.mk (Hat.conj cell) =
      Hat.RealEnergySector.mk (Hat.conj cell)
  rfl

/-! ## Exact typed boundaries -/

/--
The additional datum required to identify canonical p-adic Fold with the
independently defined binary-series Fold after forgetting canonical routes.
No inhabitant is asserted here.
-/
structure PadicSourceFoldIntertwiner : Prop where
  map_fold :
    ∀ left right : padicHierarchySystem.Branch,
      padicBranchToSourceBranch
          (hierarchyPadicArithmetic.foldBranch left right) =
        hierarchySeriesArithmetic.foldBranch
          (padicBranchToSourceBranch left)
          (padicBranchToSourceBranch right)

/--
The additional datum required for pointwise finite Fold to descend to a
reusable operation on the PF-normalized Hilbert completion.

The compatibility law is the actual universal-property square: the proposed
completed Fold must agree with pointwise Fold on every finite legal cylinder.
No such operation is manufactured merely from the direct-limit carrier.
-/
structure HilbertFoldRealization where
  fold :
    AnalyticHilbertCompletion →
      AnalyticHilbertCompletion →
        AnalyticHilbertCompletion
  finite_compatible :
    ∀ (level : ℕ)
      (left right : AnalyticTowerObject level),
      fold
          (cylinderToAnalyticHilbertCompletion level left)
          (cylinderToAnalyticHilbertCompletion level right) =
        cylinderToAnalyticHilbertCompletion level
          (cylinderL2Fold left right)

/--
Any completed Fold realization forces pointwise Fold to respect every PF
scale identification.  This theorem makes the remaining obstruction a
concrete finite coherence equation rather than an implicit assumption.
-/
theorem HilbertFoldRealization.refinement_compatibility
    (realization : HilbertFoldRealization)
    {source target : ℕ}
    (h : source ≤ target)
    (left right : AnalyticTowerObject source) :
    finiteNativeScaleOperator h
        (cylinderL2Fold left right) =
      cylinderL2Fold
        (finiteNativeScaleOperator h left)
        (finiteNativeScaleOperator h right) := by
  apply
    (cylinderToAnalyticHilbertCompletion target).injective
  calc
    cylinderToAnalyticHilbertCompletion target
        (finiteNativeScaleOperator h
          (cylinderL2Fold left right)) =
      cylinderToAnalyticHilbertCompletion source
        (cylinderL2Fold left right) := by
          simpa using
            cylinderToAnalyticHilbertCompletion_finiteNativeScaleOperator
              h (cylinderL2Fold left right)
    _ =
      realization.fold
        (cylinderToAnalyticHilbertCompletion source left)
        (cylinderToAnalyticHilbertCompletion source right) := by
          symm
          exact realization.finite_compatible source left right
    _ =
      realization.fold
        (cylinderToAnalyticHilbertCompletion target
          (finiteNativeScaleOperator h left))
        (cylinderToAnalyticHilbertCompletion target
          (finiteNativeScaleOperator h right)) := by
          rw [show
              cylinderToAnalyticHilbertCompletion target
                    (finiteNativeScaleOperator h left) =
                  cylinderToAnalyticHilbertCompletion source left by
                simpa using
                  cylinderToAnalyticHilbertCompletion_finiteNativeScaleOperator
                    h left]
          rw [show
              cylinderToAnalyticHilbertCompletion target
                    (finiteNativeScaleOperator h right) =
                  cylinderToAnalyticHilbertCompletion source right by
                simpa using
                  cylinderToAnalyticHilbertCompletion_finiteNativeScaleOperator
                    h right]
    _ =
      cylinderToAnalyticHilbertCompletion target
        (cylinderL2Fold
          (finiteNativeScaleOperator h left)
          (finiteNativeScaleOperator h right)) :=
      realization.finite_compatible target
        (finiteNativeScaleOperator h left)
        (finiteNativeScaleOperator h right)

/-! ## The packaged unified diagram -/

/--
The unified object records the canonical maps, not a claim that all carriers
are one undifferentiated ring.
-/
structure NativeUnifiedAnalyticEEP where
  padicToCanonical :
    Hat.PadicState 3 ≃ padicHierarchySystem.Branch
  canonicalToSource :
    padicHierarchySystem.Branch → hierarchySystem.Branch
  sourceToCompletion :
    hierarchySystem.Branch → HatCompleteEEP
  scalarLine :
    ℝ →+* NativeAnalyticCell
  cellToEnergy :
    NativeAnalyticCell ≃ₗ[ℝ] Hat.RealEnergySector
  finiteCell :
    (level : ℕ) →
      NativeAnalyticCell → AnalyticTowerObject level
  hilbertCell :
    (level : ℕ) →
      NativeAnalyticCell → AnalyticHilbertCompletion

/-- The canonical unified native EEP diagram supplied by this module. -/
def nativeUnifiedAnalyticEEP :
    NativeUnifiedAnalyticEEP where
  padicToCanonical := padicStateEquivHierarchyBranch
  canonicalToSource := padicBranchToSourceBranch
  sourceToCompletion := HatCompleteEEP.ofBranch
  scalarLine := nativeAnalyticScalar
  cellToEnergy := nativeAnalyticCellEnergyEquiv
  finiteCell := nativeAnalyticCellCylinder
  hilbertCell := nativeAnalyticCellInHilbert

@[simp]
theorem nativeUnifiedAnalyticEEP_padic_to_completion
    (state : Hat.PadicState 3) :
    nativeUnifiedAnalyticEEP.sourceToCompletion
        (nativeUnifiedAnalyticEEP.canonicalToSource
          (nativeUnifiedAnalyticEEP.padicToCanonical state)) =
      padicStateToSourceCompletion state :=
  rfl

@[simp]
theorem nativeUnifiedAnalyticEEP_hilbert_cell
    (level : ℕ)
    (cell : NativeAnalyticCell) :
    nativeUnifiedAnalyticEEP.hilbertCell level cell =
      cylinderToAnalyticHilbertCompletion level
        (nativeUnifiedAnalyticEEP.finiteCell level cell) :=
  rfl

end

end AnalyticEEP
end HatHull
end EEPRH
