import EEPRH.HatHull.CAPCutAndProjectDensity
import EEPRH.HatHull.CAPMinkowskiDualRealization

/-!
# Density of the canonical physical flow on the CAP Minkowski torus

The CAP cut-and-project lattice has dense internal projection.  This file
uses that exact theorem to prove the corresponding Kronecker statement:
the canonical physical `ℝ²` shift has dense image in the compact Minkowski
torus.

The proof is elementary and unconditional.  A physical point together with
the internal projection of a lattice point is dense in the joint
physical/internal space.  Modulo the lattice, that joint point is equal to
a purely physical point, so the physical orbit is dense in the quotient.

This result removes surjectivity as an independent obligation for a
nonempty equivariant CAP hull map: once a continuous equivariant map to the
canonical torus exists, its image contains one dense physical orbit.
It does not construct that hull map.
-/

namespace EEPRH
namespace HatHull
namespace CAPMinkowskiShiftDensity

open CAPCutAndProjectDensity
open CAPMinkowskiTorus
open CAPMinkowskiTopologicalLattice
open CAPMinkowskiDualRealization
open CAPTopologicalSpectrum

noncomputable section

/-! ## Recombining physical and internal coordinates -/

/-- Recombine an arbitrary physical pair and internal pair into `ℝ⁴`. -/
def physicalInternalJoin :
    (CAPProjectionPlane × CAPProjectionPlane) →+
      CAPMinkowskiSpace where
  toFun point :=
    ![point.1.1, point.1.2, point.2.1, point.2.2]
  map_zero' := by
    ext index
    fin_cases index <;> simp
  map_add' left right := by
    ext index
    fin_cases index <;> simp

theorem physicalInternalJoin_continuous :
    Continuous physicalInternalJoin := by
  change
    Continuous
      (fun point :
          CAPProjectionPlane × CAPProjectionPlane =>
        ![point.1.1, point.1.2,
          point.2.1, point.2.2])
  fun_prop

theorem physicalInternalJoin_surjective :
    Function.Surjective physicalInternalJoin := by
  intro point
  refine
    ⟨((point 0, point 1), (point 2, point 3)), ?_⟩
  ext index
  fin_cases index <;> rfl

/--
Keep an arbitrary physical pair and take the internal pair from a genuine
CAP lattice point.
-/
def physicalTimesLatticeInternal :
    CAPProjectionPlane × capMinkowskiZLattice →
      CAPProjectionPlane × CAPProjectionPlane :=
  Prod.map id
    capMinkowskiZLatticeInternalProjection

theorem physicalTimesLatticeInternal_denseRange :
    DenseRange physicalTimesLatticeInternal := by
  exact
    Function.surjective_id.denseRange.prodMap
      capMinkowskiZLatticeInternalProjection_denseRange

/--
Joint physical/internal representatives obtained from arbitrary physical
coordinates and the dense internal projection of the CAP lattice.
-/
def capJointApproximation :
    CAPProjectionPlane × capMinkowskiZLattice →
      CAPMinkowskiSpace :=
  physicalInternalJoin ∘
    physicalTimesLatticeInternal

theorem capJointApproximation_denseRange :
    DenseRange capJointApproximation := by
  exact
    DenseRange.comp
      physicalInternalJoin_surjective.denseRange
      physicalTimesLatticeInternal_denseRange
      physicalInternalJoin_continuous

/-! ## Reduction modulo the lattice to a purely physical point -/

/-- Convert pair coordinates into the `Fin 2 → ℝ` translation convention. -/
def projectionPairToTranslation :
    CAPProjectionPlane →+ TranslationPlane where
  toFun point := ![point.1, point.2]
  map_zero' := by
    ext index
    fin_cases index <;> simp
  map_add' left right := by
    ext index
    fin_cases index <;> simp

/--
The pure physical translation representing a joint approximation modulo
the CAP lattice.
-/
def reducedPhysicalTranslation
    (input :
      CAPProjectionPlane × capMinkowskiZLattice) :
    TranslationPlane :=
  projectionPairToTranslation
    (input.1 -
      capMinkowskiZLatticePhysicalProjection input.2)

theorem capJointApproximation_sub_physicalPlaneInclusion
    (input :
      CAPProjectionPlane × capMinkowskiZLattice) :
    capJointApproximation input -
        physicalPlaneInclusion
          (reducedPhysicalTranslation input) =
      (input.2 : CAPMinkowskiSpace) := by
  ext index
  fin_cases index <;>
    simp [capJointApproximation,
      physicalTimesLatticeInternal,
      physicalInternalJoin,
      reducedPhysicalTranslation,
      projectionPairToTranslation,
      physicalPlaneInclusion,
      capMinkowskiZLatticePhysicalProjection,
      capMinkowskiZLatticeInternalProjection,
      physicalMinkowskiProjection,
      internalMinkowskiProjection]

theorem capJointApproximation_torus_eq_canonicalShift
    (input :
      CAPProjectionPlane × capMinkowskiZLattice) :
    capMinkowskiTopologicalTorusMk
        (capJointApproximation input) =
      canonicalCAPMinkowskiTorusShift
        (reducedPhysicalTranslation input) := by
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  rw [capJointApproximation_sub_physicalPlaneInclusion]
  rw [← capMinkowskiZLattice_toAddSubgroup]
  exact input.2.property

/-! ## Dense physical orbit -/

/-- Dense family of torus points used to witness physical-orbit density. -/
def capJointApproximationTorus :
    CAPProjectionPlane × capMinkowskiZLattice →
      CAPMinkowskiTopologicalTorus :=
  capMinkowskiTopologicalTorusMk ∘
    capJointApproximation

theorem capJointApproximationTorus_denseRange :
    DenseRange capJointApproximationTorus := by
  exact
    DenseRange.comp
      capMinkowskiTopologicalTorusMk_surjective.denseRange
      capJointApproximation_denseRange
      capMinkowskiTopologicalTorusMk_continuous

/--
The canonical physical `ℝ²` translation subgroup is dense in the compact
CAP Minkowski torus.
-/
theorem canonicalCAPMinkowskiTorusShift_denseRange :
    DenseRange canonicalCAPMinkowskiTorusShift := by
  apply capJointApproximationTorus_denseRange.mono
  rintro point ⟨input, rfl⟩
  refine
    ⟨reducedPhysicalTranslation input, ?_⟩
  exact
    (capJointApproximation_torus_eq_canonicalShift
      input).symm

/-! ## Surjectivity of every nonempty equivariant compact-hull map -/

theorem canonicalCAPMinkowskiTorusShift_add_denseRange
    (origin : CAPMinkowskiTopologicalTorus) :
    DenseRange
      (fun translation =>
        canonicalCAPMinkowskiTorusShift translation +
          origin) := by
  have hsurjective :
      Function.Surjective
        (fun point :
            CAPMinkowskiTopologicalTorus =>
          point + origin) := by
    intro target
    refine ⟨target - origin, ?_⟩
    abel
  have hcontinuous :
      Continuous
        (fun point :
            CAPMinkowskiTopologicalTorus =>
          point + origin) :=
    continuous_id.add continuous_const
  exact
    DenseRange.comp
      hsurjective.denseRange
      canonicalCAPMinkowskiTorusShift_denseRange
      hcontinuous

/--
Any continuous equivariant map from a nonempty compact space to the CAP
Minkowski torus is automatically onto.  Surjectivity need not be proved
again when constructing the concrete CAP hull factor.
-/
theorem continuous_equivariant_map_surjective
    {Hull : Type*}
    [TopologicalSpace Hull]
    [CompactSpace Hull]
    [Nonempty Hull]
    (translate : TranslationPlane → Hull → Hull)
    (factor :
      Hull → CAPMinkowskiTopologicalTorus)
    (continuousFactor : Continuous factor)
    (equivariant :
      ∀ translation tiling,
        factor (translate translation tiling) =
          canonicalCAPMinkowskiTorusShift translation +
            factor tiling) :
    Function.Surjective factor := by
  let base : Hull := Classical.choice inferInstance
  have horbitDense :
      DenseRange
        (fun translation =>
          canonicalCAPMinkowskiTorusShift translation +
            factor base) :=
    canonicalCAPMinkowskiTorusShift_add_denseRange
      (factor base)
  have horbitSubset :
      Set.range
          (fun translation =>
            canonicalCAPMinkowskiTorusShift translation +
              factor base) ⊆
        Set.range factor := by
    rintro point ⟨translation, rfl⟩
    refine ⟨translate translation base, ?_⟩
    exact equivariant translation base
  have hfactorDense :
      Dense (Set.range factor) :=
    horbitDense.mono horbitSubset
  have hfactorCompact :
      IsCompact (Set.range factor) := by
    rw [← Set.image_univ]
    exact isCompact_univ.image continuousFactor
  have hfactorClosed :
      IsClosed (Set.range factor) :=
    hfactorCompact.isClosed
  apply Set.range_eq_univ.mp
  rw [← hfactorClosed.closure_eq,
    hfactorDense.closure_eq]

/--
Package a continuous equivariant map as the exact CAP topological factor.
The dense canonical torus flow supplies the formerly separate surjectivity
field.
-/
def canonicalCAPTopologicalFactorOfEquivariantMap
    {Hull : Type*}
    [TopologicalSpace Hull]
    [CompactSpace Hull]
    [Nonempty Hull]
    (translate : TranslationPlane → Hull → Hull)
    (translateZero :
      ∀ tiling, translate 0 tiling = tiling)
    (translateAdd :
      ∀ left right tiling,
        translate (left + right) tiling =
          translate left (translate right tiling))
    (continuousTranslate :
      Continuous
        (fun input : TranslationPlane × Hull =>
          translate input.1 input.2))
    (factor :
      Hull → CAPMinkowskiTopologicalTorus)
    (continuousFactor : Continuous factor)
    (equivariant :
      ∀ translation tiling,
        factor (translate translation tiling) =
          canonicalCAPMinkowskiTorusShift translation +
            factor tiling) :
    CAPTopologicalFactor Hull
      CAPMinkowskiTopologicalTorus where
  translate := translate
  translate_zero := translateZero
  translate_add := translateAdd
  continuous_translate := continuousTranslate
  torusShift := canonicalCAPMinkowskiTorusShift
  continuous_torusShift :=
    canonicalCAPMinkowskiTorusShift_continuous
  factor := factor
  continuous_factor := continuousFactor
  factor_surjective :=
    continuous_equivariant_map_surjective
      translate factor continuousFactor equivariant
  factor_equivariant := equivariant

end

end CAPMinkowskiShiftDensity
end HatHull
end EEPRH
