import EEPRH.HatHull.CAPMinkowskiDeterminant
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Topology.Algebra.Group.Quotient

/-!
# The published CAP embedding is a topological rank-four lattice

The preceding CAP files construct the joint physical/internal Minkowski
embedding of the published integral basis

`(φ, 1, φξ, ξ)`

and prove that its real `4 × 4` basis matrix has determinant `15/4`.
This file turns those algebraic facts into the corresponding unconditional
topological statement:

* the four published columns form a real basis of `ℝ⁴`;
* their integral span is a genuine `IsZLattice ℝ`;
* it is exactly the additive subgroup called `capMinkowskiLattice` earlier;
* the quotient is a compact topological additive group.

No Hat-hull, cut-and-project, pure-point-spectrum, or maximal-equicontinuous-
factor identification is asserted.  Those dynamical identifications remain
separate from the lattice theorem proved here.
-/

namespace EEPRH
namespace HatHull
namespace CAPMinkowskiTopologicalLattice

open Module
open CAPMinkowskiTorus
open CAPMinkowskiDeterminant

noncomputable section

/-! ## The real basis and its integral span -/

/--
The real basis obtained by applying the nonsingular published Minkowski
matrix to the standard basis of `ℝ⁴`.
-/
def publishedMinkowskiRealBasis :
    Basis (Fin 4) ℝ CAPMinkowskiSpace :=
  (Pi.basisFun ℝ (Fin 4)).map
    publishedMinkowskiLinearEquiv

/--
The `i`-th vector of `publishedMinkowskiRealBasis` is exactly the Minkowski
image of the `i`-th published integral CAP generator.
-/
theorem publishedMinkowskiRealBasis_apply
    (index : Fin 4) :
    publishedMinkowskiRealBasis index =
      publishedMinkowskiMap (Pi.single index 1) := by
  rw [publishedMinkowskiRealBasis, Basis.map_apply]
  calc
    publishedMinkowskiLinearEquiv
        ((Pi.basisFun ℝ (Fin 4)) index) =
        fun row =>
          publishedMinkowskiBasisMatrix row index := by
      ext row
      rw [publishedMinkowskiLinearEquiv,
        Matrix.toLinearEquiv_apply]
      rw [Pi.basisFun_apply]
      change
        ((Matrix.toLin (Pi.basisFun ℝ (Fin 4))
          (Pi.basisFun ℝ (Fin 4)))
          publishedMinkowskiBasisMatrix)
            (Pi.single index 1) row = _
      rw [Matrix.toLin_eq_toLin']
      rw [Matrix.toLin'_apply]
      rw [Matrix.mulVec_single]
      simp
    _ =
        publishedMinkowskiMap
          (publishedIntegralBasisVector index) :=
      publishedMinkowskiBasisMatrix_column index
    _ =
        publishedMinkowskiMap
          (Pi.single index 1) := by
      congr 1

/-- The standard integer lattice inside the coordinate copy of `ℝ⁴`. -/
abbrev standardMinkowskiZLattice :
    Submodule ℤ CAPMinkowskiSpace :=
  Submodule.span ℤ
    (Set.range (Pi.basisFun ℝ (Fin 4)))

/--
The integral span of the four published Minkowski columns.

Because this is visibly the integer span of a real basis, Mathlib supplies
both its discrete topology and its full-rank `IsZLattice ℝ` instance.
-/
abbrev capMinkowskiZLattice :
    Submodule ℤ CAPMinkowskiSpace :=
  Submodule.span ℤ
    (Set.range publishedMinkowskiRealBasis)

/--
The published lattice is the image of the standard integer lattice under
the published real-linear Minkowski automorphism.
-/
theorem capMinkowskiZLattice_eq_map_standard :
    Submodule.map
        (publishedMinkowskiLinearEquiv.restrictScalars ℤ :
          CAPMinkowskiSpace →ₗ[ℤ] CAPMinkowskiSpace)
        standardMinkowskiZLattice =
      capMinkowskiZLattice := by
  exact
    ZSpan.map (Pi.basisFun ℝ (Fin 4))
      publishedMinkowskiLinearEquiv

/--
The induced integral-linear equivalence from the standard integer lattice
onto the published CAP Minkowski lattice.
-/
def standardToCAPMinkowskiZLattice :
    standardMinkowskiZLattice ≃ₗ[ℤ]
      capMinkowskiZLattice :=
  ((publishedMinkowskiLinearEquiv.restrictScalars ℤ).submoduleMap
      standardMinkowskiZLattice).trans
    (LinearEquiv.ofEq _ _
      capMinkowskiZLattice_eq_map_standard)

@[simp] theorem standardToCAPMinkowskiZLattice_coe
    (point : standardMinkowskiZLattice) :
    ((standardToCAPMinkowskiZLattice point :
        capMinkowskiZLattice) :
      CAPMinkowskiSpace) =
      publishedMinkowskiLinearEquiv point := by
  rfl

/-! ## Equality with the earlier concrete image -/

/--
The linear-map range of the published integral coordinate map is exactly
the integer span of the published real basis.
-/
theorem range_publishedMinkowskiMap_eq_capMinkowskiZLattice :
    LinearMap.range publishedMinkowskiMap.toIntLinearMap =
      capMinkowskiZLattice := by
  apply le_antisymm
  · rintro point ⟨coordinates, rfl⟩
    rw [show
      coordinates =
        ∑ index, coordinates index •
          Pi.single index 1 by
      ext coordinate
      simp [Pi.single_apply]]
    simp only [map_sum, map_zsmul]
    apply Submodule.sum_mem
    intro index _
    apply Submodule.smul_mem
    exact
      Submodule.subset_span
        ⟨index,
          publishedMinkowskiRealBasis_apply index⟩
  · apply Submodule.span_le.mpr
    rintro point ⟨index, rfl⟩
    refine ⟨Pi.single index 1, ?_⟩
    exact
      (publishedMinkowskiRealBasis_apply index).symm

/--
The new `Submodule ℤ ℝ⁴` lattice has precisely the same underlying additive
subgroup as the earlier range-defined `capMinkowskiLattice`.
-/
theorem capMinkowskiZLattice_toAddSubgroup :
    capMinkowskiZLattice.toAddSubgroup =
      capMinkowskiLattice := by
  ext point
  rw [←
    range_publishedMinkowskiMap_eq_capMinkowskiZLattice]
  constructor
  · rintro ⟨coordinates, rfl⟩
    exact ⟨coordinates, rfl⟩
  · rintro ⟨coordinates, rfl⟩
    exact ⟨coordinates, rfl⟩

theorem mem_capMinkowskiZLattice_iff
    (point : CAPMinkowskiSpace) :
    point ∈ capMinkowskiZLattice ↔
      ∃ coordinates : CAPPublishedCoordinates,
        point = publishedMinkowskiMap coordinates := by
  rw [←
    range_publishedMinkowskiMap_eq_capMinkowskiZLattice]
  constructor
  · rintro ⟨coordinates, rfl⟩
    exact ⟨coordinates, rfl⟩
  · rintro ⟨coordinates, rfl⟩
    exact ⟨coordinates, rfl⟩

/-! ## Genuine lattice properties -/

theorem capMinkowskiZLattice_discrete :
    DiscreteTopology capMinkowskiZLattice :=
  inferInstance

theorem capMinkowskiZLattice_isZLattice :
    IsZLattice ℝ capMinkowskiZLattice :=
  inferInstance

/-- The published integer lattice spans all four real Minkowski directions. -/
theorem capMinkowskiZLattice_fullRank :
    Submodule.span ℝ
        (capMinkowskiZLattice :
          Set CAPMinkowskiSpace) =
      ⊤ :=
  IsZLattice.span_top

/-- The integral rank is exactly four. -/
theorem capMinkowskiZLattice_rank :
    Module.finrank ℤ capMinkowskiZLattice = 4 := by
  rw [ZLattice.rank ℝ capMinkowskiZLattice]
  simp [CAPMinkowskiSpace]

/-- The concrete CAP Minkowski subgroup is closed in `ℝ⁴`. -/
theorem capMinkowskiLattice_isClosed :
    IsClosed
      (capMinkowskiLattice :
        Set CAPMinkowskiSpace) := by
  rw [← capMinkowskiZLattice_toAddSubgroup]
  exact AddSubgroup.isClosed_of_discrete

/-! ## The compact topological quotient -/

/--
The compact topological torus associated with the published CAP Minkowski
lattice.  This is the same underlying quotient as `CAPAlgebraicTorus`, now
equipped with the quotient topology.
-/
abbrev CAPMinkowskiTopologicalTorus :=
  CAPAlgebraicTorus

/-- The canonical quotient map to the compact CAP Minkowski torus. -/
def capMinkowskiTopologicalTorusMk :
    CAPMinkowskiSpace →+
      CAPMinkowskiTopologicalTorus :=
  capAlgebraicTorusMk

theorem capMinkowskiTopologicalTorusMk_surjective :
    Function.Surjective
      capMinkowskiTopologicalTorusMk :=
  QuotientAddGroup.mk_surjective

theorem capMinkowskiTopologicalTorusMk_continuous :
    Continuous capMinkowskiTopologicalTorusMk :=
  QuotientAddGroup.continuous_mk

theorem capMinkowskiTopologicalTorusMk_isOpenMap :
    IsOpenMap capMinkowskiTopologicalTorusMk :=
  QuotientAddGroup.isOpenMap_coe

/-- The quotient carries its canonical topological additive-group law. -/
theorem capMinkowskiTopologicalTorus_isTopologicalAddGroup :
    IsTopologicalAddGroup
      CAPMinkowskiTopologicalTorus :=
  inferInstance

/-- The closed-lattice quotient is a `T₁` space. -/
theorem capMinkowskiTopologicalTorus_t1Space :
    T1Space CAPMinkowskiTopologicalTorus := by
  letI :
      IsClosed
        (capMinkowskiLattice :
          Set CAPMinkowskiSpace) :=
    capMinkowskiLattice_isClosed
  infer_instance

/-- The concrete compact quotient is Hausdorff. -/
instance capMinkowskiTopologicalTorus_t2Space :
    T2Space CAPMinkowskiTopologicalTorus := by
  letI :
      IsClosed
        (capMinkowskiLattice :
          Set CAPMinkowskiSpace) :=
    capMinkowskiLattice_isClosed
  infer_instance

/-- In fact the closed normal quotient is regular, hence Hausdorff. -/
theorem capMinkowskiTopologicalTorus_t3Space :
    T3Space CAPMinkowskiTopologicalTorus := by
  letI :
      IsClosed
        (capMinkowskiLattice :
          Set CAPMinkowskiSpace) :=
    capMinkowskiLattice_isClosed
  infer_instance

/--
The quotient by the published CAP lattice is compact.

The proof is completely intrinsic to the full-rank lattice: the quotient
map is continuous, surjective, and periodic under
`capMinkowskiZLattice`; `IsZLattice.isCompact_range_of_periodic` therefore
makes its whole range compact.
-/
instance capMinkowskiTopologicalTorus_compactSpace :
    CompactSpace CAPMinkowskiTopologicalTorus := by
  rw [← isCompact_univ_iff]
  have hrange :
      Set.range
          (capMinkowskiTopologicalTorusMk :
            CAPMinkowskiSpace →
              CAPMinkowskiTopologicalTorus) =
        Set.univ :=
    Set.range_eq_univ.mpr
      capMinkowskiTopologicalTorusMk_surjective
  rw [← hrange]
  apply
    IsZLattice.isCompact_range_of_periodic
      capMinkowskiZLattice
      capMinkowskiTopologicalTorusMk
  · exact
      capMinkowskiTopologicalTorusMk_continuous
  · intro point period hperiod
    apply QuotientAddGroup.eq_iff_sub_mem.mpr
    rw [add_sub_cancel_left]
    rw [← capMinkowskiZLattice_toAddSubgroup]
    exact hperiod

theorem capMinkowskiTopologicalTorus_isCompact_univ :
    IsCompact
      (Set.univ :
        Set CAPMinkowskiTopologicalTorus) :=
  isCompact_univ

end

end CAPMinkowskiTopologicalLattice
end HatHull
end EEPRH
