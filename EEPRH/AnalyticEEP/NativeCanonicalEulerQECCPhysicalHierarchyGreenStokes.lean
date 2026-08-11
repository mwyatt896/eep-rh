import EEPRH.AnalyticEEP.NativeCanonicalEulerQECCPhysicalRoleScaleStokesBoundary
import EEPRH.HatHull.CAPQECCPhysicalHBacktrackHierarchy

/-!
# Finite physical hierarchy Green--Stokes on the QECC Hat seam

The physical QECC certificate supplies one oriented Hat seam and its coherent
ordered refinement through the stationary `H` hierarchy.  This file adds the
finite cellular calculus on that hierarchy.  It is deliberately independent
of a spectral parameter: a current is simply a Hilbert-valued potential on
successive physical collars, and its differential is the difference across
one refinement collar.

The main theorem is the exact finite summation-by-parts identity.  Its
self-pairing has a nonnegative Dirichlet energy.  The final section inserts
the canonical tile-native Euler collar current and proves that its first
terminal Dirichlet/normal trace is exactly the already compiled Fold scale
port.  The calculation also retains the parent/source trace.  It does not
erase that trace or declare it to be an Xi boundary; doing either would be
the still-required theta-source routing theorem.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCanonicalEulerQECCPhysicalHierarchyGreenStokes

open scoped BigOperators RealInnerProductSpace
open CAPQECCPhysicalHBacktrackHierarchy
open NativeCanonicalEulerAnalyticFoldSignedGreen
open NativeCanonicalEulerQECCPhysicalRoleScaleStokesBoundary
open NativeCanonicalEulerQECCPhysicalRoleScaleIncidence
open NativeCanonicalEulerSameCurrentFoldGreen
open NativeCanonicalEulerTileCarrier
open NativeEulerCAPAugmentedSignedGreen
open NativeEulerCAPScaleCollarGreenFactorization
open NativeSpectralHatCoupling

noncomputable section

/-! ## Parameter-independent finite hierarchy complex -/

/-- A Hilbert-valued potential on the physical refinement collars. -/
abbrev PhysicalHierarchyPotential (H : Type*) := ℕ → H

/-- Oriented collar differential from scale `level` to `level + 1`. -/
def physicalHierarchyDifferential
    {H : Type*} [AddGroup H]
    (potential : PhysicalHierarchyPotential H) (level : ℕ) : H :=
  potential (level + 1) - potential level

/-- The inward-oriented version, used by the corrected Fold scale port. -/
def physicalHierarchyInwardDifferential
    {H : Type*} [AddGroup H]
    (potential : PhysicalHierarchyPotential H) (level : ℕ) : H :=
  potential level - potential (level + 1)

@[simp]
theorem physicalHierarchyInwardDifferential_eq_neg
    {H : Type*} [AddGroup H]
    (potential : PhysicalHierarchyPotential H) (level : ℕ) :
    physicalHierarchyInwardDifferential potential level =
      -physicalHierarchyDifferential potential level := by
  simp [physicalHierarchyInwardDifferential,
    physicalHierarchyDifferential]

/-- Bilinear Dirichlet energy on the first `depth + 1` physical collars. -/
def physicalHierarchyDirichletPairing
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (left right : PhysicalHierarchyPotential H) (depth : ℕ) : ℝ :=
  ∑ level ∈ Finset.range (depth + 1),
    inner ℝ (physicalHierarchyDifferential left level)
      (physicalHierarchyDifferential right level)

/-- Exterior Green trace of a finite hierarchy interval. -/
def physicalHierarchyExteriorGreen
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (left right : PhysicalHierarchyPotential H) (depth : ℕ) : ℝ :=
  inner ℝ (left (depth + 1))
      (physicalHierarchyDifferential right depth) -
    inner ℝ (left 0) (physicalHierarchyDifferential right 0)

/-- Interior divergence contribution after grouping adjacent collar rows. -/
def physicalHierarchyInteriorGreen
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (left right : PhysicalHierarchyPotential H) (depth : ℕ) : ℝ :=
  ∑ level ∈ Finset.range depth,
    inner ℝ (left (level + 1))
      (physicalHierarchyDifferential right level -
        physicalHierarchyDifferential right (level + 1))

@[simp]
theorem physicalHierarchyDirichletPairing_succ
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (left right : PhysicalHierarchyPotential H) (depth : ℕ) :
    physicalHierarchyDirichletPairing left right (depth + 1) =
      physicalHierarchyDirichletPairing left right depth +
        inner ℝ (physicalHierarchyDifferential left (depth + 1))
          (physicalHierarchyDifferential right (depth + 1)) := by
  simp [physicalHierarchyDirichletPairing, Finset.sum_range_succ]

@[simp]
theorem physicalHierarchyInteriorGreen_succ
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (left right : PhysicalHierarchyPotential H) (depth : ℕ) :
    physicalHierarchyInteriorGreen left right (depth + 1) =
      physicalHierarchyInteriorGreen left right depth +
        inner ℝ (left (depth + 1))
          (physicalHierarchyDifferential right depth -
            physicalHierarchyDifferential right (depth + 1)) := by
  simp [physicalHierarchyInteriorGreen, Finset.sum_range_succ]

/--
Finite physical Green--Stokes.  The proof is induction over actual hierarchy
collars; every newly exposed row is paired once with the preceding terminal
row.  No Euler, Xi, multiplier, or zero premise occurs.
-/
theorem physicalHierarchy_greenStokes
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (left right : PhysicalHierarchyPotential H) (depth : ℕ) :
    physicalHierarchyDirichletPairing left right depth =
      physicalHierarchyExteriorGreen left right depth +
        physicalHierarchyInteriorGreen left right depth := by
  induction depth with
  | zero =>
      simp [physicalHierarchyDirichletPairing,
        physicalHierarchyExteriorGreen, physicalHierarchyInteriorGreen,
        physicalHierarchyDifferential, inner_sub_left]
  | succ depth ih =>
      rw [physicalHierarchyDirichletPairing_succ,
        physicalHierarchyInteriorGreen_succ]
      rw [ih]
      simp only [physicalHierarchyExteriorGreen,
        physicalHierarchyDifferential,
        inner_sub_left, inner_sub_right]
      ring

/-- Positive self-energy of the finite physical hierarchy differential. -/
def physicalHierarchyDirichletEnergy
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (potential : PhysicalHierarchyPotential H) (depth : ℕ) : ℝ :=
  ∑ level ∈ Finset.range (depth + 1),
    ‖physicalHierarchyDifferential potential level‖ ^ 2

/-- The bilinear self-pairing is the positive norm-square energy. -/
theorem physicalHierarchyDirichletPairing_self
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (potential : PhysicalHierarchyPotential H) (depth : ℕ) :
    physicalHierarchyDirichletPairing potential potential depth =
      physicalHierarchyDirichletEnergy potential depth := by
  apply Finset.sum_congr rfl
  intro level hlevel
  rw [real_inner_self_eq_norm_sq]

/-- The finite physical Dirichlet energy is nonnegative. -/
theorem physicalHierarchyDirichletEnergy_nonnegative
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (potential : PhysicalHierarchyPotential H) (depth : ℕ) :
    0 ≤ physicalHierarchyDirichletEnergy potential depth := by
  exact Finset.sum_nonneg fun level _ => sq_nonneg _

/-! ## Canonical same-current hierarchy potential -/

/--
The carrier-owned collar transported through the Hat hierarchy.  The only
multiplier is the one already fixed by the carrier indices; there is no free
spectral scaling argument.
-/
def carrierPhysicalHierarchyPotential
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) :
    PhysicalHierarchyPotential SpectralHatHilbert :=
  fun level =>
    (carrierHierarchyMultiplier carrier ^ level) •
      carrierCollarMode carrier

@[simp]
theorem carrierPhysicalHierarchyPotential_zero
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) :
    carrierPhysicalHierarchyPotential carrier 0 =
      carrierCollarMode carrier := by
  simp [carrierPhysicalHierarchyPotential]

@[simp]
theorem carrierPhysicalHierarchyPotential_one
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) :
    carrierPhysicalHierarchyPotential carrier 1 =
      carrierScaleCollarVisibleMode carrier := by
  simp [carrierPhysicalHierarchyPotential,
    carrierScaleCollarVisibleMode, scalarScaleCollarVisible,
    carrierHierarchyMultiplier, analyticScaleCollarVisibleMode]

/-- The first inward hierarchy differential is the Fold-derived detail. -/
theorem carrierPhysicalHierarchyInwardDifferential_zero
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) :
    physicalHierarchyInwardDifferential
        (carrierPhysicalHierarchyPotential carrier) 0 =
      carrierScaleFiniteDifferenceBoundaryMode carrier := by
  rw [physicalHierarchyInwardDifferential,
    carrierPhysicalHierarchyPotential_zero,
    carrierPhysicalHierarchyPotential_one,
    carrierScaleFiniteDifferenceBoundaryMode_eq_detail]
  simp [carrierScaleCollarDetailMode, scalarScaleCollarDetail,
    carrierScaleCollarVisibleMode, analyticScaleCollarVisibleMode,
    scalarScaleCollarVisible, carrierHierarchyMultiplier, sub_smul]

/-- The corrected scale port is exactly the terminal value/inward-normal
trace of the first physical hierarchy collar. -/
theorem carrierFoldScalePort_eq_physicalHierarchyTrace
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) :
    (carrierFoldScaleCollarBoundaryPort carrier).value =
        carrierPhysicalHierarchyPotential carrier 1 ∧
      (carrierFoldScaleCollarBoundaryPort carrier).normalFlux =
        physicalHierarchyInwardDifferential
          (carrierPhysicalHierarchyPotential carrier) 0 := by
  constructor
  · exact carrierPhysicalHierarchyPotential_one carrier |>.symm
  · rw [carrierFoldScaleCollarBoundaryPort]
    exact carrierPhysicalHierarchyInwardDifferential_zero carrier |>.symm

/-- The first terminal Green trace is precisely half of the corrected scale
flux.  The factor two is the project's signed-boundary convention. -/
theorem carrierPhysicalHierarchy_terminalGreen_eq_scaleFlux_half
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) :
    inner ℝ
        (carrierPhysicalHierarchyPotential carrier 1)
        (physicalHierarchyInwardDifferential
          (carrierPhysicalHierarchyPotential carrier) 0) =
      signedGreenFlux (carrierFoldScaleCollarBoundaryPort carrier) / 2 := by
  obtain ⟨hvalue, hnormal⟩ :=
    carrierFoldScalePort_eq_physicalHierarchyTrace carrier
  unfold signedGreenFlux
  rw [hvalue, hnormal]
  ring

/--
One-cell physical Green identity on the canonical same-current hierarchy.
It displays the exact positive interior energy and, crucially, the retained
parent/source trace.  This is the finite term that the theta/CAP router must
identify and telescope; it is not silently discarded.
-/
theorem carrierPhysicalHierarchy_oneCellGreen
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) :
    signedGreenFlux (carrierFoldScaleCollarBoundaryPort carrier) =
      2 * inner ℝ
          (carrierPhysicalHierarchyPotential carrier 0)
          (physicalHierarchyInwardDifferential
            (carrierPhysicalHierarchyPotential carrier) 0) -
        2 * physicalHierarchyDirichletEnergy
          (carrierPhysicalHierarchyPotential carrier) 0 := by
  have hterminal :=
    carrierPhysicalHierarchy_terminalGreen_eq_scaleFlux_half carrier
  have hflux :
      signedGreenFlux (carrierFoldScaleCollarBoundaryPort carrier) =
        2 * inner ℝ
          (carrierPhysicalHierarchyPotential carrier 1)
          (physicalHierarchyInwardDifferential
            (carrierPhysicalHierarchyPotential carrier) 0) := by
    linarith
  rw [hflux]
  simp only [physicalHierarchyDirichletEnergy,
    physicalHierarchyDifferential,
    physicalHierarchyInwardDifferential]
  simp only [Finset.sum_range_one, zero_add]
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_sub_left, inner_sub_right]
  ring

/-! ## Closed provenance certificate -/

/-- The finite physical chain, its positive metric, and its QECC hierarchy
provenance are constructed without any spectral-selection premise. -/
structure QECCPhysicalHierarchyGreenStokesCertificate : Prop where
  hierarchy : QECCPhysicalHBacktrackHierarchySeedCertificate
  greenStokes :
    ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      (left right : PhysicalHierarchyPotential H) (depth : ℕ),
      physicalHierarchyDirichletPairing left right depth =
        physicalHierarchyExteriorGreen left right depth +
          physicalHierarchyInteriorGreen left right depth
  energyNonnegative :
    ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      (potential : PhysicalHierarchyPotential H) (depth : ℕ),
      0 ≤ physicalHierarchyDirichletEnergy potential depth

/-- Closed construction of the finite physical hierarchy calculus. -/
theorem qecCPhysicalHierarchyGreenStokesCertificate :
    QECCPhysicalHierarchyGreenStokesCertificate where
  hierarchy := qecCPhysicalHBacktrackHierarchySeedCertificate
  greenStokes := physicalHierarchy_greenStokes
  energyNonnegative := physicalHierarchyDirichletEnergy_nonnegative

end

end NativeCanonicalEulerQECCPhysicalHierarchyGreenStokes
end AnalyticEEP
end HatHull
end EEPRH
