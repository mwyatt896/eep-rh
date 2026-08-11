import EEPRH.AnalyticEEP.NativeContinuousThetaNormalizedSourceBoundaryAudit
import EEPRH.AnalyticEEP.NativeContinuousThetaPositivePortBoundaryMaps

/-!
# Oriented cancellation and the neutral-source quotient audit

The normalized theta source is nonzero on each individual boundary copy.
The Hat/CAP carrier, however, has two oppositely oriented chiral copies.  The
first part of this file records the correct signed Green cancellation: equal
lower and upper traces cancel in the *oriented difference* even though the
source cross-flux on either copy is nonzero.

The second part tests the proposed next step of quotienting the common source
direction.  The authenticated three-role source connection couples source to
reservoir and reservoir to visible.  For nonzero primitive pair derivative,
the orbit of the source basis therefore spans the entire visible/source/
reservoir fibre.  Any invariant quotient that kills the source direction
also kills the visible arithmetic coordinate.

This is an acceptance audit, not a negative statement about every possible
Hat/CAP relation.  It proves exactly that the current three-role connection
supports oriented Green cancellation but does not support a nontrivial
operator quotient by its source orbit.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeContinuousThetaOrientedSourceQuotientAudit

open NativeContinuousThetaNormalizedSourceBoundaryAudit
open NativeContinuousThetaNormalizedSourceRelation
open NativeContinuousThetaSourceExtendedGreenAudit
open NativeContinuousThetaCAPHilbertCarrier
open NativeContinuousThetaSourceCouplingLift
open NativeHedenmalmThetaGaugeCandidate

noncomputable section

/-! ## The correct chiral cancellation law -/

/-- Lower-minus-upper oriented source flux.  The sign is supplied by the
opposite boundary orientations, not by changing the normalized source on
either copy. -/
def orientedNormalizedSourceCrossFlux
    (lowerLeft lowerSourceLeft lowerRight lowerSourceRight
      upperLeft upperSourceLeft upperRight upperSourceRight : ℂ) : ℂ :=
  normalizedSourceCrossFlux
      lowerLeft lowerSourceLeft lowerRight lowerSourceRight -
    normalizedSourceCrossFlux
      upperLeft upperSourceLeft upperRight upperSourceRight

/-- Equal lower and upper traces cancel their source term in the oriented
Green ledger.  Notice that neither individual source flux must vanish. -/
theorem orientedNormalizedSourceCrossFlux_eq_zero_of_closed
    (lowerLeft lowerSourceLeft lowerRight lowerSourceRight
      upperLeft upperSourceLeft upperRight upperSourceRight : ℂ)
    (hleft : upperLeft = lowerLeft)
    (hsourceLeft : upperSourceLeft = lowerSourceLeft)
    (hright : upperRight = lowerRight)
    (hsourceRight : upperSourceRight = lowerSourceRight) :
    orientedNormalizedSourceCrossFlux
        lowerLeft lowerSourceLeft lowerRight lowerSourceRight
        upperLeft upperSourceLeft upperRight upperSourceRight = 0 := by
  subst upperLeft
  subst upperSourceLeft
  subst upperRight
  subst upperSourceRight
  exact sub_self _

/-- The central unit source illustrates the distinction: each copy has
nonzero flux, while their oppositely oriented pair has zero total flux. -/
theorem oriented_unit_source_cancels_although_each_copy_nonzero :
    normalizedSourceCrossFlux 1 1 1 1 ≠ 0 ∧
      orientedNormalizedSourceCrossFlux 1 1 1 1 1 1 1 1 = 0 := by
  constructor
  · norm_num [normalizedSourceCrossFlux]
  · exact orientedNormalizedSourceCrossFlux_eq_zero_of_closed
      1 1 1 1 1 1 1 1 rfl rfl rfl rfl

/-- Lower-minus-upper Green defect after the affine source has been removed
from the bulk state but retained in the oriented port ledger. -/
def orientedErasedSourceReservoirGreenDefectJet
    (lowerLeft lowerLeftFirst lowerLeftSource
      lowerRight lowerRightFirst lowerRightSource
      upperLeft upperLeftFirst upperLeftSource
      upperRight upperRightFirst upperRightSource : ℂ) : ℂ :=
  erasedSourceReservoirGreenDefectJet
      lowerLeft lowerLeftFirst lowerLeftSource
      lowerRight lowerRightFirst lowerRightSource -
    erasedSourceReservoirGreenDefectJet
      upperLeft upperLeftFirst upperLeftSource
      upperRight upperRightFirst upperRightSource

/-- Matching lower-minus-upper first-order boundary derivative. -/
def orientedFirstOrderBoundaryDerivativeJet
    (lowerLeft lowerLeftFirst lowerRight lowerRightFirst
      upperLeft upperLeftFirst upperRight upperRightFirst : ℂ) : ℂ :=
  firstOrderBoundaryDerivativeJet
      lowerLeft lowerLeftFirst lowerRight lowerRightFirst -
    firstOrderBoundaryDerivativeJet
      upperLeft upperLeftFirst upperRight upperRightFirst

/-- A closed oriented pair has a pure boundary Green identity even after the
source is removed from the positive bulk coordinate. -/
theorem orientedErasedSourceGreen_eq_boundary_of_closed
    (lowerLeft lowerLeftFirst lowerLeftSource
      lowerRight lowerRightFirst lowerRightSource
      upperLeft upperLeftFirst upperLeftSource
      upperRight upperRightFirst upperRightSource : ℂ)
    (hleft : upperLeft = lowerLeft)
    (hleftFirst : upperLeftFirst = lowerLeftFirst)
    (hleftSource : upperLeftSource = lowerLeftSource)
    (hright : upperRight = lowerRight)
    (hrightFirst : upperRightFirst = lowerRightFirst)
    (hrightSource : upperRightSource = lowerRightSource) :
    orientedErasedSourceReservoirGreenDefectJet
        lowerLeft lowerLeftFirst lowerLeftSource
        lowerRight lowerRightFirst lowerRightSource
        upperLeft upperLeftFirst upperLeftSource
        upperRight upperRightFirst upperRightSource =
      orientedFirstOrderBoundaryDerivativeJet
        lowerLeft lowerLeftFirst lowerRight lowerRightFirst
        upperLeft upperLeftFirst upperRight upperRightFirst := by
  subst upperLeft
  subst upperLeftFirst
  subst upperLeftSource
  subst upperRight
  subst upperRightFirst
  subst upperRightSource
  simp [orientedErasedSourceReservoirGreenDefectJet,
    orientedFirstOrderBoundaryDerivativeJet]

/-- A native centered-Xi zero closes the normalized coordinate, derivative,
and source jets pointwise. -/
theorem normalizedTheta_jets_eq_of_centeredXi
    (alpha : ℂ) (hzero : centeredXiEEP alpha = 0) (x : ℝ) :
    normalizedThetaUpperCoordinate alpha x =
        normalizedThetaCoordinate alpha x ∧
      deriv (normalizedThetaUpperCoordinate alpha) x =
        deriv (normalizedThetaCoordinate alpha) x ∧
      normalizedThetaUpperSource alpha x =
        normalizedThetaSource alpha x := by
  have htrace := normalizedThetaBoundaryTrace_eq_of_centeredXi
    alpha x hzero
  have hcoordinate :
      normalizedThetaUpperCoordinate alpha x =
        normalizedThetaCoordinate alpha x := by
    exact congrArg Prod.fst htrace
  have hsource :
      normalizedThetaUpperSource alpha x =
        normalizedThetaSource alpha x := by
    exact congrArg Prod.snd htrace
  have hcoordinateFun :
      normalizedThetaUpperCoordinate alpha =
        normalizedThetaCoordinate alpha := by
    funext y
    exact congrArg Prod.fst
      (normalizedThetaBoundaryTrace_eq_of_centeredXi alpha y hzero)
  have hderivative :
      deriv (normalizedThetaUpperCoordinate alpha) x =
        deriv (normalizedThetaCoordinate alpha) x := by
    rw [hcoordinateFun]
  exact ⟨hcoordinate, hderivative, hsource⟩

/-- The actual normalized theta profiles at any two native centered-Xi zeros
satisfy the oriented pure-boundary Green identity pointwise.  This is the
surviving finite chiral relation; it uses no source-companion equation. -/
theorem normalizedTheta_orientedGreen_of_centeredXi
    (leftAlpha rightAlpha : ℂ)
    (hleftZero : centeredXiEEP leftAlpha = 0)
    (hrightZero : centeredXiEEP rightAlpha = 0)
    (x : ℝ) :
    orientedErasedSourceReservoirGreenDefectJet
        (normalizedThetaCoordinate leftAlpha x)
        (deriv (normalizedThetaCoordinate leftAlpha) x)
        (normalizedThetaSource leftAlpha x)
        (normalizedThetaCoordinate rightAlpha x)
        (deriv (normalizedThetaCoordinate rightAlpha) x)
        (normalizedThetaSource rightAlpha x)
        (normalizedThetaUpperCoordinate leftAlpha x)
        (deriv (normalizedThetaUpperCoordinate leftAlpha) x)
        (normalizedThetaUpperSource leftAlpha x)
        (normalizedThetaUpperCoordinate rightAlpha x)
        (deriv (normalizedThetaUpperCoordinate rightAlpha) x)
        (normalizedThetaUpperSource rightAlpha x) =
      orientedFirstOrderBoundaryDerivativeJet
        (normalizedThetaCoordinate leftAlpha x)
        (deriv (normalizedThetaCoordinate leftAlpha) x)
        (normalizedThetaCoordinate rightAlpha x)
        (deriv (normalizedThetaCoordinate rightAlpha) x)
        (normalizedThetaUpperCoordinate leftAlpha x)
        (deriv (normalizedThetaUpperCoordinate leftAlpha) x)
        (normalizedThetaUpperCoordinate rightAlpha x)
        (deriv (normalizedThetaUpperCoordinate rightAlpha) x) := by
  obtain ⟨hleft, hleftFirst, hleftSource⟩ :=
    normalizedTheta_jets_eq_of_centeredXi leftAlpha hleftZero x
  obtain ⟨hright, hrightFirst, hrightSource⟩ :=
    normalizedTheta_jets_eq_of_centeredXi rightAlpha hrightZero x
  exact orientedErasedSourceGreen_eq_boundary_of_closed
    _ _ _ _ _ _ _ _ _ _ _ _
    hleft hleftFirst hleftSource hright hrightFirst hrightSource

/-- The same oriented cancellation holds on an arbitrary duplicated jet,
with no transport, zero, or spectral premise.  Therefore the signed closed
ledger is a valid boundary cancellation law but, by itself, is degenerate as
a positive spectral test. -/
theorem orientedErasedSourceGreen_diagonal_eq_zero
    (left leftFirst leftSource right rightFirst rightSource : ℂ) :
    orientedErasedSourceReservoirGreenDefectJet
        left leftFirst leftSource right rightFirst rightSource
        left leftFirst leftSource right rightFirst rightSource = 0 ∧
      orientedFirstOrderBoundaryDerivativeJet
        left leftFirst right rightFirst
        left leftFirst right rightFirst = 0 := by
  simp [orientedErasedSourceReservoirGreenDefectJet,
    orientedFirstOrderBoundaryDerivativeJet]

/-- In particular, a freely chosen nonreal spectral parameter can be inserted
into an algebraic duplicated transport jet while the oriented ledger still
vanishes.  This prevents the signed cancellation alone from being used as a
positive Hilbert--Polya argument. -/
theorem nonreal_duplicated_transport_still_has_zero_orientedLedger :
    let alpha : ℂ := Complex.I
    let value : ℂ := 1
    let source : ℂ := 1
    let valueFirst : ℂ := -Complex.I * alpha * value + source
    alpha.im ≠ 0 ∧
      orientedErasedSourceReservoirGreenDefectJet
        value valueFirst source value valueFirst source
        value valueFirst source value valueFirst source = 0 := by
  dsimp
  constructor
  · norm_num
  · simpa using (orientedErasedSourceGreen_diagonal_eq_zero
      1 (-Complex.I * Complex.I + 1) 1
      1 (-Complex.I * Complex.I + 1) 1).1

/-! ## The invariant-source quotient test -/

/-- Visible-coordinate basis vector. -/
def visibleRoleBasis : ContinuousThetaRoleFiber :=
  WithLp.toLp 2 ![1, 0, 0]

/-- Normalized affine-source basis vector. -/
def sourceRoleBasis : ContinuousThetaRoleFiber :=
  WithLp.toLp 2 ![0, 1, 0]

/-- Reservoir-coordinate basis vector. -/
def reservoirRoleBasis : ContinuousThetaRoleFiber :=
  WithLp.toLp 2 ![0, 0, 1]

@[simp] theorem thetaSourceConnection_sourceRoleBasis
    (pairDerivative : ℝ) :
    thetaSourceConnectionRoleFiber pairDerivative sourceRoleBasis =
      Complex.I • reservoirRoleBasis := by
  apply PiLp.ext
  intro index
  fin_cases index <;>
    simp [thetaSourceConnectionRoleFiber, sourceRoleBasis,
      reservoirRoleBasis]

@[simp] theorem thetaSourceConnection_reservoirRoleBasis
    (pairDerivative : ℝ) :
    thetaSourceConnectionRoleFiber pairDerivative reservoirRoleBasis =
      (Complex.I * ((pairDerivative : ℂ) / 2)) • visibleRoleBasis -
        Complex.I • sourceRoleBasis := by
  apply PiLp.ext
  intro index
  fin_cases index <;>
    simp [thetaSourceConnectionRoleFiber, visibleRoleBasis,
      sourceRoleBasis, reservoirRoleBasis]

@[simp] theorem thetaSourceConnection_visibleRoleBasis
    (pairDerivative : ℝ) :
    thetaSourceConnectionRoleFiber pairDerivative visibleRoleBasis =
      (-Complex.I * ((pairDerivative : ℂ) / 2)) • reservoirRoleBasis := by
  apply PiLp.ext
  intro index
  fin_cases index <;>
    simp [thetaSourceConnectionRoleFiber, visibleRoleBasis,
      reservoirRoleBasis]

/-- Exact second source-orbit vector. -/
theorem thetaSourceConnection_sq_sourceRoleBasis
    (pairDerivative : ℝ) :
    thetaSourceConnectionRoleFiber pairDerivative
        (thetaSourceConnectionRoleFiber pairDerivative sourceRoleBasis) =
      (-(pairDerivative : ℂ) / 2) • visibleRoleBasis + sourceRoleBasis := by
  apply PiLp.ext
  intro index
  fin_cases index <;>
    simp [thetaSourceConnectionRoleFiber, visibleRoleBasis,
      sourceRoleBasis]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- The source direction and its first two authenticated connection images. -/
def sourceOrbitSubmodule (pairDerivative : ℝ) :
    Submodule ℂ ContinuousThetaRoleFiber :=
  Submodule.span ℂ {
    sourceRoleBasis,
    thetaSourceConnectionRoleFiber pairDerivative sourceRoleBasis,
    thetaSourceConnectionRoleFiber pairDerivative
      (thetaSourceConnectionRoleFiber pairDerivative sourceRoleBasis)}

theorem sourceRoleBasis_mem_sourceOrbitSubmodule
    (pairDerivative : ℝ) :
    sourceRoleBasis ∈ sourceOrbitSubmodule pairDerivative := by
  apply Submodule.subset_span
  simp

theorem reservoirRoleBasis_mem_sourceOrbitSubmodule
    (pairDerivative : ℝ) :
    reservoirRoleBasis ∈ sourceOrbitSubmodule pairDerivative := by
  have himage :
      thetaSourceConnectionRoleFiber pairDerivative sourceRoleBasis ∈
        sourceOrbitSubmodule pairDerivative := by
    apply Submodule.subset_span
    simp
  rw [thetaSourceConnection_sourceRoleBasis] at himage
  have hscaled := (sourceOrbitSubmodule pairDerivative).smul_mem
    (-Complex.I) himage
  rw [smul_smul] at hscaled
  have hscalar : (-Complex.I) * Complex.I = (1 : ℂ) := by
    rw [neg_mul, Complex.I_mul_I]
    norm_num
  rw [hscalar, one_smul] at hscaled
  exact hscaled

theorem visibleRoleBasis_mem_sourceOrbitSubmodule
    (pairDerivative : ℝ) (hpair : pairDerivative ≠ 0) :
    visibleRoleBasis ∈ sourceOrbitSubmodule pairDerivative := by
  let N := sourceOrbitSubmodule pairDerivative
  have hsecond :
      thetaSourceConnectionRoleFiber pairDerivative
          (thetaSourceConnectionRoleFiber pairDerivative sourceRoleBasis) ∈ N := by
    apply Submodule.subset_span
    simp
  rw [thetaSourceConnection_sourceRoleBasis, map_smul,
    thetaSourceConnection_reservoirRoleBasis] at hsecond
  have hsource : sourceRoleBasis ∈ N :=
    sourceRoleBasis_mem_sourceOrbitSubmodule pairDerivative
  have hclean :
      ((pairDerivative : ℂ) / 2) • visibleRoleBasis ∈ N := by
    have hsub := N.sub_mem hsecond hsource
    simp only [smul_sub, smul_smul] at hsub
    rw [← mul_assoc, Complex.I_mul_I] at hsub
    norm_num at hsub
    simpa using hsub
  have hcoefficient : ((pairDerivative : ℂ) / 2) ≠ 0 := by
    exact div_ne_zero (Complex.ofReal_ne_zero.mpr hpair)
      (by norm_num)
  have hscaled := N.smul_mem (((pairDerivative : ℂ) / 2)⁻¹) hclean
  rw [smul_smul, inv_mul_cancel₀ hcoefficient, one_smul] at hscaled
  exact hscaled

/-- Every three-role vector is its visible/source/reservoir coordinate
combination. -/
theorem role_eq_basis_combination (state : ContinuousThetaRoleFiber) :
    state =
      (WithLp.ofLp state 0) • visibleRoleBasis +
        (WithLp.ofLp state 1) • sourceRoleBasis +
          (WithLp.ofLp state 2) • reservoirRoleBasis := by
  apply PiLp.ext
  intro index
  fin_cases index <;>
    simp [visibleRoleBasis, sourceRoleBasis, reservoirRoleBasis]

/-- For a nonzero primitive pair derivative, the invariant orbit generated
by the source direction is the entire three-role fibre. -/
theorem sourceOrbitSubmodule_eq_top
    (pairDerivative : ℝ) (hpair : pairDerivative ≠ 0) :
    sourceOrbitSubmodule pairDerivative = ⊤ := by
  apply top_unique
  intro state _
  rw [role_eq_basis_combination state]
  exact (sourceOrbitSubmodule pairDerivative).add_mem
    ((sourceOrbitSubmodule pairDerivative).add_mem
      ((sourceOrbitSubmodule pairDerivative).smul_mem _
        (visibleRoleBasis_mem_sourceOrbitSubmodule pairDerivative hpair))
      ((sourceOrbitSubmodule pairDerivative).smul_mem _
        (sourceRoleBasis_mem_sourceOrbitSubmodule pairDerivative)))
    ((sourceOrbitSubmodule pairDerivative).smul_mem _
      (reservoirRoleBasis_mem_sourceOrbitSubmodule pairDerivative))

/-- Consequently the quotient by the authenticated source orbit is
subsingleton (indeed zero-dimensional) whenever the primitive pair
derivative is nonzero. -/
theorem sourceOrbitQuotient_subsingleton
    (pairDerivative : ℝ) (hpair : pairDerivative ≠ 0) :
    Subsingleton
      (ContinuousThetaRoleFiber ⧸ sourceOrbitSubmodule pairDerivative) := by
  rw [sourceOrbitSubmodule_eq_top pairDerivative hpair]
  infer_instance

/-- In particular, the visible arithmetic basis dies in that quotient. -/
theorem visibleRoleBasis_eq_zero_in_sourceOrbitQuotient
    (pairDerivative : ℝ) (hpair : pairDerivative ≠ 0) :
    Submodule.Quotient.mk (p := sourceOrbitSubmodule pairDerivative)
        visibleRoleBasis = 0 := by
  exact (Submodule.Quotient.mk_eq_zero _).2
    (visibleRoleBasis_mem_sourceOrbitSubmodule pairDerivative hpair)

end

end NativeContinuousThetaOrientedSourceQuotientAudit
end AnalyticEEP
end HatHull
end EEPRH
