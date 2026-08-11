import EEPRH.AnalyticEEP.NativeContinuousThetaNormalizedSourceBoundaryAudit

/-!
# Minimal homogeneous source-carrier audit

After normalization, the reservoir coordinate has the desired homogeneous
spectral row.  The smallest positive homogeneous repair retains the source
as a second state coordinate and retains its Hermitian adjoint row.  This
file calculates that repair on the explicit theta profile.

The result is exact: the reservoir equation is automatic from primitive
theta transport, while the full two-coordinate eigen-edge is equivalent to
one additional source-companion residual.  At the central scale that
residual is displayed explicitly.  Xi seam closure identifies the lower and
upper copies of this residual but does not prove that either copy vanishes.

No spectral-admission, critical-line, or RH premise is introduced.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeContinuousThetaHomogeneousSourceCarrierAudit

open NativeContinuousThetaNormalizedSourceRelation
open NativeContinuousThetaNormalizedSourceBoundaryAudit
open NativeContinuousThetaSourceExtendedGreenAudit
open NativeHedenmalmThetaGaugeCandidate
open NativeContinuousThetaCAPPotentialCorrectionBoundary
open NativeContinuousThetaCAPGreenDefect

noncomputable section

/-- The full retained two-coordinate eigen-edge for the explicit normalized
lower theta profile. -/
def RetainedNormalizedThetaEigenEdge
    (alpha : ℂ) (x : ℝ) : Prop :=
  diagonalReservoirGeneratorJet
        (normalizedThetaCoordinate alpha x)
        (deriv (normalizedThetaCoordinate alpha) x)
        (normalizedThetaSource alpha x) =
      -alpha * normalizedThetaCoordinate alpha x ∧
    diagonalSourceGeneratorJet
        (normalizedThetaSource alpha x)
        (deriv (normalizedThetaSource alpha) x)
        (normalizedThetaCoordinate alpha x) =
      -alpha * normalizedThetaSource alpha x

/-- The first retained row is already proved; consequently the full
homogeneous edge is equivalent to the source-companion residual. -/
theorem retainedNormalizedThetaEigenEdge_iff_sourceCompanion
    (alpha : ℂ) (x : ℝ) :
    RetainedNormalizedThetaEigenEdge alpha x ↔
      normalizedSourceCompanionResidual
        alpha
        (normalizedThetaSource alpha x)
        (deriv (normalizedThetaSource alpha) x)
        (normalizedThetaCoordinate alpha x) = 0 := by
  unfold RetainedNormalizedThetaEigenEdge
  apply retained_pair_is_eigen_iff_source_companion_closes
  exact deriv_normalizedThetaCoordinate alpha x

/-- At the central scale the companion residual has no hidden source
normalization left: the source value is exactly one. -/
theorem normalizedSourceCompanionResidual_at_zero
    (alpha : ℂ) :
    normalizedSourceCompanionResidual
        alpha
        (normalizedThetaSource alpha 0)
        (deriv (normalizedThetaSource alpha) 0)
        (normalizedThetaCoordinate alpha 0) =
      -Complex.I * deriv (normalizedThetaSource alpha) 0 -
        Complex.I * normalizedThetaCoordinate alpha 0 + alpha := by
  rw [normalizedThetaSource_zero]
  simp [normalizedSourceCompanionResidual,
    diagonalSourcePencilResidualJet,
    diagonalSourceGeneratorJet]

/-- Exact central-scale acceptance equation for the minimal homogeneous
source carrier. -/
theorem retainedNormalizedThetaEigenEdge_at_zero_iff
    (alpha : ℂ) :
    RetainedNormalizedThetaEigenEdge alpha 0 ↔
      -Complex.I * deriv (normalizedThetaSource alpha) 0 -
          Complex.I * normalizedThetaCoordinate alpha 0 + alpha = 0 := by
  rw [retainedNormalizedThetaEigenEdge_iff_sourceCompanion,
    normalizedSourceCompanionResidual_at_zero]

/-- At a centered Xi zero, seam closure and full homogeneous source closure
remain logically separate conjuncts.  The theorem packages both facts
without replacing the second by an assumption. -/
theorem centeredXi_seam_and_homogeneous_edge_iff_companion
    (alpha : ℂ) (hzero : centeredXiEEP alpha = 0) (x : ℝ) :
    (normalizedThetaUpperBoundaryTrace alpha x =
          normalizedThetaLowerBoundaryTrace alpha x ∧
        RetainedNormalizedThetaEigenEdge alpha x) ↔
      normalizedSourceCompanionResidual
        alpha
        (normalizedThetaSource alpha x)
        (deriv (normalizedThetaSource alpha) x)
        (normalizedThetaCoordinate alpha x) = 0 := by
  constructor
  · intro h
    exact (retainedNormalizedThetaEigenEdge_iff_sourceCompanion alpha x).mp h.2
  · intro h
    constructor
    · exact normalizedThetaBoundaryTrace_eq_of_centeredXi alpha x hzero
    · exact (retainedNormalizedThetaEigenEdge_iff_sourceCompanion alpha x).mpr h

/-! ## Finite-jet independence test -/

/-- Quotient/product-rule first jet of the normalized source
`s = 1 - (K'/K) r`.  This definition uses only the primitive kernel and
visible jets and contains no spectral or zero-location premise. -/
def normalizedThetaSourceFirstJet
    (kernel kernelFirst kernelSecond value valueFirst : ℂ) : ℂ :=
  -((kernelSecond * kernel - kernelFirst ^ 2) / kernel ^ 2) *
      normalizedThetaCoordinateJet kernel value -
    (kernelFirst / kernel) *
      normalizedThetaCoordinateFirstJet
        kernel kernelFirst value valueFirst

/-- A concrete finite jet satisfies both the primitive affine transport and
the already-established normalized visible pencil, but fails the retained
source-companion equation.  Hence those two earlier laws do not logically
imply closure of the proposed homogeneous two-coordinate carrier. -/
theorem transport_and_visible_pencil_do_not_force_source_companion :
    let kernel : ℂ := 1
    let kernelFirst : ℂ := 0
    let kernelSecond : ℂ := 0
    let alpha : ℂ := 0
    let value : ℂ := 1
    let valueFirst : ℂ := 1
    let coordinateSecond : ℂ := 0
    valueFirst = -Complex.I * alpha * value + kernel ∧
      normalizedThetaPencilResidualJet
          kernel kernelFirst kernelSecond alpha
          (normalizedThetaCoordinateJet kernel value)
          (normalizedThetaCoordinateFirstJet
            kernel kernelFirst value valueFirst)
          coordinateSecond = 0 ∧
      normalizedSourceCompanionResidual
          alpha
          (normalizedThetaSourceJet kernel kernelFirst value)
          (normalizedThetaSourceFirstJet
            kernel kernelFirst kernelSecond value valueFirst)
          (normalizedThetaCoordinateJet kernel value) ≠ 0 := by
  dsimp
  constructor
  · ring
  constructor
  · norm_num [normalizedThetaPencilResidualJet,
      normalizedThetaGeneratorJet,
      normalizedThetaGaugeJet,
      normalizedThetaPotentialJet,
      normalizedThetaCoordinateJet,
      normalizedThetaCoordinateFirstJet]
  · simp [normalizedSourceCompanionResidual,
      diagonalSourcePencilResidualJet,
      diagonalSourceGeneratorJet,
      normalizedThetaSourceJet,
      normalizedThetaSourceFirstJet,
      normalizedThetaCoordinateJet,
      normalizedThetaCoordinateFirstJet,
      Complex.I_ne_zero]

/-- Therefore there exists a jet accepted by the current primitive transport
and visible CAP pencil but rejected by the new source-companion row. -/
theorem exists_transport_visible_without_homogeneous_source_edge :
    ∃ kernel kernelFirst kernelSecond alpha value valueFirst coordinateSecond : ℂ,
      kernel ≠ 0 ∧
      valueFirst = -Complex.I * alpha * value + kernel ∧
      normalizedThetaPencilResidualJet
          kernel kernelFirst kernelSecond alpha
          (normalizedThetaCoordinateJet kernel value)
          (normalizedThetaCoordinateFirstJet
            kernel kernelFirst value valueFirst)
          coordinateSecond = 0 ∧
      normalizedSourceCompanionResidual
          alpha
          (normalizedThetaSourceJet kernel kernelFirst value)
          (normalizedThetaSourceFirstJet
            kernel kernelFirst kernelSecond value valueFirst)
          (normalizedThetaCoordinateJet kernel value) ≠ 0 := by
  refine ⟨1, 0, 0, 0, 1, 1, 0, one_ne_zero, ?_⟩
  exact transport_and_visible_pencil_do_not_force_source_companion

end

end NativeContinuousThetaHomogeneousSourceCarrierAudit
end AnalyticEEP
end HatHull
end EEPRH
