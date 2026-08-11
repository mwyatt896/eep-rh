import EEPRH.AnalyticEEP.NativeContinuousThetaThreeRoleAssembly

/-!
# Exact source-extended Green audit for the closed diagonal theta channel

The reservoir row of the authenticated three-role theta connection already
contains the desired parameter-independent affine-to-homogeneous lift.  On a
diagonal state `(u,K,u)` it is

`-I u' + I K`,

and primitive theta transport therefore makes it exactly `-alpha u`.

This file performs the corresponding Green calculation without suppressing
the source.  It proves a sharp dichotomy.

* If the source coordinate is erased, the reservoir graph has a nonzero
  source cross-term and is not a pure symmetric Green system.
* If the source coordinate and its adjoint row are retained, that cross-term
  cancels exactly and the two-role system has a pure boundary Green law.

The second branch is symmetric at the algebraic level, but its canonical
theta state is a genuine eigenstate only after the source row also satisfies
its homogeneous spectral equation.  Thus the calculation identifies the
exact remaining source-companion requirement; it does not insert spectral
admission, a critical-line law, or RH as an assumption.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeContinuousThetaSourceExtendedGreenAudit

open NativeContinuousThetaDynamicPairReservoir
open NativeContinuousThetaOffDiagonalSourcePort
open NativeContinuousThetaThreeRoleAssembly

noncomputable section

/-- The parameter-independent reservoir output after restricting the
authenticated three-role connection to the diagonal `visible = reservoir`
channel.  The primitive-pair connection terms cancel on this diagonal. -/
def diagonalReservoirGeneratorJet
    (value firstDerivative source : ℂ) : ℂ :=
  -Complex.I * firstDerivative + Complex.I * source

/-- The authenticated reservoir row really compresses to the preceding
parameter-independent formula on a diagonal state. -/
theorem authenticated_reservoir_row_on_diagonal
    (pairDerivative : ℝ)
    (value firstDerivative source sourceFirst : ℂ) :
    (primitiveThreeRolePencilResidualJet pairDerivative 0
        (CoupledThetaSourceState.diagonal value source)
        (CoupledThetaSourceState.diagonal firstDerivative sourceFirst)).reservoir =
      diagonalReservoirGeneratorJet value firstDerivative source := by
  simp [primitiveThreeRolePencilResidualJet,
    dynamicThetaPairReservoirGeneratorJet,
    thetaSourceConnectionRight,
    CoupledThetaSourceState.diagonal,
    diagonalReservoirGeneratorJet]

/-- Primitive affine theta transport turns the fixed reservoir output into
the required homogeneous spectral output. -/
theorem diagonalReservoirGeneratorJet_eq_neg_alpha
    (alpha value firstDerivative source : ℂ)
    (htransport :
      firstDerivative = -Complex.I * alpha * value + source) :
    diagonalReservoirGeneratorJet value firstDerivative source =
      -alpha * value := by
  rw [htransport]
  simp [diagonalReservoirGeneratorJet]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Boundary derivative for one first-order logarithmic channel.  The left
variables are already conjugated, matching the convention of the primitive
CAP jet ledgers. -/
def firstOrderBoundaryDerivativeJet
    (left leftFirst right rightFirst : ℂ) : ℂ :=
  Complex.I * (leftFirst * right + left * rightFirst)

/-- Green defect of the reservoir output when the source is retained only as
a hidden affine input and is erased from the positive Hilbert state. -/
def erasedSourceReservoirGreenDefectJet
    (left leftFirst leftSource
      right rightFirst rightSource : ℂ) : ℂ :=
  (Complex.I * leftFirst - Complex.I * leftSource) * right -
    left * diagonalReservoirGeneratorJet right rightFirst rightSource

/-- Erasing the source leaves an exact cross-term.  This is the algebraic
reason that the raw reservoir graph is not the required symmetric positive
relation. -/
theorem erasedSourceReservoirGreenDefectJet_eq
    (left leftFirst leftSource
      right rightFirst rightSource : ℂ) :
    erasedSourceReservoirGreenDefectJet
        left leftFirst leftSource right rightFirst rightSource =
      firstOrderBoundaryDerivativeJet left leftFirst right rightFirst -
        Complex.I * (leftSource * right + left * rightSource) := by
  simp [erasedSourceReservoirGreenDefectJet,
    diagonalReservoirGeneratorJet,
    firstOrderBoundaryDerivativeJet]
  ring

/-- A universal pure-boundary reservoir identity after source erasure would
force the source cross-pairing to vanish. -/
theorem erasedSourceReservoir_pureBoundary_iff
    (left leftFirst leftSource
      right rightFirst rightSource : ℂ) :
    erasedSourceReservoirGreenDefectJet
        left leftFirst leftSource right rightFirst rightSource =
        firstOrderBoundaryDerivativeJet left leftFirst right rightFirst ↔
      leftSource * right + left * rightSource = 0 := by
  rw [erasedSourceReservoirGreenDefectJet_eq]
  constructor
  · intro h
    have hcross :
        Complex.I * (leftSource * right + left * rightSource) = 0 := by
      exact sub_eq_self.mp h
    exact (mul_eq_zero.mp hcross).resolve_left Complex.I_ne_zero
  · intro h
    rw [h]
    ring

/-- Concrete witness that source erasure does not have a universal
pure-boundary Green law. -/
theorem erasedSourceReservoir_not_universally_pureBoundary :
    ¬ (∀ left leftFirst leftSource right rightFirst rightSource : ℂ,
      erasedSourceReservoirGreenDefectJet
          left leftFirst leftSource right rightFirst rightSource =
        firstOrderBoundaryDerivativeJet left leftFirst right rightFirst) := by
  intro hall
  have h := hall 0 0 1 1 0 0
  norm_num [erasedSourceReservoirGreenDefectJet,
    diagonalReservoirGeneratorJet,
    firstOrderBoundaryDerivativeJet] at h

/-- The adjoint source output paired with the reservoir.  Together with the
reservoir output it is the fixed Hermitian off-diagonal two-role block. -/
def diagonalSourceGeneratorJet
    (source sourceFirst reservoir : ℂ) : ℂ :=
  -Complex.I * sourceFirst - Complex.I * reservoir

/-- Green defect of the retained source coordinate. -/
def retainedSourceGreenDefectJet
    (leftSource leftSourceFirst leftReservoir
      rightSource rightSourceFirst rightReservoir : ℂ) : ℂ :=
  (Complex.I * leftSourceFirst + Complex.I * leftReservoir) * rightSource -
    leftSource *
      diagonalSourceGeneratorJet rightSource rightSourceFirst rightReservoir

/-- The retained source row contributes exactly the opposite source
cross-term. -/
theorem retainedSourceGreenDefectJet_eq
    (leftSource leftSourceFirst leftReservoir
      rightSource rightSourceFirst rightReservoir : ℂ) :
    retainedSourceGreenDefectJet
        leftSource leftSourceFirst leftReservoir
        rightSource rightSourceFirst rightReservoir =
      firstOrderBoundaryDerivativeJet
          leftSource leftSourceFirst rightSource rightSourceFirst +
        Complex.I *
          (leftReservoir * rightSource + leftSource * rightReservoir) := by
  simp [retainedSourceGreenDefectJet,
    diagonalSourceGeneratorJet,
    firstOrderBoundaryDerivativeJet]
  ring

/-- Retaining both reservoir and source coordinates gives an exact
pure-boundary Green identity. -/
theorem retainedReservoirSourceGreenDefect_eq_boundaries
    (leftReservoir leftReservoirFirst leftSource leftSourceFirst
      rightReservoir rightReservoirFirst rightSource rightSourceFirst : ℂ) :
    erasedSourceReservoirGreenDefectJet
          leftReservoir leftReservoirFirst leftSource
          rightReservoir rightReservoirFirst rightSource +
        retainedSourceGreenDefectJet
          leftSource leftSourceFirst leftReservoir
          rightSource rightSourceFirst rightReservoir =
      firstOrderBoundaryDerivativeJet
          leftReservoir leftReservoirFirst
          rightReservoir rightReservoirFirst +
        firstOrderBoundaryDerivativeJet
          leftSource leftSourceFirst rightSource rightSourceFirst := by
  rw [erasedSourceReservoirGreenDefectJet_eq,
    retainedSourceGreenDefectJet_eq]
  ring

/-- The source row that must close if the full retained state is to be an
ordinary eigenvector at parameter `-alpha`. -/
def diagonalSourcePencilResidualJet
    (alpha source sourceFirst reservoir : ℂ) : ℂ :=
  diagonalSourceGeneratorJet source sourceFirst reservoir + alpha * source

/-- Exact spelling of the remaining source-companion equation. -/
theorem retained_pair_is_eigen_iff_source_companion_closes
    (alpha value valueFirst source sourceFirst : ℂ)
    (htransport : valueFirst = -Complex.I * alpha * value + source) :
    diagonalReservoirGeneratorJet value valueFirst source = -alpha * value ∧
        diagonalSourceGeneratorJet source sourceFirst value = -alpha * source ↔
      diagonalSourcePencilResidualJet alpha source sourceFirst value = 0 := by
  have hreservoir := diagonalReservoirGeneratorJet_eq_neg_alpha
    alpha value valueFirst source htransport
  constructor
  · rintro ⟨_, hsource⟩
    unfold diagonalSourcePencilResidualJet
    rw [hsource]
    ring
  · intro hsource
    constructor
    · exact hreservoir
    · unfold diagonalSourcePencilResidualJet at hsource
      simpa only [neg_mul] using eq_neg_of_add_eq_zero_left hsource

end

end NativeContinuousThetaSourceExtendedGreenAudit
end AnalyticEEP
end HatHull
end EEPRH
