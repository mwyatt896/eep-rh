import EEPRH.AnalyticEEP.NativeContinuousThetaPrimitiveAtoms

/-!
# The primitive symplectic theta-source connection

The derivative of one ordered theta-pair potential is not an arbitrary
scalar coefficient.  It is the canonical oriented pairing of two genuine
theta-atom jet channels:

`(k''_mu, k_mu) J (k'''_nu, k'_nu)^T`

with `J = [[0,1],[-1,0]]`.  This file packages that identity before any
spectral parameter, zero, passivity condition, or completion is introduced.
It is the coefficient-level input for the coupled multi-channel CAP port.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeContinuousThetaSymplecticSource

open scoped BigOperators Matrix
open NativeContinuousThetaCAPGreenDefect
open NativeContinuousThetaPairPotential
open NativeContinuousThetaPrimitiveAtoms

noncomputable section

/-- Left primitive source jet `(k''_mu, k_mu)`. -/
def thetaSourceLeftJet
    (atom atomSecond : ℂ) : Fin 2 → ℂ :=
  ![atomSecond, atom]

/-- Right primitive source jet `(k'''_nu, k'_nu)`. -/
def thetaSourceRightJet
    (atomFirst atomThird : ℂ) : Fin 2 → ℂ :=
  ![atomThird, atomFirst]

/-- The standard oriented two-channel source pairing. -/
def thetaSourceSymplecticFlux
    (left right : Fin 2 → ℂ) : ℂ :=
  left 0 * right 1 - left 1 * right 0

/-- The symplectic source pairing is exactly one primitive pair-potential
derivative. -/
theorem thetaSourceSymplecticFlux_eq_pairDerivative
    (left leftFirst leftSecond
      rightFirst rightSecond rightThird : ℂ) :
    thetaSourceSymplecticFlux
        (thetaSourceLeftJet left leftSecond)
        (thetaSourceRightJet rightFirst rightThird) =
      thetaPairPotentialDerivativeJet
        left leftFirst leftSecond rightFirst rightSecond rightThird := by
  simp [thetaSourceSymplecticFlux, thetaSourceLeftJet,
    thetaSourceRightJet, thetaPairPotentialDerivativeJet]

/-- The genuine finite-cutoff symplectic source carried by one ordered atom
pair. -/
def finitePrimitiveThetaSourceFlux
    (count : ℕ) (mu nu : Fin count) (x : ℝ) : ℂ :=
  thetaSourceSymplecticFlux
    (thetaSourceLeftJet
      (centeredThetaLogKernelAtomJet 0 mu x : ℂ)
      (centeredThetaLogKernelAtomJet 2 mu x : ℂ))
    (thetaSourceRightJet
      (centeredThetaLogKernelAtomJet 1 nu x : ℂ)
      (centeredThetaLogKernelAtomJet 3 nu x : ℂ))

/-- One authenticated source cell is exactly the corresponding ordered
primitive-pair derivative coefficient. -/
theorem finitePrimitiveThetaSourceFlux_eq_pairDerivative
    (count : ℕ) (mu nu : Fin count) (x : ℝ) :
    finitePrimitiveThetaSourceFlux count mu nu x =
      thetaPairPotentialDerivativeJet
        (centeredThetaLogKernelAtomJet 0 mu x : ℂ)
        (centeredThetaLogKernelAtomJet 1 mu x : ℂ)
        (centeredThetaLogKernelAtomJet 2 mu x : ℂ)
        (centeredThetaLogKernelAtomJet 1 nu x : ℂ)
        (centeredThetaLogKernelAtomJet 2 nu x : ℂ)
        (centeredThetaLogKernelAtomJet 3 nu x : ℂ) := by
  exact thetaSourceSymplecticFlux_eq_pairDerivative _ _ _ _ _ _

/-- Sum the genuine symplectic source cells over all ordered atom pairs. -/
def finitePrimitiveThetaSourceTotal
    (count : ℕ) (x : ℝ) : ℂ :=
  ∑ mu : Fin count, ∑ nu : Fin count,
    finitePrimitiveThetaSourceFlux count mu nu x

/-- Real form of the finite-cutoff primitive-pair coefficient.  This is the
coefficient consumed by the positive differential reservoir. -/
def finiteCutoffThetaPairDerivative
    (count : ℕ) (x : ℝ) : ℝ :=
  iteratedDeriv 1 (finiteCenteredThetaLogKernel count) x *
      iteratedDeriv 2 (finiteCenteredThetaLogKernel count) x -
    iteratedDeriv 0 (finiteCenteredThetaLogKernel count) x *
      iteratedDeriv 3 (finiteCenteredThetaLogKernel count) x

/-- The total symplectic source is definitionally the previously proved
finite primitive-pair potential derivative. -/
theorem finitePrimitiveThetaSourceTotal_eq_pairPotentialDerivative
    (count : ℕ) (x : ℝ) :
    finitePrimitiveThetaSourceTotal count x =
      finiteThetaPairPotentialDerivative
        (fun index : Fin count =>
          (centeredThetaLogKernelAtomJet 0 index x : ℂ))
        (fun index : Fin count =>
          (centeredThetaLogKernelAtomJet 1 index x : ℂ))
        (fun index : Fin count =>
          (centeredThetaLogKernelAtomJet 2 index x : ℂ))
        (fun index : Fin count =>
          (centeredThetaLogKernelAtomJet 3 index x : ℂ)) := by
  unfold finitePrimitiveThetaSourceTotal
    finiteThetaPairPotentialDerivative
  apply Finset.sum_congr rfl
  intro mu _
  apply Finset.sum_congr rfl
  intro nu _
  exact finitePrimitiveThetaSourceFlux_eq_pairDerivative count mu nu x

/-- Hence the authenticated symplectic source total is exactly the
third-jet normalized-potential derivative of the finite theta cutoff. -/
theorem finitePrimitiveThetaSourceTotal_eq_cutoffPotentialDerivative
    (count : ℕ) (x : ℝ) :
    finitePrimitiveThetaSourceTotal count x =
      normalizedThetaPotentialDerivativeJet
        ((iteratedDeriv 0 (finiteCenteredThetaLogKernel count) x : ℝ) : ℂ)
        ((iteratedDeriv 1 (finiteCenteredThetaLogKernel count) x : ℝ) : ℂ)
        ((iteratedDeriv 2 (finiteCenteredThetaLogKernel count) x : ℝ) : ℂ)
        ((iteratedDeriv 3 (finiteCenteredThetaLogKernel count) x : ℝ) : ℂ) := by
  rw [finitePrimitiveThetaSourceTotal_eq_pairPotentialDerivative]
  exact
    finitePrimitivePairPotentialDerivative_eq_cutoffPotentialDerivative
      count x

/-- The symplectic source total is the complexification of the real
reservoir coefficient, so no independently chosen scalar enters the coupled
port. -/
theorem finitePrimitiveThetaSourceTotal_eq_realPairDerivative
    (count : ℕ) (x : ℝ) :
    finitePrimitiveThetaSourceTotal count x =
      (finiteCutoffThetaPairDerivative count x : ℂ) := by
  rw [finitePrimitiveThetaSourceTotal_eq_cutoffPotentialDerivative]
  simp [finiteCutoffThetaPairDerivative,
    normalizedThetaPotentialDerivativeJet]

end

end NativeContinuousThetaSymplecticSource
end AnalyticEEP
end HatHull
end EEPRH
