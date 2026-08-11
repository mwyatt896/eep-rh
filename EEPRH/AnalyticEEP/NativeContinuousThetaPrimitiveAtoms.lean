import EEPRH.AnalyticEEP.NativeContinuousThetaPairPotential
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Primitive logarithmic theta atoms through third order

The continuous CAP pair cells are now instantiated with the actual Gaussian
atoms of the centered differentiated-theta kernel.  The logarithmic formula
uses only exponentials and polynomial operations, so every atom is smooth.
Finite cutoffs may therefore be differentiated term by term to arbitrary
order, in particular through the third derivative required by the Green
defect.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeContinuousThetaPrimitiveAtoms

open scoped BigOperators
open NativeContinuousThetaPairPotential
open NativeContinuousThetaCAPGreenDefect

noncomputable section

/-- One genuine positive-frequency atom of the centered theta kernel in
logarithmic scale.  This is the inverse-free expansion of
`pi * exp(9x/2) * centeredThetaKernelTerm index (exp x)`. -/
def centeredThetaLogKernelAtom (index : ℕ) (x : ℝ) : ℝ :=
  let n : ℝ := index + 1
  Real.pi * n ^ 2 *
    (2 * Real.pi * n ^ 2 * Real.exp ((9 / 2 : ℝ) * x) -
      3 * Real.exp ((5 / 2 : ℝ) * x)) *
    Real.exp (-Real.pi * n ^ 2 * Real.exp (2 * x))

/-- Primitive theta atoms are smooth to every finite order. -/
theorem contDiff_centeredThetaLogKernelAtom
    (index : ℕ) (order : ℕ∞) :
    ContDiff ℝ order (centeredThetaLogKernelAtom index) := by
  unfold centeredThetaLogKernelAtom
  fun_prop

/-- The `order`-th logarithmic jet of one primitive theta atom. -/
def centeredThetaLogKernelAtomJet
    (order index : ℕ) (x : ℝ) : ℝ :=
  iteratedDeriv order (centeredThetaLogKernelAtom index) x

@[simp]
theorem centeredThetaLogKernelAtomJet_zero
    (index : ℕ) (x : ℝ) :
    centeredThetaLogKernelAtomJet 0 index x =
      centeredThetaLogKernelAtom index x := by
  simp [centeredThetaLogKernelAtomJet]

/-- The finite theta cutoff at `count` primitive frequencies. -/
def finiteCenteredThetaLogKernel (count : ℕ) (x : ℝ) : ℝ :=
  ∑ index : Fin count, centeredThetaLogKernelAtom index x

/-- A finite theta cutoff is smooth to every finite order. -/
theorem contDiff_finiteCenteredThetaLogKernel
    (count : ℕ) (order : ℕ∞) :
    ContDiff ℝ order (finiteCenteredThetaLogKernel count) := by
  unfold finiteCenteredThetaLogKernel
  exact ContDiff.sum (s := (Finset.univ : Finset (Fin count)))
    (fun index _ =>
      contDiff_centeredThetaLogKernelAtom (index : ℕ) order)

/-- Every derivative of a finite cutoff is the sum of the corresponding
primitive atom derivatives. -/
theorem iteratedDeriv_finiteCenteredThetaLogKernel
    (count order : ℕ) (x : ℝ) :
    iteratedDeriv order (finiteCenteredThetaLogKernel count) x =
      ∑ index : Fin count,
        centeredThetaLogKernelAtomJet order index x := by
  unfold finiteCenteredThetaLogKernel centeredThetaLogKernelAtomJet
  exact iteratedDeriv_fun_sum (I := Finset.univ) (fun index _ =>
    (contDiff_centeredThetaLogKernelAtom index order).contDiffAt)

/-- Every finite-cutoff jet differentiates to the next jet. -/
theorem hasDerivAt_iteratedDeriv_finiteCenteredThetaLogKernel
    (count order : ℕ) (x : ℝ) :
    HasDerivAt
      (iteratedDeriv order (finiteCenteredThetaLogKernel count))
      (iteratedDeriv (order + 1)
        (finiteCenteredThetaLogKernel count) x) x := by
  have hdifferentiable : Differentiable ℝ
      (iteratedDeriv order (finiteCenteredThetaLogKernel count)) :=
    (contDiff_finiteCenteredThetaLogKernel count (order + 1)).differentiable_iteratedDeriv' order
  have hderiv := (hdifferentiable x).hasDerivAt
  simpa only [iteratedDeriv_succ] using hderiv

/-- The genuine finite-cutoff normalized theta potential. -/
def finiteCenteredThetaPotential (count : ℕ) (x : ℝ) : ℝ :=
  (iteratedDeriv 1 (finiteCenteredThetaLogKernel count) x) ^ 2 -
    iteratedDeriv 0 (finiteCenteredThetaLogKernel count) x *
      iteratedDeriv 2 (finiteCenteredThetaLogKernel count) x

/-- The finite-cutoff potential differentiates to the genuine third-jet
coefficient used by the primitive Green ledger. -/
theorem hasDerivAt_finiteCenteredThetaPotential
    (count : ℕ) (x : ℝ) :
    HasDerivAt (finiteCenteredThetaPotential count)
      (iteratedDeriv 1 (finiteCenteredThetaLogKernel count) x *
          iteratedDeriv 2 (finiteCenteredThetaLogKernel count) x -
        iteratedDeriv 0 (finiteCenteredThetaLogKernel count) x *
          iteratedDeriv 3 (finiteCenteredThetaLogKernel count) x) x := by
  have hzero :=
    hasDerivAt_iteratedDeriv_finiteCenteredThetaLogKernel count 0 x
  have hone :=
    hasDerivAt_iteratedDeriv_finiteCenteredThetaLogKernel count 1 x
  have htwo :=
    hasDerivAt_iteratedDeriv_finiteCenteredThetaLogKernel count 2 x
  have hsquare := hone.mul hone
  have hproduct := hzero.mul htwo
  have hdifference := hsquare.sub hproduct
  unfold finiteCenteredThetaPotential
  norm_num at hdifference ⊢
  simpa only [pow_two] using! hdifference.congr_deriv (by ring)

/-- The finite ordered-pair potential of the genuine theta atoms is exactly
the normalized potential of the finite theta cutoff jets. -/
theorem finitePrimitivePairPotential_eq_cutoffPotential
    (count : ℕ) (x : ℝ) :
    finiteThetaPairPotential
        (fun index : Fin count =>
          (centeredThetaLogKernelAtomJet 0 index x : ℂ))
        (fun index : Fin count =>
          (centeredThetaLogKernelAtomJet 1 index x : ℂ))
        (fun index : Fin count =>
          (centeredThetaLogKernelAtomJet 2 index x : ℂ)) =
      normalizedThetaPotentialJet
        ((iteratedDeriv 0 (finiteCenteredThetaLogKernel count) x : ℝ) : ℂ)
        ((iteratedDeriv 1 (finiteCenteredThetaLogKernel count) x : ℝ) : ℂ)
        ((iteratedDeriv 2 (finiteCenteredThetaLogKernel count) x : ℝ) : ℂ) := by
  rw [finiteThetaPairPotential_eq_normalizedThetaPotentialJet]
  rw [iteratedDeriv_finiteCenteredThetaLogKernel count 0 x,
    iteratedDeriv_finiteCenteredThetaLogKernel count 1 x,
    iteratedDeriv_finiteCenteredThetaLogKernel count 2 x]
  norm_cast

/-- The finite sum of genuine pair-cell derivatives is exactly the third-jet
normalized-potential derivative of the theta cutoff. -/
theorem finitePrimitivePairPotentialDerivative_eq_cutoffPotentialDerivative
    (count : ℕ) (x : ℝ) :
    finiteThetaPairPotentialDerivative
        (fun index : Fin count =>
          (centeredThetaLogKernelAtomJet 0 index x : ℂ))
        (fun index : Fin count =>
          (centeredThetaLogKernelAtomJet 1 index x : ℂ))
        (fun index : Fin count =>
          (centeredThetaLogKernelAtomJet 2 index x : ℂ))
        (fun index : Fin count =>
          (centeredThetaLogKernelAtomJet 3 index x : ℂ)) =
      normalizedThetaPotentialDerivativeJet
        ((iteratedDeriv 0 (finiteCenteredThetaLogKernel count) x : ℝ) : ℂ)
        ((iteratedDeriv 1 (finiteCenteredThetaLogKernel count) x : ℝ) : ℂ)
        ((iteratedDeriv 2 (finiteCenteredThetaLogKernel count) x : ℝ) : ℂ)
        ((iteratedDeriv 3 (finiteCenteredThetaLogKernel count) x : ℝ) : ℂ) := by
  rw [finiteThetaPairPotentialDerivative_eq_normalizedThetaPotentialDerivativeJet]
  rw [iteratedDeriv_finiteCenteredThetaLogKernel count 0 x,
    iteratedDeriv_finiteCenteredThetaLogKernel count 1 x,
    iteratedDeriv_finiteCenteredThetaLogKernel count 2 x,
    iteratedDeriv_finiteCenteredThetaLogKernel count 3 x]
  norm_cast

end

end NativeContinuousThetaPrimitiveAtoms
end AnalyticEEP
end HatHull
end EEPRH
