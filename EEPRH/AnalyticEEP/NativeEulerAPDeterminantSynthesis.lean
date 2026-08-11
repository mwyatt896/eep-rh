import EEPRH.AnalyticEEP.NativeEulerAPFiniteTwistedScaleSuspension
import EEPRH.AnalyticEEP.NativeSourceCoupledEulerTransfer

/-!
# Canonical Euler determinant synthesis through the reversible Fold

This file connects the new reversible five-role carrier to the already
authenticated finite source-coupled Euler determinant.  At cutoff `J` and
parameter `s`, the primitive roles are populated by

* the inverse prime-orbit determinant;
* the Archimedean factor;
* the pole compensator.

The nonlinear Fold then generates the collar and boundary roles.  We prove
that the resulting boundary coordinate is exactly the finite determinant
response and hence exactly the decoded finite Hat Fold.

The last theorems retain the known analytic boundary honestly: convergence
is unconditional on `re(s)>1`, while raw finite responses do not converge to
the entire completion on the whole plane without a genuine renormalized
infinite operator.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeEulerAPDeterminantSynthesis

open NativeEulerAPReversibleRoleScaleTransfer
open EEPRH.Hat.AnalyticEEP.NativeSourceCoupledEulerTransfer
open Complex Filter Topology

noncomputable section

/-- The three primitive determinant sources placed in the five-role carrier. -/
def canonicalFiniteEulerRoleSeed
    (cutoff : ℕ) (s : ℂ) : ReversibleRoleState ℂ :=
  let system := canonicalFiniteEulerTransferSystem cutoff
  primitiveEulerRoleSeed
    (((1 - system.primeTransfer s).det)⁻¹)
    (system.archimedeanFactor s)
    (system.poleFactor s)

/-- Apply one reversible nonlinear Fold to synthesize collar and boundary. -/
def canonicalFiniteEulerFoldState
    (cutoff : ℕ) (s : ℂ) : ReversibleRoleState ℂ :=
  reversibleEulerFold (canonicalFiniteEulerRoleSeed cutoff s)

/-- The exterior completed-Euler boundary role. -/
def eulerBoundaryReadout (state : ReversibleRoleState ℂ) : ℂ :=
  state 4

/-- The generated collar is Archimedean source times prime determinant. -/
theorem canonicalFiniteEulerFoldState_collar
    (cutoff : ℕ) (s : ℂ) :
    canonicalFiniteEulerFoldState cutoff s 3 =
      (canonicalFiniteEulerTransferSystem cutoff).archimedeanFactor s *
        ((1 -
          (canonicalFiniteEulerTransferSystem cutoff).primeTransfer s).det)⁻¹ := by
  simp [canonicalFiniteEulerFoldState, canonicalFiniteEulerRoleSeed,
    reversibleEulerFold, primitiveEulerRoleSeed]

/-- The generated boundary is pole × Archimedean × prime determinant. -/
theorem canonicalFiniteEulerFoldState_boundary
    (cutoff : ℕ) (s : ℂ) :
    eulerBoundaryReadout (canonicalFiniteEulerFoldState cutoff s) =
      (canonicalFiniteEulerTransferSystem cutoff).poleFactor s *
        ((canonicalFiniteEulerTransferSystem cutoff).archimedeanFactor s *
          ((1 -
            (canonicalFiniteEulerTransferSystem cutoff).primeTransfer s).det)⁻¹) := by
  simp [eulerBoundaryReadout, canonicalFiniteEulerFoldState,
    canonicalFiniteEulerRoleSeed, reversibleEulerFold,
    primitiveEulerRoleSeed]

/-- The Fold boundary is exactly the canonical finite determinant response. -/
theorem canonicalFiniteEulerFoldState_boundary_eq_transferResponse
    (cutoff : ℕ) (s : ℂ) :
    eulerBoundaryReadout (canonicalFiniteEulerFoldState cutoff s) =
      finiteEulerTransferResponse cutoff s := by
  rw [canonicalFiniteEulerFoldState_boundary]
  unfold finiteEulerTransferResponse
    FiniteEulerTransferSystem.response
  ring

/-- Therefore the Fold boundary is exactly the decoded finite Hat Fold. -/
theorem canonicalFiniteEulerFoldState_boundary_eq_xiPrimeFold
    (cutoff : ℕ) (s : ℂ) :
    eulerBoundaryReadout (canonicalFiniteEulerFoldState cutoff s) =
      (EEPRH.Hat.xiPrimeFold cutoff s).coeff.re := by
  rw [canonicalFiniteEulerFoldState_boundary_eq_transferResponse,
    finiteEulerTransferResponse_eq_xiPrimeFold]

/-- On the Euler half-plane, the synthesized boundaries converge to the
unique entire completed Euler function. -/
theorem canonicalFiniteEulerFoldState_boundary_tendsto_eepXi
    {s : ℂ} (hs : 1 < s.re) :
    Tendsto
      (fun cutoff : ℕ =>
        eulerBoundaryReadout (canonicalFiniteEulerFoldState cutoff s))
      atTop
      (nhds (EEPRH.Hat.eepXi s)) := by
  simpa only [canonicalFiniteEulerFoldState_boundary_eq_transferResponse] using
    finiteEulerTransferResponse_tendsto_eepXi hs

/-- Exact global warning: the raw finite Fold boundaries do not converge to
the entire completion at the removed pole. -/
theorem not_tendsto_canonicalFiniteEulerFoldState_boundary_eepXi_at_zero :
    ¬ Tendsto
      (fun cutoff : ℕ =>
        eulerBoundaryReadout (canonicalFiniteEulerFoldState cutoff 0))
      atTop
      (nhds (EEPRH.Hat.eepXi 0)) := by
  simpa only [canonicalFiniteEulerFoldState_boundary_eq_transferResponse] using
    not_tendsto_finiteEulerTransferResponse_eepXi_at_zero

/-- Any entire completion agreeing with the synthesized Fold boundaries on
the Euler half-plane is uniquely the established completed function. -/
theorem entire_canonicalFiniteEulerFold_completion_unique
    {function : ℂ → ℂ}
    (hentire : Differentiable ℂ function)
    (hlimit :
      ∀ s : ℂ, 1 < s.re →
        Tendsto
          (fun cutoff : ℕ =>
            eulerBoundaryReadout
              (canonicalFiniteEulerFoldState cutoff s))
          atTop
          (nhds (function s))) :
    function = EEPRH.Hat.eepXi := by
  apply entire_sourceCoupled_completion_unique hentire
  intro s hs
  simpa only [canonicalFiniteEulerFoldState_boundary_eq_transferResponse] using
    hlimit s hs

end

end NativeEulerAPDeterminantSynthesis
end AnalyticEEP
end HatHull
end EEPRH
