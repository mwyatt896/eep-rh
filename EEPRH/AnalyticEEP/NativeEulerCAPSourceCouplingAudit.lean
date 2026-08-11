import EEPRH.AnalyticEEP.NativeEulerCAPAdmissible

/-!
# Source-coupling audit of the generated Euler/CAP program

The intrinsic five-cell program is intended to couple prime, Archimedean,
pole, collar, and boundary sources before taking any scalar readout.  This
module audits the syntax actually used by that program.

The result is exact: the current program contains no `prime` or `primePower`
atom.  Its first cell uses the monolithic `thetaMellin` atom, its second cell
is the scalar half reservoir, its third cell folds the pole polynomial with
the same monolithic atom, and its collar and boundary cells are zero.  Thus
the current five-cell labeling is not yet an arithmetic-geometric transfer
operator assembled from independent local prime-power routes.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeEulerCAPSourceCouplingAudit

open NativeEulerCAPAdmissible
open NativeEulerCAPTileFirst

/-! ## Syntactic source predicates -/

/-- Whether an expression contains a local prime or prime-power source atom. -/
def containsPrimeSource {sigma tau : ℝ} :
    EulerCAPExpr sigma tau → Bool
  | .prime _ | .primePower _ _ => true
  | .add left right | .fold left right =>
      containsPrimeSource left || containsPrimeSource right
  | .neg value | .chirality value | .inflate value | .deflate value =>
      containsPrimeSource value
  | _ => false

/-- Whether an expression contains the monolithic theta--Mellin atom. -/
def containsThetaMellin {sigma tau : ℝ} :
    EulerCAPExpr sigma tau → Bool
  | .thetaMellin => true
  | .add left right | .fold left right =>
      containsThetaMellin left || containsThetaMellin right
  | .neg value | .chirality value | .inflate value | .deflate value =>
      containsThetaMellin value
  | _ => false

/-- The intrinsic Euler/CAP program uses no local prime-source constructor. -/
theorem intrinsicEulerCAPProgram_containsPrimeSource_false
    (sigma tau : ℝ)
    (kind : EulerCAPCellKind)
    (channel : Fin 2) :
    containsPrimeSource
        ((intrinsicEulerCAPProgram sigma tau).expression kind channel) =
      false := by
  fin_cases kind <;> fin_cases channel <;>
    rfl

/-- The program does use the opaque theta--Mellin source in its Mellin cell. -/
theorem intrinsicEulerCAPProgram_primeCell_containsThetaMellin
    (sigma tau : ℝ) :
    containsThetaMellin
        ((intrinsicEulerCAPProgram sigma tau).expression primeCell 1) =
      true := by
  rfl

/-- The pole cell reuses the same opaque theta--Mellin source. -/
theorem intrinsicEulerCAPProgram_poleCell_containsThetaMellin
    (sigma tau : ℝ) :
    containsThetaMellin
        ((intrinsicEulerCAPProgram sigma tau).expression poleCell 0) =
      true := by
  rfl

/-- Both reciprocal channels of the collar cell evaluate to zero. -/
theorem intrinsicEulerCAPProgram_collarCell_zero
    (sigma tau : ℝ)
    (channel : Fin 2) :
    (intrinsicEulerCAPProgram sigma tau).eval collarCell channel = 0 := by
  fin_cases channel <;> rfl

/-- Both reciprocal channels of the boundary cell evaluate to zero. -/
theorem intrinsicEulerCAPProgram_boundaryCell_zero
    (sigma tau : ℝ)
    (channel : Fin 2) :
    (intrinsicEulerCAPProgram sigma tau).eval boundaryCell channel = 0 := by
  fin_cases channel <;> rfl

end NativeEulerCAPSourceCouplingAudit
end AnalyticEEP
end HatHull
end EEPRH
