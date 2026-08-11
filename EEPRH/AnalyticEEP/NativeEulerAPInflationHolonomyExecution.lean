import EEPRH.AnalyticEEP.NativeCanonicalEulerRoleLabelledAPPathExecution

/-!
# AP holonomy under one authenticated Hat inflation

The failed finite-transgression route tried to erase the nonzero Euler AP
cycle by making it a face boundary.  The operator route instead retains its
two published cocycle periods as holonomy data and transports them through
inflation.

This file proves the first non-circular finite gate.  It uses only the
published AP edge-substitution matrix and the already-authenticated
role-labelled Euler path.  It does not use a spectral zero, passivity,
critical-line admission, a determinant identity, or RH.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeEulerAPInflationHolonomyExecution

open scoped BigOperators QuadraticAlgebra
open NativeCanonicalEulerAPStokesExecution
open NativeCanonicalEulerEndpointSector
open NativeCanonicalEulerRoleLabelledAPPathExecution
open NativeEEPRoleLabelledHyperseam
open NativeEulerCAPInterRoleJunction
open NativeEulerCAPOccurrencePorts
open NativeEulerCAPTileFirst
open NativeSpectralEulerHalfPlane

noncomputable section

/-! ## Full AP holonomy, before any scalar readout -/

/-- The two exact sixth-root-valued AP periods in one chirality sector. -/
abbrev APHolonomyPair := Fin 2 → AP.XiCoeff PhaseScalar

/-- Evaluate both published AP cocycles on an edge current. -/
def fullAPHolonomy
    (path : APPathCurrent PhaseScalar) : APHolonomyPair :=
  ![apEdgePairing (AP.mu1 (R := PhaseScalar)) path,
    apEdgePairing (AP.mu2 (R := PhaseScalar)) path]

/-- Inflation on the two AP periods, read directly from the published
substitution formulas for `mu1` and `mu2`. -/
def apInflationHolonomyMatrix :
    Matrix (Fin 2) (Fin 2) (AP.XiCoeff PhaseScalar) :=
  !![
    2 + AP.xi ^ 5, 2;
    AP.xi, AP.xi
  ]

/-- Pairing a cochain against a substituted path is the same as pairing the
substituted cochain against the original path. -/
theorem apEdgePairing_substitution
    (cochain path : AP.Edge → AP.XiCoeff PhaseScalar) :
    apEdgePairing cochain
        ((AP.substitution1 (R := PhaseScalar)).mulVec path) =
      apEdgePairing
        (AP.rowMul cochain (AP.substitution1 (R := PhaseScalar))) path := by
  unfold apEdgePairing Matrix.mulVec dotProduct AP.rowMul
  calc
    (∑ edge : AP.Edge,
        cochain edge *
          ∑ source : AP.Edge,
            AP.substitution1 (R := PhaseScalar) edge source * path source) =
        ∑ source : AP.Edge,
          (∑ edge : AP.Edge,
            cochain edge *
              AP.substitution1 (R := PhaseScalar) edge source) *
            path source := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro source _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro edge _
      ring
    _ = _ := rfl

/-- AP pairing is linear in the cochain argument. -/
theorem apEdgePairing_linearCombination
    (first second : AP.XiCoeff PhaseScalar)
    (left right path : AP.Edge → AP.XiCoeff PhaseScalar) :
    apEdgePairing
        (fun edge => first * left edge + second * right edge) path =
      first * apEdgePairing left path +
        second * apEdgePairing right path := by
  unfold apEdgePairing
  simp_rw [add_mul, Finset.sum_add_distrib]
  rw [Finset.mul_sum, Finset.mul_sum]
  apply congrArg₂ (fun a b => a + b)
  · apply Finset.sum_congr rfl
    intro edge _
    ring
  · apply Finset.sum_congr rfl
    intro edge _
    ring

/-- The full, phase-sensitive AP holonomy commutes with one authenticated
edge substitution.  No coordinate is discarded. -/
theorem fullAPHolonomy_refine
    (path : APPathCurrent PhaseScalar) :
    fullAPHolonomy
        ((AP.substitution1 (R := PhaseScalar)).mulVec path) =
      apInflationHolonomyMatrix.mulVec (fullAPHolonomy path) := by
  funext basis
  fin_cases basis
  · change
      apEdgePairing (AP.mu1 (R := PhaseScalar))
          ((AP.substitution1 (R := PhaseScalar)).mulVec path) =
        (apInflationHolonomyMatrix.mulVec (fullAPHolonomy path)) 0
    rw [apEdgePairing_substitution, AP.mu1_substitution]
    rw [apEdgePairing_linearCombination]
    simp [apInflationHolonomyMatrix, fullAPHolonomy,
      Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  · change
      apEdgePairing (AP.mu2 (R := PhaseScalar))
          ((AP.substitution1 (R := PhaseScalar)).mulVec path) =
        (apInflationHolonomyMatrix.mulVec (fullAPHolonomy path)) 1
    rw [apEdgePairing_substitution, AP.mu2_substitution]
    have hcochain :
        (fun edge : AP.Edge =>
          AP.xi *
            (AP.mu1 (R := PhaseScalar) edge +
              AP.mu2 (R := PhaseScalar) edge)) =
        (fun edge : AP.Edge =>
          AP.xi * AP.mu1 (R := PhaseScalar) edge +
            AP.xi * AP.mu2 (R := PhaseScalar) edge) := by
      funext edge
      ring
    rw [hcochain, apEdgePairing_linearCombination]
    simp [apInflationHolonomyMatrix, fullAPHolonomy,
      Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

/-! ## Intrinsic algebra of the inflation holonomy -/

/-- The exact holonomy matrix has determinant one.  Inflation therefore
retains the complete two-period information rather than projecting it. -/
theorem apInflationHolonomyMatrix_det :
    Matrix.det apInflationHolonomyMatrix = 1 := by
  change Matrix.det !![
    2 + AP.xi ^ 5, 2;
    AP.xi, AP.xi
  ] = 1
  rw [Matrix.det_fin_two_of]
  apply QuadraticAlgebra.ext <;>
    apply phaseToRaw.injective <;>
    apply QuadraticAlgebra.ext <;>
    simp [AP.xi, pow_succ,
      QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]

/-- The trace is exactly three. -/
theorem apInflationHolonomyMatrix_trace :
    Matrix.trace apInflationHolonomyMatrix = 3 := by
  ext <;>
    simp [Matrix.trace, apInflationHolonomyMatrix,
      AP.xi, pow_succ, Fin.sum_univ_succ,
      QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul] <;>
    ring

/-- The published inflation holonomy obeys `M²-3M+I=0`.  Its two scale
branches are reciprocal; the continuous generator must therefore retain
both expanding and contracting hierarchy directions. -/
theorem apInflationHolonomyMatrix_quadratic :
    apInflationHolonomyMatrix * apInflationHolonomyMatrix -
        3 • apInflationHolonomyMatrix + 1 = 0 := by
  ext row column <;>
    fin_cases row <;> fin_cases column <;>
    apply phaseToRaw.injective <;>
    apply QuadraticAlgebra.ext <;>
    simp [apInflationHolonomyMatrix, AP.xi, pow_succ,
      QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul] <;>
    ring_nf

/-! ## Chiral and role-labelled Euler connection -/

/-- Preserve both chirality sectors and both AP periods. -/
abbrev ChiralAPHolonomy :=
  Fin 2 → Fin 2 → AP.XiCoeff PhaseScalar

/-- Full holonomy of a two-sector AP packet. -/
def chiralAPHolonomy
    (path : NormalizedChiralAPPath PhaseScalar) : ChiralAPHolonomy :=
  fun sector => fullAPHolonomy (path sector)

/-- The one-step inflation action on every chirality sector. -/
def inflateChiralAPHolonomy
    (holonomy : ChiralAPHolonomy) : ChiralAPHolonomy :=
  fun sector => apInflationHolonomyMatrix.mulVec (holonomy sector)

/-- Refinement of a complete chiral packet commutes with its full holonomy. -/
theorem chiralAPHolonomy_refine
    (path : NormalizedChiralAPPath PhaseScalar) :
    chiralAPHolonomy (refineNormalizedAPPath path) =
      inflateChiralAPHolonomy (chiralAPHolonomy path) := by
  funext sector
  exact fullAPHolonomy_refine (path sector)

/-- Structural induction promotes the one-step identity to every finite Hat
inflation depth. -/
theorem chiralAPHolonomy_refine_iterate
    (path : NormalizedChiralAPPath PhaseScalar) :
    ∀ depth : ℕ,
      chiralAPHolonomy
          ((refineNormalizedAPPath^[depth]) path) =
        (inflateChiralAPHolonomy^[depth])
          (chiralAPHolonomy path) := by
  intro depth
  induction depth generalizing path with
  | zero => rfl
  | succ depth ih =>
      rw [Function.iterate_succ_apply',
        Function.iterate_succ_apply',
        chiralAPHolonomy_refine, ih]

/-- A finite Euler connection is the authenticated AP path for every
arithmetic role at one actual CAP occurrence. -/
def finiteEulerAPConnection
    (occurrence : CAPOccurrence)
    (endpoint : CanonicalEulerEndpoint) :
    EEPPortRole → NormalizedChiralAPPath PhaseScalar :=
  fun role => authenticatedEndpointRoleAPPath role occurrence endpoint

/-- Refine every arithmetic role without mixing or dropping its AP state. -/
def refineFiniteEulerAPConnection
    (connection : EEPPortRole → NormalizedChiralAPPath PhaseScalar) :
    EEPPortRole → NormalizedChiralAPPath PhaseScalar :=
  fun role => refineNormalizedAPPath (connection role)

/-- Read every role, chirality sector and AP period of a finite connection. -/
def finiteEulerConnectionHolonomy
    (connection : EEPPortRole → NormalizedChiralAPPath PhaseScalar) :
    EEPPortRole → ChiralAPHolonomy :=
  fun role => chiralAPHolonomy (connection role)

/-- Inflate every role's holonomy through the same published AP action. -/
def inflateFiniteEulerConnectionHolonomy
    (holonomy : EEPPortRole → ChiralAPHolonomy) :
    EEPPortRole → ChiralAPHolonomy :=
  fun role => inflateChiralAPHolonomy (holonomy role)

/-- **Finite suspension-connection gate.**  The complete role-labelled,
phase-sensitive Euler AP holonomy commutes with one authenticated Hat/CAP
refinement.  It holds for every endpoint, before any zero is inspected. -/
theorem finiteEulerConnectionHolonomy_refine
    (occurrence : CAPOccurrence)
    (endpoint : CanonicalEulerEndpoint) :
    finiteEulerConnectionHolonomy
        (refineFiniteEulerAPConnection
          (finiteEulerAPConnection occurrence endpoint)) =
      inflateFiniteEulerConnectionHolonomy
        (finiteEulerConnectionHolonomy
          (finiteEulerAPConnection occurrence endpoint)) := by
  funext role
  exact chiralAPHolonomy_refine
    (finiteEulerAPConnection occurrence endpoint role)

/-- Package the finite acceptance criterion independently of the particular
Euler endpoint. -/
def HasAuthenticatedEulerAPInflationHolonomy : Prop :=
  ∀ occurrence : CAPOccurrence,
    ∀ endpoint : CanonicalEulerEndpoint,
      finiteEulerConnectionHolonomy
          (refineFiniteEulerAPConnection
            (finiteEulerAPConnection occurrence endpoint)) =
        inflateFiniteEulerConnectionHolonomy
          (finiteEulerConnectionHolonomy
            (finiteEulerAPConnection occurrence endpoint))

/-- The authenticated finite holonomy gate is inhabited. -/
theorem hasAuthenticatedEulerAPInflationHolonomy :
    HasAuthenticatedEulerAPInflationHolonomy := by
  intro occurrence endpoint
  exact finiteEulerConnectionHolonomy_refine occurrence endpoint

end

end NativeEulerAPInflationHolonomyExecution
end AnalyticEEP
end HatHull
end EEPRH
