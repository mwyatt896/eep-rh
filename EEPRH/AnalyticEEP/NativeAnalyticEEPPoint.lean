import EEPRH.AnalyticEEP.NativeXiMellinEnergy

/-!
# A single-source analytic EEP point

This file replaces the earlier presentation in which the completed Xi
coordinate, legal Hat hierarchy, Mellin transfer, and Mellin mode could look
like separately supplied pieces of data.  A `NativeAnalyticEEPPoint` contains
only a native spectral parameter.  Its analytic current and every observable
below are definitions derived from that one source.

This is the dependency firewall for the RH-facing development:

* no arbitrary phase coordinate can be inserted;
* no arbitrary legal hierarchy can be inserted;
* no arbitrary Mellin mode can be inserted; and
* no passivity, reservoir, zero-location, or RH premise occurs in the type.

The theorems at the end identify the derived observables with the previously
proved native EEP constructions.  They establish source coherence and exact
Hat-scale covariance.  They do **not** manufacture the still-required
lossless detail-channel estimate.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeAnalyticEEP

open scoped Classical RealInnerProductSpace
open MeasureTheory Set
open NativeSpectralEulerHalfPlane
open NativeSpectralParameterPlane
open NativeSpectralThetaMellinBridge
open NativeSplitMellinContinuation
open NativePhaseRationalReservoir
open NativeEulerLegalHierarchyState
open NativeCompletedXiEEP
open NativeSpectralHatCoupling
open NativeXiHatOperator
open NativeXiMellinEnergy

noncomputable section

/-! ## The source and its native current -/

/--
One intrinsic analytic EEP point.  The only stored data are the two native
spectral parameters.  In particular, none of its analytic or geometric
readouts is a user-supplied field.
-/
structure NativeAnalyticEEPPoint where
  sigma : ℝ
  tau : ℝ
  deriving DecidableEq

namespace NativeAnalyticEEPPoint

/-- The canonical point at the native parameter `(σ, τ)`. -/
def point (σ τ : ℝ) : NativeAnalyticEEPPoint :=
  ⟨σ, τ⟩

/--
The local analytic current carried by a point.  This is the paired native
large-time theta density, not an externally attached Xi coordinate.
-/
def currentDensity
    (source : NativeAnalyticEEPPoint) :
    ℝ → PhaseScalar :=
  pairedLargeTimeDensity source.sigma source.tau

/-- The native current is Bochner integrable beyond the self-dual scale. -/
theorem currentDensity_integrable
    (source : NativeAnalyticEEPPoint) :
    IntegrableOn source.currentDensity (Ioi 1) := by
  exact pairedLargeTimeDensity_integrableOn source.sigma source.tau

/-! ## All readouts are derived from the current -/

/-- Mellin accumulation of the intrinsic current. -/
def mellinIntegral
    (source : NativeAnalyticEEPPoint) : PhaseScalar :=
  ∫ scale : ℝ in Ioi 1, source.currentDensity scale

/--
The completed outer coordinate obtained from the current by the native pole
product and neutral half-reservoir normalization.
-/
def coordinate
    (source : NativeAnalyticEEPPoint) : PhaseScalar :=
  nativeHalf +
    nativeQuarter *
      (nativeS source.sigma source.tau *
        nativeSSubOne source.sigma source.tau) *
      source.mellinIntegral

/-- The exact inverse-limit legal Hat hierarchy of the derived coordinate. -/
def legalHierarchy
    (source : NativeAnalyticEEPPoint) :
    CompletedLegalPhaseHierarchy :=
  phaseLegalHierarchy source.coordinate

/-- The finite legal representative at hierarchy depth `level`. -/
def finiteHierarchy
    (source : NativeAnalyticEEPPoint)
    (level : ℕ) :
    FinitePhaseHierarchyState level :=
  source.legalHierarchy.finite level

/-- The current-induced bounded Hat transfer. -/
def mellinTransfer
    (source : NativeAnalyticEEPPoint) :
    SpectralHatHilbert →L[ℝ] SpectralHatHilbert :=
  spectralHatMultiplicationOperator source.mellinIntegral

/-- The current-induced Mellin mode on the fixed legal Hat test state. -/
def mellinMode
    (source : NativeAnalyticEEPPoint) : SpectralHatHilbert :=
  source.mellinTransfer xiOperatorTestState

/--
The outer Euler boundary readout.  It is definitionally derived from the
same current as the hierarchy and Mellin mode.
-/
def outerBoundary
    (source : NativeAnalyticEEPPoint) : PhaseScalar :=
  source.coordinate

/-! ## Agreement with the established native objects -/

@[simp]
theorem currentDensity_point
    (σ τ scale : ℝ) :
    (point σ τ).currentDensity scale =
      pairedLargeTimeDensity σ τ scale :=
  rfl

@[simp]
theorem mellinIntegral_point
    (σ τ : ℝ) :
    (point σ τ).mellinIntegral =
      pairedMellinIntegral σ τ :=
  rfl

@[simp]
theorem coordinate_point
    (σ τ : ℝ) :
    (point σ τ).coordinate = nativeXiEEP σ τ :=
  rfl

@[simp]
theorem legalHierarchy_point
    (σ τ : ℝ) :
    (point σ τ).legalHierarchy =
      nativeXiEEPLegalHierarchy σ τ :=
  rfl

@[simp]
theorem finiteHierarchy_point
    (σ τ : ℝ)
    (level : ℕ) :
    (point σ τ).finiteHierarchy level =
      nativeXiEEPStateAtLevel level σ τ :=
  rfl

@[simp]
theorem mellinTransfer_point
    (σ τ : ℝ) :
    (point σ τ).mellinTransfer =
      pairedMellinHatTransfer σ τ :=
  rfl

@[simp]
theorem mellinMode_point
    (σ τ : ℝ) :
    (point σ τ).mellinMode =
      pairedMellinHatMode σ τ :=
  rfl

@[simp]
theorem outerBoundary_point
    (σ τ : ℝ) :
    (point σ τ).outerBoundary = nativeXiEEP σ τ :=
  rfl

/-! ## Native hierarchy, scale, and reflection laws -/

/-- The finite states of one source obey exact legal PF refinement. -/
theorem finiteHierarchy_refine
    (source : NativeAnalyticEEPPoint)
    {lower upper : ℕ}
    (h : lower ≤ upper) :
    finitePhaseRefine h (source.finiteHierarchy lower) =
      source.finiteHierarchy upper := by
  exact source.legalHierarchy.refine h

/-- Every finite state realizes the same completed state. -/
theorem finiteHierarchy_realizes
    (source : NativeAnalyticEEPPoint)
    (level : ℕ) :
    finitePhaseToCompletion level (source.finiteHierarchy level) =
      source.legalHierarchy.completed := by
  exact source.legalHierarchy.realizes level

/-- The current-induced transfer commutes exactly with Hat inflation scale. -/
theorem mellinTransfer_commutes_scale
    (source : NativeAnalyticEEPPoint) :
    coupledHatScaleShiftOperator.comp source.mellinTransfer =
      source.mellinTransfer.comp coupledHatScaleShiftOperator := by
  exact spectralHatMultiplication_comp_scale source.mellinIntegral

/-- The current-induced Mellin mode is critically reflective. -/
theorem mellinMode_reflection
    (σ τ : ℝ) :
    (point (reflectedSigma σ) (-τ)).mellinMode =
      (point σ τ).mellinMode := by
  simpa using pairedMellinHatMode_reflection σ τ

/-- The current-derived coordinate is critically reflective. -/
theorem coordinate_reflection
    (σ τ : ℝ) :
    (point (reflectedSigma σ) (-τ)).coordinate =
      (point σ τ).coordinate := by
  simpa using nativeXiEEP_reflection σ τ

/-- The current-derived legal hierarchy is critically reflective. -/
theorem legalHierarchy_reflection
    (σ τ : ℝ) :
    (point (reflectedSigma σ) (-τ)).legalHierarchy =
      (point σ τ).legalHierarchy := by
  simpa using nativeXiEEPLegalHierarchy_reflection σ τ

/-! ## Dependency-firewall statements -/

/-- The outer boundary is not an independent field: it is the coordinate. -/
theorem outerBoundary_eq_coordinate
    (source : NativeAnalyticEEPPoint) :
    source.outerBoundary = source.coordinate :=
  rfl

/-- The hierarchy root reads exactly the current-derived coordinate. -/
theorem evaluateRootPhase_finiteHierarchy
    (source : NativeAnalyticEEPPoint) :
    evaluateRootPhase (source.finiteHierarchy 0) =
      source.coordinate := by
  exact evaluateRootPhase_rootPhaseState source.coordinate

/--
The Mellin mode vanishes exactly when the current's Mellin coefficient
vanishes.  This prevents a completed-Xi zero from erasing the underlying
Mellin current by definitional collapse.
-/
theorem mellinMode_eq_zero_iff
    (source : NativeAnalyticEEPPoint) :
    source.mellinMode = 0 ↔ source.mellinIntegral = 0 := by
  exact spectralHatMultiplication_testState_eq_zero_iff
    source.mellinIntegral

/--
An outer-coordinate zero does not collapse the current.  The same intrinsic
point still carries a nonzero Mellin coefficient and a nonzero Hat mode.
-/
theorem current_noncollapse_at_outer_zero
    {σ τ : ℝ}
    (hzero : (point σ τ).outerBoundary = 0) :
    (point σ τ).mellinIntegral ≠ 0 ∧
      (point σ τ).mellinMode ≠ 0 := by
  have hXi : nativeXiEEP σ τ = 0 := by
    simpa using hzero
  exact
    ⟨pairedMellinIntegral_ne_zero_of_nativeXiEEP_eq_zero hXi,
      pairedMellinHatMode_ne_zero_of_nativeXiEEP_eq_zero hXi⟩

end NativeAnalyticEEPPoint
end
end NativeAnalyticEEP
end AnalyticEEP
end HatHull
end EEPRH
