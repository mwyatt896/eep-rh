import EEPRH.AnalyticEEP.NativeCanonicalEulerCAPCoordinates
import EEPRH.AnalyticEEP.NativeCompletedXiEEP
import EEPRH.AnalyticEEP.NativePhaseRationalReservoir

/-!
# A coupled canonical Euler packet on the all-strip theta carrier

Two earlier constructions had complementary strengths.

* `finiteEulerCAPJunctionSource` couples the arithmetic roles by native Fold,
  but its Euler-product convergence theorem is available only for `Re(s) > 1`.
* `intrinsicEulerCAPCurrent` exists for every spectral parameter and projects
  to the completed Xi boundary, but its five root cells are an additive
  partition and do not themselves satisfy the typed finite-junction port
  orientation.

This file constructs the missing common packet directly from the everywhere
defined centered-theta data.  Its primitive roles are the paired Mellin
current, the pole-product weight, and the neutral half reservoir.  Native
Fold forms the weighted collar, and native addition forms the completed
boundary:

`collar = weight * Mellin`,

`boundary = neutral + collar = Xi_EEP`.

No zero, endpoint admission, positivity, critical-line condition, or RH
premise occurs in the construction.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCanonicalEulerAnalyticPacket

open NativeCompletedXiEEP
open NativeCanonicalEulerCAPCoordinates
open NativeEulerCAPTileFirst
open NativePhaseRationalReservoir
open NativeSpectralEulerHalfPlane

noncomputable section

/-! ## The coupled all-strip role values -/

/-- The paired theta--Mellin source. -/
def analyticEulerMellinSource (sigma tau : ℝ) : PhaseScalar :=
  pairedMellinIntegral sigma tau

/-- The native pole-product weight `1/4 s(s-1)`. -/
def analyticEulerWeightSource (sigma tau : ℝ) : PhaseScalar :=
  nativeQuarter * (nativeS sigma tau * nativeSSubOne sigma tau)

/-- The neutral theta reservoir. -/
def analyticEulerNeutralSource : PhaseScalar := nativeHalf

/-- Native Fold of the pole-product weight with the Mellin source. -/
def analyticEulerCollarSource (sigma tau : ℝ) : PhaseScalar :=
  analyticEulerWeightSource sigma tau *
    analyticEulerMellinSource sigma tau

/-- Completed outer boundary obtained by native addition. -/
def analyticEulerBoundarySource (sigma tau : ℝ) : PhaseScalar :=
  analyticEulerNeutralSource + analyticEulerCollarSource sigma tau

@[simp]
theorem analyticEulerBoundarySource_eq_nativeXiEEP
    (sigma tau : ℝ) :
    analyticEulerBoundarySource sigma tau = nativeXiEEP sigma tau := by
  simp [analyticEulerBoundarySource, analyticEulerNeutralSource,
    analyticEulerCollarSource, analyticEulerWeightSource,
    analyticEulerMellinSource, nativeXiEEP]

/-! ## A typed nonlinear CAP source -/

/-- The five coupled all-strip roles.  The three inputs and collar use the
contracting reciprocal orientation; their completed boundary uses the
expanding orientation. -/
def canonicalEulerAnalyticSource
    (sigma tau : ℝ) :
    EulerCAPCellKind → Fin 2 → PhaseScalar :=
  ![
    ![0, analyticEulerMellinSource sigma tau],
    ![0, analyticEulerWeightSource sigma tau],
    ![0, analyticEulerNeutralSource],
    ![0, analyticEulerCollarSource sigma tau],
    ![analyticEulerBoundarySource sigma tau, 0]
  ]

/-- Five local equations: authenticate the three primitive theta roles, Fold
the collar, and add the neutral reservoir into the exterior boundary. -/
def canonicalEulerAnalyticDefect
    (sigma tau : ℝ)
    (source : EulerCAPCellKind → Fin 2 → PhaseScalar) :
    Fin 5 → PhaseScalar :=
  ![
    source primeCell 1 - analyticEulerMellinSource sigma tau,
    source archimedeanCell 1 - analyticEulerWeightSource sigma tau,
    source poleCell 1 - analyticEulerNeutralSource,
    source collarCell 1 -
      source archimedeanCell 1 * source primeCell 1,
    source boundaryCell 0 -
      (source poleCell 1 + source collarCell 1)
  ]

/-- Complete typed legality of the all-strip analytic packet. -/
def SatisfiesCanonicalEulerAnalyticJunction
    (sigma tau : ℝ)
    (source : EulerCAPCellKind → Fin 2 → PhaseScalar) : Prop :=
  canonicalEulerAnalyticDefect sigma tau source = 0 ∧
    source primeCell 0 = 0 ∧
    source archimedeanCell 0 = 0 ∧
    source poleCell 0 = 0 ∧
    source collarCell 0 = 0 ∧
    source boundaryCell 1 = 0

@[simp]
theorem canonicalEulerAnalyticSource_defect_zero
    (sigma tau : ℝ) :
    canonicalEulerAnalyticDefect sigma tau
      (canonicalEulerAnalyticSource sigma tau) = 0 := by
  funext index
  fin_cases index <;>
    simp [canonicalEulerAnalyticDefect,
      canonicalEulerAnalyticSource,
      analyticEulerCollarSource, analyticEulerBoundarySource,
      primeCell, archimedeanCell, poleCell, collarCell, boundaryCell]

theorem canonicalEulerAnalyticSource_legal
    (sigma tau : ℝ) :
    SatisfiesCanonicalEulerAnalyticJunction sigma tau
      (canonicalEulerAnalyticSource sigma tau) := by
  refine ⟨canonicalEulerAnalyticSource_defect_zero sigma tau, ?_⟩
  simp [canonicalEulerAnalyticSource,
    primeCell, archimedeanCell, poleCell, collarCell, boundaryCell]

/-- The all-strip typed junction has exactly one legal root packet. -/
theorem canonicalEulerAnalyticSource_unique
    (sigma tau : ℝ)
    {source : EulerCAPCellKind → Fin 2 → PhaseScalar}
    (hsource :
      SatisfiesCanonicalEulerAnalyticJunction sigma tau source) :
    source = canonicalEulerAnalyticSource sigma tau := by
  rcases hsource with
    ⟨hdefect, hp0, ha0, ho0, hc0, hb1⟩
  have hp1 := congrFun hdefect 0
  have ha1 := congrFun hdefect 1
  have ho1 := congrFun hdefect 2
  have hc1 := congrFun hdefect 3
  have hb0 := congrFun hdefect 4
  simp [canonicalEulerAnalyticDefect,
    primeCell, archimedeanCell, poleCell, collarCell, boundaryCell]
      at hp1 ha1 ho1 hc1 hb0
  have hp0' : source 0 0 = 0 := by simpa [primeCell] using hp0
  have ha0' : source 1 0 = 0 := by simpa [archimedeanCell] using ha0
  have ho0' : source 2 0 = 0 := by simpa [poleCell] using ho0
  have hc0' : source 3 0 = 0 := by simpa [collarCell] using hc0
  have hb1' : source 4 1 = 0 := by simpa [boundaryCell] using hb1
  have hp1' : source 0 1 =
      analyticEulerMellinSource sigma tau := sub_eq_zero.mp hp1
  have ha1' : source 1 1 =
      analyticEulerWeightSource sigma tau := sub_eq_zero.mp ha1
  have ho1' : source 2 1 =
      analyticEulerNeutralSource := sub_eq_zero.mp ho1
  have hc1' : source 3 1 =
      analyticEulerCollarSource sigma tau := by
    rw [sub_eq_zero] at hc1
    rw [hc1, hp1', ha1']
    rfl
  have hb0' : source 4 0 =
      analyticEulerBoundarySource sigma tau := by
    rw [sub_eq_zero] at hb0
    rw [hb0, ho1', hc1']
    rfl
  funext kind channel
  fin_cases kind <;> fin_cases channel <;>
    simp [canonicalEulerAnalyticSource,
      primeCell, archimedeanCell, poleCell, collarCell, boundaryCell,
      hp0', ha0', ho0', hc0', hb1', hp1', ha1', ho1', hc1', hb0']

/-! ## Concrete completed CAP current -/

/-- Complete the coupled all-strip packet solely by authenticated CAP
refinement. -/
def canonicalEulerAnalyticCurrent
    (sigma tau : ℝ) :
    CompletedClosedEulerCAPCurrent PhaseScalar :=
  CompletedClosedEulerCAPCurrent.ofSeed
    { coordinate := fun kind =>
        reciprocalToClosedCAPCoordinates
          (canonicalEulerAnalyticSource sigma tau kind) }

@[simp]
theorem canonicalEulerAnalyticCurrent_root_decode
    (sigma tau : ℝ) (kind : EulerCAPCellKind) :
    closedCAPCoordinatesToReciprocal
        (((canonicalEulerAnalyticCurrent sigma tau).coordinateLayer 0)
          |>.coordinate kind) =
      canonicalEulerAnalyticSource sigma tau kind := by
  simp [canonicalEulerAnalyticCurrent,
    CompletedClosedEulerCAPCurrent.ofSeed,
    closedCAPCoordinatesToReciprocal_roundtrip]

/-- Root decoding retains the nonlinear all-strip junction law. -/
theorem canonicalEulerAnalyticCurrent_root_legal
    (sigma tau : ℝ) :
    SatisfiesCanonicalEulerAnalyticJunction sigma tau
      (fun kind =>
        closedCAPCoordinatesToReciprocal
          (((canonicalEulerAnalyticCurrent sigma tau).coordinateLayer 0)
            |>.coordinate kind)) := by
  simpa only [canonicalEulerAnalyticCurrent_root_decode] using
    canonicalEulerAnalyticSource_legal sigma tau

/-- Its exterior role is the completed intrinsic Xi boundary. -/
@[simp]
theorem canonicalEulerAnalyticCurrent_boundary
    (sigma tau : ℝ) :
    closedCAPCoordinatesToReciprocal
        (((canonicalEulerAnalyticCurrent sigma tau).coordinateLayer 0)
          |>.coordinate boundaryCell) 0 =
      nativeXiEEP sigma tau := by
  rw [canonicalEulerAnalyticCurrent_root_decode]
  simp [canonicalEulerAnalyticSource,
    boundaryCell, analyticEulerBoundarySource_eq_nativeXiEEP]

/-- Its prime-role root decode is the same paired Mellin current as the
earlier intrinsic additive partition. -/
@[simp]
theorem canonicalEulerAnalyticCurrent_mellin
    (sigma tau : ℝ) :
    closedCAPCoordinatesToReciprocal
        (((canonicalEulerAnalyticCurrent sigma tau).coordinateLayer 0)
          |>.coordinate primeCell) 1 =
      pairedMellinIntegral sigma tau := by
  rw [canonicalEulerAnalyticCurrent_root_decode]
  simp [canonicalEulerAnalyticSource,
    primeCell, analyticEulerMellinSource]

/-! ## Nondegeneracy of the native neutral source -/

/-- The neutral half reservoir is nonzero in the native phase field. -/
theorem analyticEulerNeutralSource_ne_zero :
    analyticEulerNeutralSource ≠ 0 := by
  intro hzero
  have hone := nativeHalf_add_nativeHalf
  rw [← analyticEulerNeutralSource, hzero, zero_add] at hone
  exact zero_ne_one hone

end

end NativeCanonicalEulerAnalyticPacket
end AnalyticEEP
end HatHull
end EEPRH
