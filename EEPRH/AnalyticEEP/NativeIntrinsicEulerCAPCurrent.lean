import EEPRH.AnalyticEEP.NativeEulerCAPTileFirst
import EEPRH.AnalyticEEP.NativeCompletedXiEEP
import EEPRH.AnalyticEEP.NativeHatFrequencyModule
import EEPRH.AnalyticEEP.NativeXiMellinEnergy

/-!
# The intrinsic Euler current on the tile-first CAP carrier

This file constructs the finite seed and its completed refinement tower
before taking any scalar boundary coordinate.  The seed is a five-cell CAP
current over the native phase ring.  Its Archimedean normalization, pole
coupling, and paired arithmetic Mellin current are stored as coefficients of
closed CAP face cycles.

The scalar `nativeXiEEP` and the spectral Mellin mode are then proved to be
projections of that one completed tile current.  No generic phase hierarchy
serializer is used.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeIntrinsicEulerCAPCurrent

open scoped BigOperators QuadraticAlgebra RealInnerProductSpace
open NativeEulerCAPTileFirst
open NativeSpectralEulerHalfPlane
open NativePhaseRationalReservoir
open NativeCompletedXiEEP
open NativeSpectralHatCoupling
open NativeXiHatOperator
open NativeXiMellinEnergy
open NativeHatFrequencyModule

noncomputable section

/-- Embed a native phase amplitude as the scalar part of a CAP coefficient. -/
def phaseCAPCoefficient
    (value : PhaseScalar) : AP.XiCoeff PhaseScalar :=
  algebraMap PhaseScalar (AP.XiCoeff PhaseScalar) value

@[simp]
theorem phaseCAPCoefficient_re
    (value : PhaseScalar) :
    (phaseCAPCoefficient value).re = value :=
  rfl

@[simp]
theorem phaseCAPCoefficient_im
    (value : PhaseScalar) :
    (phaseCAPCoefficient value).im = 0 :=
  rfl

/-- Embed one real Hat scale as a native phase value. -/
def phaseRealScale (value : ℝ) : PhaseScalar :=
  realToPhaseHom value

/--
Convert expanding/contracting reciprocal amplitudes to integral-companion
coordinates and then to the two published closed CAP cycles.
-/
def reciprocalToClosedCAPCoordinates
    (reciprocal : Fin 2 → PhaseScalar) :
    Fin 2 → AP.XiCoeff PhaseScalar :=
  let companionSecond : PhaseScalar :=
    phaseRealScale (etaReal - etaConjReal)⁻¹ *
      (reciprocal 0 - reciprocal 1)
  let companionFirst : PhaseScalar :=
    reciprocal 0 - phaseRealScale etaReal * companionSecond
  let secondCAP := phaseCAPCoefficient companionSecond
  ![
    secondCAP,
    phaseCAPCoefficient companionFirst + AP.xi * secondCAP
  ]

/-- Recover the two reciprocal amplitudes from closed CAP coordinates. -/
def closedCAPCoordinatesToReciprocal
    (closed : Fin 2 → AP.XiCoeff PhaseScalar) :
    Fin 2 → PhaseScalar :=
  let companionSecond := (closed 0).re
  let companionFirst := (-AP.xi * closed 0 + closed 1).re
  ![
    companionFirst + phaseRealScale etaReal * companionSecond,
    companionFirst + phaseRealScale etaConjReal * companionSecond
  ]

/-- The closed CAP chart faithfully realizes both reciprocal channels. -/
theorem closedCAPCoordinatesToReciprocal_roundtrip
    (reciprocal : Fin 2 → PhaseScalar) :
    closedCAPCoordinatesToReciprocal
        (reciprocalToClosedCAPCoordinates reciprocal) =
      reciprocal := by
  have hgap : etaReal - etaConjReal ≠ 0 :=
    sub_ne_zero.mpr etaReal_ne_etaConjReal
  have hscale :
      phaseRealScale (etaReal - etaConjReal) *
          phaseRealScale (etaReal - etaConjReal)⁻¹ = 1 := by
    rw [phaseRealScale, phaseRealScale, ← map_mul]
    simp [hgap]
  have hdelta :
      phaseRealScale etaReal - phaseRealScale etaConjReal =
        phaseRealScale (etaReal - etaConjReal) := by
    rw [phaseRealScale, phaseRealScale, phaseRealScale, map_sub]
  funext channel
  fin_cases channel
  · simp [closedCAPCoordinatesToReciprocal,
      reciprocalToClosedCAPCoordinates,
      phaseCAPCoefficient]
  · simp [closedCAPCoordinatesToReciprocal,
      reciprocalToClosedCAPCoordinates,
      phaseCAPCoefficient]
    calc
      reciprocal 0 -
            phaseRealScale etaReal *
              (phaseRealScale (etaReal - etaConjReal)⁻¹ *
                (reciprocal 0 - reciprocal 1)) +
          phaseRealScale etaConjReal *
              (phaseRealScale (etaReal - etaConjReal)⁻¹ *
                (reciprocal 0 - reciprocal 1)) =
          reciprocal 0 -
            (phaseRealScale etaReal - phaseRealScale etaConjReal) *
              (phaseRealScale (etaReal - etaConjReal)⁻¹ *
                (reciprocal 0 - reciprocal 1)) := by ring
      _ = reciprocal 0 -
            phaseRealScale (etaReal - etaConjReal) *
              (phaseRealScale (etaReal - etaConjReal)⁻¹ *
                (reciprocal 0 - reciprocal 1)) := by rw [hdelta]
      _ = reciprocal 1 := by
        rw [← mul_assoc, hscale, one_mul]
        ring

/-- Diagonal reciprocal scale action. -/
def refineReciprocalCAPAmplitude
    (reciprocal : Fin 2 → PhaseScalar) :
    Fin 2 → PhaseScalar :=
  ![
    phaseRealScale etaReal * reciprocal 0,
    phaseRealScale etaConjReal * reciprocal 1
  ]

/-- Integral companion coordinates underlying the two reciprocal channels. -/
def reciprocalToPhaseCompanion
    (reciprocal : Fin 2 → PhaseScalar) : Fin 2 → PhaseScalar :=
  let second :=
    phaseRealScale (etaReal - etaConjReal)⁻¹ *
      (reciprocal 0 - reciprocal 1)
  ![reciprocal 0 - phaseRealScale etaReal * second, second]

/-- The occurrence-derived companion substitution `(a,b) ↦ (-b,a+3b)`. -/
def refinePhaseCompanion
    (companion : Fin 2 → PhaseScalar) : Fin 2 → PhaseScalar :=
  ![-companion 1, companion 0 + 3 * companion 1]

/-- Realize companion coordinates as the two concrete closed CAP cycles. -/
def phaseCompanionToClosedCAPCoordinates
    (companion : Fin 2 → PhaseScalar) :
    Fin 2 → AP.XiCoeff PhaseScalar :=
  ![
    phaseCAPCoefficient (companion 1),
    phaseCAPCoefficient (companion 0) +
      AP.xi * phaseCAPCoefficient (companion 1)
  ]

theorem reciprocalToClosedCAPCoordinates_eq_companion
    (reciprocal : Fin 2 → PhaseScalar) :
    reciprocalToClosedCAPCoordinates reciprocal =
      phaseCompanionToClosedCAPCoordinates
        (reciprocalToPhaseCompanion reciprocal) := by
  rfl

/-- Concrete CAP refinement is the integral companion substitution. -/
theorem refineClosedCoordinates_phaseCompanion
    (companion : Fin 2 → PhaseScalar) :
    refineClosedCoordinates
        (phaseCompanionToClosedCAPCoordinates companion) =
      phaseCompanionToClosedCAPCoordinates
        (refinePhaseCompanion companion) := by
  have h2re : ((2 : AP.XiCoeff PhaseScalar).re) = 2 := rfl
  have h2im : ((2 : AP.XiCoeff PhaseScalar).im) = 0 := rfl
  have h3re : ((3 : AP.XiCoeff PhaseScalar).re) = 3 := rfl
  have h3im : ((3 : AP.XiCoeff PhaseScalar).im) = 0 := rfl
  funext channel
  fin_cases channel <;>
    ext <;>
    simp [refineClosedCoordinates,
      phaseCompanionToClosedCAPCoordinates,
      refinePhaseCompanion, phaseCAPCoefficient, AP.xi_sq] <;>
    (try simp only [h2re, h2im, h3re, h3im]) <;>
    (try simp) <;>
    ring

set_option maxHeartbeats 1000000 in
/-- Companion refinement diagonalizes into the reciprocal Hat scales. -/
theorem refinePhaseCompanion_reciprocalToPhaseCompanion
    (reciprocal : Fin 2 → PhaseScalar) :
    refinePhaseCompanion
        (reciprocalToPhaseCompanion reciprocal) =
      reciprocalToPhaseCompanion
        (refineReciprocalCAPAmplitude reciprocal) := by
  have hgap : etaReal - etaConjReal ≠ 0 :=
    sub_ne_zero.mpr etaReal_ne_etaConjReal
  have hscale :
      phaseRealScale (etaReal - etaConjReal)⁻¹ *
          phaseRealScale (etaReal - etaConjReal) = 1 := by
    rw [phaseRealScale, phaseRealScale, ← map_mul]
    simp [hgap]
  have hdelta :
      phaseRealScale (etaReal - etaConjReal) =
        phaseRealScale etaReal - phaseRealScale etaConjReal := by
    rw [phaseRealScale, phaseRealScale, phaseRealScale, map_sub]
  have hscaleExpanded :
      phaseRealScale (etaReal - etaConjReal)⁻¹ *
          (phaseRealScale etaReal - phaseRealScale etaConjReal) = 1 := by
    rw [← hdelta]
    exact hscale
  have heta :
      phaseRealScale etaReal ^ 2 =
        3 * phaseRealScale etaReal - 1 := by
    have hreal : etaReal ^ 2 = 3 * etaReal - 1 := by
      nlinarith [etaReal_relation]
    change (realToPhaseHom etaReal) ^ 2 =
      3 * realToPhaseHom etaReal - 1
    simpa only [map_pow, map_sub, map_ofNat, map_mul, map_one] using
      congrArg realToPhaseHom hreal
  have hproduct :
      phaseRealScale etaReal * phaseRealScale etaConjReal = 1 := by
    rw [phaseRealScale, phaseRealScale, ← map_mul,
      etaReal_mul_etaConjReal, map_one]
  have hsumReal : etaReal + etaConjReal = 3 := by
    rw [etaReal, etaConjReal]
    ring
  have hsum :
      phaseRealScale etaReal + phaseRealScale etaConjReal = 3 := by
    change realToPhaseHom etaReal + realToPhaseHom etaConjReal = 3
    simpa only [map_add, map_ofNat] using
      congrArg realToPhaseHom hsumReal
  have hfactor :
      (3 * phaseRealScale etaReal - 2) *
          phaseRealScale (etaReal - etaConjReal)⁻¹ =
        phaseRealScale etaReal := by
    have hnum :
        3 * phaseRealScale etaReal - 2 =
          phaseRealScale etaReal *
            (phaseRealScale etaReal - phaseRealScale etaConjReal) := by
      calc
        3 * phaseRealScale etaReal - 2 =
            (phaseRealScale etaReal + phaseRealScale etaConjReal) *
                phaseRealScale etaReal - 2 := by rw [hsum]
        _ = phaseRealScale etaReal * phaseRealScale etaReal - 1 := by
          rw [add_mul, mul_comm
            (phaseRealScale etaConjReal) (phaseRealScale etaReal),
            hproduct]
          ring
        _ = phaseRealScale etaReal *
              (phaseRealScale etaReal - phaseRealScale etaConjReal) := by
          rw [mul_sub, hproduct]
    rw [hnum]
    rw [show phaseRealScale etaReal - phaseRealScale etaConjReal =
        phaseRealScale (etaReal - etaConjReal) by
      rw [phaseRealScale, phaseRealScale, phaseRealScale, map_sub]]
    rw [mul_assoc, show
      phaseRealScale (etaReal - etaConjReal) *
          phaseRealScale (etaReal - etaConjReal)⁻¹ = 1 by
      rw [mul_comm, hscale]]
    ring
  funext channel
  fin_cases channel
  · simp [refinePhaseCompanion, reciprocalToPhaseCompanion,
      refineReciprocalCAPAmplitude]
    ring_nf
    rw [heta]
    rw [mul_assoc
        (phaseRealScale (etaReal - etaConjReal)⁻¹ * reciprocal 1)
        (phaseRealScale etaReal) (phaseRealScale etaConjReal),
      hproduct, mul_one]
    linear_combination reciprocal 0 * hfactor
  · simp [refinePhaseCompanion, reciprocalToPhaseCompanion,
      refineReciprocalCAPAmplitude]
    ring_nf
    linear_combination
      (-reciprocal 0) * hscaleExpanded +
        ((reciprocal 1 - reciprocal 0) *
          phaseRealScale (etaReal - etaConjReal)⁻¹) * hsum

/-- The full reciprocal-to-CAP chart commutes with native refinement. -/
theorem refineClosedCoordinates_reciprocalToClosed
    (reciprocal : Fin 2 → PhaseScalar) :
    refineClosedCoordinates
        (reciprocalToClosedCAPCoordinates reciprocal) =
      reciprocalToClosedCAPCoordinates
        (refineReciprocalCAPAmplitude reciprocal) := by
  rw [reciprocalToClosedCAPCoordinates_eq_companion,
    refineClosedCoordinates_phaseCompanion,
    refinePhaseCompanion_reciprocalToPhaseCompanion,
    reciprocalToClosedCAPCoordinates_eq_companion]

set_option maxHeartbeats 1000000 in
/--
The occurrence-derived closed-cycle refinement becomes diagonal in the two
reciprocal Hat scale channels.
-/
theorem closedCAPCoordinatesToReciprocal_refine
    (reciprocal : Fin 2 → PhaseScalar) :
    closedCAPCoordinatesToReciprocal
        (refineClosedCoordinates
          (reciprocalToClosedCAPCoordinates reciprocal)) =
      refineReciprocalCAPAmplitude reciprocal := by
  have hgap : etaReal - etaConjReal ≠ 0 :=
    sub_ne_zero.mpr etaReal_ne_etaConjReal
  have hscale :
      phaseRealScale (etaReal - etaConjReal) *
          phaseRealScale (etaReal - etaConjReal)⁻¹ = 1 := by
    rw [phaseRealScale, phaseRealScale, ← map_mul]
    simp [hgap]
  have heta :
      phaseRealScale etaReal * phaseRealScale etaReal =
        3 * phaseRealScale etaReal - 1 := by
    have hreal : etaReal * etaReal = 3 * etaReal - 1 := by
      nlinarith [etaReal_relation]
    change
      realToPhaseHom etaReal * realToPhaseHom etaReal =
        3 * realToPhaseHom etaReal - 1
    simpa only [map_mul, map_sub, map_ofNat, map_one] using
      congrArg realToPhaseHom hreal
  have hetaConj :
      phaseRealScale etaConjReal * phaseRealScale etaConjReal =
        3 * phaseRealScale etaConjReal - 1 := by
    have hreal : etaConjReal * etaConjReal =
        3 * etaConjReal - 1 := by
      nlinarith [etaConjReal_relation]
    change
      realToPhaseHom etaConjReal * realToPhaseHom etaConjReal =
        3 * realToPhaseHom etaConjReal - 1
    simpa only [map_mul, map_sub, map_ofNat, map_one] using
      congrArg realToPhaseHom hreal
  have hproduct :
      phaseRealScale etaReal * phaseRealScale etaConjReal = 1 := by
    rw [phaseRealScale, phaseRealScale, ← map_mul,
      etaReal_mul_etaConjReal, map_one]
  have hetaPow :
      phaseRealScale etaReal ^ 2 =
        3 * phaseRealScale etaReal - 1 := by
    simpa [pow_two] using heta
  funext channel
  fin_cases channel
  · simp [closedCAPCoordinatesToReciprocal,
      refineClosedCoordinates, reciprocalToClosedCAPCoordinates,
      refineReciprocalCAPAmplitude, phaseCAPCoefficient]
    ring_nf
    rw [hetaPow]
    ring
  · simp [closedCAPCoordinatesToReciprocal,
      refineClosedCoordinates, reciprocalToClosedCAPCoordinates,
      refineReciprocalCAPAmplitude, phaseCAPCoefficient]
    have hproductComm :
        phaseRealScale etaConjReal * phaseRealScale etaReal = 1 := by
      rw [mul_comm, hproduct]
    ring_nf
    rw [mul_assoc
          (phaseRealScale (etaReal - etaConjReal)⁻¹ * reciprocal 0)
          (phaseRealScale etaConjReal) (phaseRealScale etaReal),
        mul_assoc
          (phaseRealScale (etaReal - etaConjReal)⁻¹ * reciprocal 1)
          (phaseRealScale etaConjReal) (phaseRealScale etaReal),
        hproductComm, mul_one]
    have hfactor :
        (3 * phaseRealScale etaConjReal - 2) *
            phaseRealScale (etaReal - etaConjReal)⁻¹ =
          -phaseRealScale etaConjReal := by
      have hnum :
          3 * phaseRealScale etaConjReal - 2 =
            -phaseRealScale etaConjReal *
              (phaseRealScale etaReal -
                phaseRealScale etaConjReal) := by
        calc
          3 * phaseRealScale etaConjReal - 2 =
              -1 + (3 * phaseRealScale etaConjReal - 1) := by ring
          _ = -(phaseRealScale etaReal * phaseRealScale etaConjReal) +
                phaseRealScale etaConjReal *
                  phaseRealScale etaConjReal := by
            rw [hproduct, hetaConj]
          _ = -phaseRealScale etaConjReal *
                (phaseRealScale etaReal -
                  phaseRealScale etaConjReal) := by ring
      rw [hnum]
      rw [show
        phaseRealScale etaReal - phaseRealScale etaConjReal =
          phaseRealScale (etaReal - etaConjReal) by
        rw [phaseRealScale, phaseRealScale, phaseRealScale, map_sub]]
      rw [mul_assoc, hscale]
      ring
    linear_combination
      (reciprocal 0 - reciprocal 1) * hfactor

/-- Pole-weighted part of the completed Euler boundary. -/
def intrinsicPoleAmplitude
    (sigma tau : ℝ) : PhaseScalar :=
  nativeQuarter *
    (nativeS sigma tau * nativeSSubOne sigma tau) *
    pairedMellinIntegral sigma tau

/--
The finite tile-first Euler seed.  The first reciprocal coordinate carries
the completed outer-boundary partition; the second carries the noncollapsed
paired Mellin current.  All entries are coefficients of concrete closed CAP
face cycles through `toLayer`.
-/
def intrinsicEulerCellReciprocal
    (sigma tau : ℝ) :
    EulerCAPCellKind → Fin 2 → PhaseScalar :=
  ![
    ![0, pairedMellinIntegral sigma tau],
    ![nativeHalf, 0],
    ![intrinsicPoleAmplitude sigma tau, 0],
    ![0, 0],
    ![0, 0]
  ]

/-- Each typed cell is placed into the actual closed CAP-cycle chart. -/
def intrinsicEulerCAPSeed
    (sigma tau : ℝ) :
    ClosedCoordinateEulerCAPLayer PhaseScalar where
  coordinate kind :=
    reciprocalToClosedCAPCoordinates
      (intrinsicEulerCellReciprocal sigma tau kind)

/-- Native reciprocal amplitude of each typed cell at a finite CAP depth. -/
def intrinsicEulerCellReciprocalAt
    (sigma tau : ℝ)
    (depth : ℕ)
    (kind : EulerCAPCellKind) : Fin 2 → PhaseScalar :=
  (refineReciprocalCAPAmplitude^[depth])
    (intrinsicEulerCellReciprocal sigma tau kind)

@[simp]
theorem intrinsicEulerCellReciprocalAt_zero
    (sigma tau : ℝ)
    (kind : EulerCAPCellKind) :
    intrinsicEulerCellReciprocalAt sigma tau 0 kind =
      intrinsicEulerCellReciprocal sigma tau kind :=
  rfl

theorem intrinsicEulerCellReciprocalAt_succ
    (sigma tau : ℝ)
    (depth : ℕ)
    (kind : EulerCAPCellKind) :
    intrinsicEulerCellReciprocalAt sigma tau (depth + 1) kind =
      refineReciprocalCAPAmplitude
        (intrinsicEulerCellReciprocalAt sigma tau depth kind) := by
  exact Function.iterate_succ_apply' _ _ _

/--
The complete inverse-limit Euler CAP current.  It is generated in the native
reciprocal channels and realized at every depth as concrete closed CAP cycles;
the commuting chart theorem supplies substitution coherence.
-/
def intrinsicEulerCAPCurrent
    (sigma tau : ℝ) :
    CompletedClosedEulerCAPCurrent PhaseScalar where
  coordinateLayer depth :=
    { coordinate := fun kind =>
        reciprocalToClosedCAPCoordinates
          (intrinsicEulerCellReciprocalAt sigma tau depth kind) }
  refine_coherent depth := by
    congr 1
    funext kind channel
    rw [intrinsicEulerCellReciprocalAt_succ]
    exact congrFun
      (refineClosedCoordinates_reciprocalToClosed
        (intrinsicEulerCellReciprocalAt sigma tau depth kind)).symm
      channel

/-- Forget the CAP orientation coordinate of a scalar-line coefficient. -/
def capBaseAmplitude
    (coefficient : AP.XiCoeff PhaseScalar) : PhaseScalar :=
  coefficient.re

/--
Reciprocal CAP amplitudes at one depth, recovered cell-by-cell from the
concrete closed face currents and only then summed over the five-cell
partition.
-/
def intrinsicCAPReciprocalAt
    (sigma tau : ℝ)
    (depth : ℕ) : Fin 2 → PhaseScalar :=
  ∑ kind : EulerCAPCellKind,
    closedCAPCoordinatesToReciprocal
      (((intrinsicEulerCAPCurrent sigma tau).coordinateLayer
        depth).coordinate kind)

set_option maxHeartbeats 1000000 in
/--
The reciprocal projections of the intrinsic current obey the diagonal native
Hat scale law at every depth.  This is derived cell-by-cell from the concrete
CAP occurrence substitution before the five cell kinds are summed.
-/
theorem intrinsicCAPReciprocalAt_succ
    (sigma tau : ℝ)
    (depth : ℕ) :
    intrinsicCAPReciprocalAt sigma tau (depth + 1) =
      refineReciprocalCAPAmplitude
        (intrinsicCAPReciprocalAt sigma tau depth) := by
  simp only [intrinsicCAPReciprocalAt, intrinsicEulerCAPCurrent,
    closedCAPCoordinatesToReciprocal_roundtrip,
    intrinsicEulerCellReciprocalAt_succ]
  funext channel
  fin_cases channel <;>
    simp [refineReciprocalCAPAmplitude, Finset.mul_sum]

/-- Native completed boundary obtained from the root CAP tile current. -/
def intrinsicCAPOuterBoundary
    (sigma tau : ℝ) : PhaseScalar :=
  intrinsicCAPReciprocalAt sigma tau 0 0

/-- Native paired Mellin amplitude obtained from the same root current. -/
def intrinsicCAPMellinAmplitude
    (sigma tau : ℝ) : PhaseScalar :=
  intrinsicCAPReciprocalAt sigma tau 0 1

/-- The CAP boundary projection is definitionally the completed native Xi. -/
@[simp]
theorem intrinsicCAPOuterBoundary_eq_nativeXiEEP
    (sigma tau : ℝ) :
    intrinsicCAPOuterBoundary sigma tau = nativeXiEEP sigma tau := by
  simp [intrinsicCAPOuterBoundary, intrinsicEulerCAPCurrent,
    intrinsicCAPReciprocalAt,
    CompletedClosedEulerCAPCurrent.ofSeed,
    intrinsicEulerCAPSeed, intrinsicEulerCellReciprocal,
    intrinsicPoleAmplitude, nativeXiEEP,
    closedCAPCoordinatesToReciprocal_roundtrip,
    Fin.sum_univ_succ]

/-- The second projection is the paired Mellin amplitude of the same state. -/
@[simp]
theorem intrinsicCAPMellinAmplitude_eq
    (sigma tau : ℝ) :
    intrinsicCAPMellinAmplitude sigma tau =
      pairedMellinIntegral sigma tau := by
  simp [intrinsicCAPMellinAmplitude, intrinsicEulerCAPCurrent,
    intrinsicCAPReciprocalAt,
    CompletedClosedEulerCAPCurrent.ofSeed,
    intrinsicEulerCAPSeed, intrinsicEulerCellReciprocal,
    closedCAPCoordinatesToReciprocal_roundtrip,
    Fin.sum_univ_succ]

/-- Mellin mode projected from the tile current, not supplied independently. -/
def intrinsicCAPMellinMode
    (sigma tau : ℝ) : SpectralHatHilbert :=
  spectralHatMultiplicationOperator
    (intrinsicCAPMellinAmplitude sigma tau)
    xiOperatorTestState

/-- The tile-derived Mellin mode agrees with the established native mode. -/
@[simp]
theorem intrinsicCAPMellinMode_eq
    (sigma tau : ℝ) :
    intrinsicCAPMellinMode sigma tau =
      pairedMellinHatMode sigma tau := by
  simp [intrinsicCAPMellinMode,
    pairedMellinHatMode, pairedMellinHatTransfer]

/-- Exact CAP scale transport is inherited by both projected coordinates. -/
theorem intrinsicEulerCAPCurrent_scale
    (sigma tau : ℝ)
    (depth : ℕ) :
    (intrinsicEulerCAPCurrent sigma tau).reciprocalCoordinatesAt
        (depth + 1) =
      refineClosedCoordinates
        ((intrinsicEulerCAPCurrent sigma tau).reciprocalCoordinatesAt
          depth) :=
  CompletedClosedEulerCAPCurrent.reciprocalCoordinatesAt_succ _ _

end


end NativeIntrinsicEulerCAPCurrent
end AnalyticEEP
end HatHull
end EEPRH
