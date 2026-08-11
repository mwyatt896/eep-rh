import EEPRH.AnalyticEEP.NativeIntrinsicEulerCAPCurrent

/-!
# Freedom audit for the tile-first Euler/CAP carrier

The occurrence-derived CAP substitution and cellular closedness are genuine
geometric laws.  They do not, by themselves, restrict the two coefficients of
the closed CAP sector.  This file records that distinction as a theorem.

Every pair of phase amplitudes can be put into one typed CAP cell, realized as
a concrete closed face current, and refined coherently forever.  Therefore the
current `CompletedClosedEulerCAPCurrent` is a correct tile-current carrier, but
it is not yet the sought arithmetic--geometric subtype whose legal inhabitants
automatically satisfy Euler--Mellin admission.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeEulerCAPTileFirstFreedom

open NativeEulerCAPTileFirst
open NativeIntrinsicEulerCAPCurrent
open NativeSpectralEulerHalfPlane

noncomputable section

/--
Put an arbitrary reciprocal amplitude pair into the prime cell and zero in
the other four cell roles.
-/
def arbitraryReciprocalSeed
    (reciprocal : Fin 2 → PhaseScalar) :
    ClosedCoordinateEulerCAPLayer PhaseScalar where
  coordinate kind :=
    if kind = primeCell then
      reciprocalToClosedCAPCoordinates reciprocal
    else
      0

/-- Every arbitrary reciprocal seed is a legal completed CAP current. -/
def arbitraryReciprocalCurrent
    (reciprocal : Fin 2 → PhaseScalar) :
    CompletedClosedEulerCAPCurrent PhaseScalar :=
  CompletedClosedEulerCAPCurrent.ofSeed
    (arbitraryReciprocalSeed reciprocal)

@[simp]
theorem arbitraryReciprocalCurrent_root_coordinate
    (reciprocal : Fin 2 → PhaseScalar)
    (channel : Fin 2) :
    closedCAPCoordinatesToReciprocal
        ((arbitraryReciprocalCurrent reciprocal).coordinateLayer 0
          |>.coordinate primeCell) channel =
      reciprocal channel := by
  simp [arbitraryReciprocalCurrent, arbitraryReciprocalSeed,
    CompletedClosedEulerCAPCurrent.ofSeed,
    closedCAPCoordinatesToReciprocal_roundtrip]

/-- Decode and sum the reciprocal amplitudes of all five typed cells. -/
def decodedReciprocalRoot
    (current : CompletedClosedEulerCAPCurrent PhaseScalar) :
    Fin 2 → PhaseScalar :=
  ∑ kind : EulerCAPCellKind,
    closedCAPCoordinatesToReciprocal
      ((current.coordinateLayer 0).coordinate kind)

@[simp]
theorem closedCAPCoordinatesToReciprocal_zero
    (channel : Fin 2) :
    closedCAPCoordinatesToReciprocal
        (0 : Fin 2 → AP.XiCoeff PhaseScalar) channel = 0 := by
  fin_cases channel <;>
    simp [closedCAPCoordinatesToReciprocal,
      phaseCAPCoefficient, phaseRealScale]

/--
The decoded aggregate of that legal tile current is exactly the arbitrary
input pair.  Hence CAP closedness plus substitution coherence is surjective
onto the full phase-amplitude plane.
-/
theorem arbitraryReciprocalCurrent_root_observable
    (reciprocal : Fin 2 → PhaseScalar) :
    decodedReciprocalRoot (arbitraryReciprocalCurrent reciprocal) =
      reciprocal := by
  funext channel
  simp [decodedReciprocalRoot, arbitraryReciprocalCurrent,
    arbitraryReciprocalSeed,
    CompletedClosedEulerCAPCurrent.ofSeed,
    closedCAPCoordinatesToReciprocal_roundtrip, primeCell,
    Fin.sum_univ_succ]

/-- Explicit surjectivity of the present tile-current root observation. -/
theorem reciprocalRootObservation_surjective :
    Function.Surjective
      (fun current : CompletedClosedEulerCAPCurrent PhaseScalar =>
        decodedReciprocalRoot current) := by
  intro reciprocal
  exact ⟨arbitraryReciprocalCurrent reciprocal,
    arbitraryReciprocalCurrent_root_observable reciprocal⟩

end

end NativeEulerCAPTileFirstFreedom
end AnalyticEEP
end HatHull
end EEPRH
