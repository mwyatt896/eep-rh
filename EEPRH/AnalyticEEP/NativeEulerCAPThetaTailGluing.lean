import EEPRH.AnalyticEEP.NativeEulerCAPPrimitiveReservoirIncidence
import EEPRH.AnalyticEEP.NativeEulerCAPGradedGreenColligation
import EEPRH.AnalyticEEP.NativeBilateralThetaCAPSeam
import EEPRH.AnalyticEEP.NativeXiHolomorphy
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Bilateral theta/CAP tail gluing

This module carries out the unconditional part of the proposed
theta/Archimedean CAP tail-gluing route.

It constructs:

* the bilateral Hat hierarchy clock on `ℤ`;
* the exact three-channel theta annulus supplied by Poisson reciprocity;
* Mellin magnitude transport and its discrete Leibniz rule;
* finite telescoping of arbitrary annular boundary potentials; and
* genuine vanishing of the upper and lower centered-theta tails whenever
  the already explicit Mellin integrand is integrable.

The last section states the remaining arithmetic--geometric gluing boundary
without identifying it by definition.  In particular, this file does not
assume that an Xi zero kills the positive primitive reservoir.  The reservoir
is retained as a nonnegative detail channel; only an independently derived
outer boundary term may close at a zero.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeEulerCAPThetaTailGluing

open scoped BigOperators Topology
open Filter MeasureTheory Set
open NativeArithmeticThetaReciprocity
open NativeBilateralThetaCAPSeam
open NativeCriticalStripDependency
open NativeEulerCAPArithmeticScaleIncidence
open NativeEulerCAPAugmentedColligationBoundary
open NativeEulerCAPAugmentedSignedGreen
open NativeEulerCAPCrossRoleScaleIncidence
open NativeEulerCAPGradedGreenColligation
open NativeEulerCAPGradedScaleConnection
open NativeEulerCAPInterRoleJunction
open NativeEulerCAPPrimitiveReservoirIncidence
open NativeHedenmalmThetaGaugeCandidate
open NativeInfinitePoissonRenormalization
open NativeRenormalizedEulerThetaBridge
open NativeSplitMellinContinuation
open NativeSpectralEulerHalfPlane

noncomputable section

/-! ## The bilateral Hat hierarchy clock -/

/-- Positive scale attached to the integral Hat hierarchy level. -/
def thetaHierarchyScale (level : ℤ) : ℝ :=
  etaReal ^ (2 * (level : ℝ))

/-- Every hierarchy scale is strictly positive. -/
theorem thetaHierarchyScale_pos (level : ℤ) :
    0 < thetaHierarchyScale level := by
  unfold thetaHierarchyScale
  exact Real.rpow_pos_of_pos etaReal_pos _

/-- Reflection of the integral hierarchy inverts the positive scale. -/
theorem thetaHierarchyScale_neg (level : ℤ) :
    thetaHierarchyScale (-level) =
      (thetaHierarchyScale level)⁻¹ := by
  unfold thetaHierarchyScale
  push_cast
  rw [show 2 * -(level : ℝ) = -(2 * (level : ℝ)) by ring]
  exact Real.rpow_neg etaReal_pos.le _

/-- One hierarchy step multiplies theta time by the square inflation scale. -/
theorem thetaHierarchyScale_succ (level : ℤ) :
    thetaHierarchyScale (level + 1) =
      etaReal ^ (2 : ℝ) * thetaHierarchyScale level := by
  unfold thetaHierarchyScale
  push_cast
  rw [show 2 * ((level : ℝ) + 1) = 2 + 2 * (level : ℝ) by ring]
  rw [Real.rpow_add etaReal_pos]

/-- Native heat time at an integral hierarchy level. -/
def thetaHierarchyTime (level : ℤ) : ℝ :=
  Real.pi * thetaHierarchyScale level

theorem thetaHierarchyTime_pos (level : ℤ) :
    0 < thetaHierarchyTime level :=
  mul_pos Real.pi_pos (thetaHierarchyScale_pos level)

/-! ## The exact three-channel Poisson annulus -/

/-- Coarse, reflected-fine, and neutral channels of one theta annulus. -/
structure ThetaCAPAnnulus where
  coarse : ℝ
  reflectedFine : ℝ
  neutral : ℝ

/-- Oriented boundary sum of the three theta channels. -/
def ThetaCAPAnnulus.netBoundary (annulus : ThetaCAPAnnulus) : ℝ :=
  annulus.coarse - annulus.reflectedFine - annulus.neutral

/-- The canonical annulus at one integral Hat scale. -/
def thetaCAPAnnulus (level : ℤ) : ThetaCAPAnnulus where
  coarse :=
    renormalizedArithmeticTheta
      (Real.pi * thetaHierarchyScale level)
  reflectedFine :=
    (1 / thetaHierarchyScale level ^ (1 / 2 : ℝ)) *
      renormalizedArithmeticTheta
        (Real.pi / thetaHierarchyScale level)
  neutral :=
    1 / thetaHierarchyScale level ^ (1 / 2 : ℝ) - 1

/-- Poisson reciprocity closes every finite theta annulus exactly. -/
theorem thetaCAPAnnulus_netBoundary_zero (level : ℤ) :
    (thetaCAPAnnulus level).netBoundary = 0 := by
  have hreciprocal :=
    renormalizedArithmeticTheta_pi_mul_reciprocal_with_reservoir
      (thetaHierarchyScale_pos level)
  unfold ThetaCAPAnnulus.netBoundary thetaCAPAnnulus
  rw [hreciprocal]
  ring

/-- Scalar weighting of all three oriented channels. -/
def ThetaCAPAnnulus.scale
    (weight : ℝ) (annulus : ThetaCAPAnnulus) : ThetaCAPAnnulus where
  coarse := weight * annulus.coarse
  reflectedFine := weight * annulus.reflectedFine
  neutral := weight * annulus.neutral

/-- Weighting commutes with the oriented theta boundary. -/
theorem ThetaCAPAnnulus.netBoundary_scale
    (weight : ℝ) (annulus : ThetaCAPAnnulus) :
    (annulus.scale weight).netBoundary =
      weight * annulus.netBoundary := by
  simp [ThetaCAPAnnulus.scale, ThetaCAPAnnulus.netBoundary]
  ring

/-- Every uniformly Mellin-weighted theta annulus remains closed. -/
theorem thetaCAPAnnulus_scaled_netBoundary_zero
    (weight : ℝ) (level : ℤ) :
    ((thetaCAPAnnulus level).scale weight).netBoundary = 0 := by
  rw [ThetaCAPAnnulus.netBoundary_scale,
    thetaCAPAnnulus_netBoundary_zero, mul_zero]

/-! ## Mellin hierarchy transport and the discrete product rule -/

/-- Magnitude of the centered Mellin weight at an integral hierarchy level. -/
def mellinHierarchyMagnitude
    (point : SpectralPoint) (level : ℤ) : ℝ :=
  etaReal ^
    ((point.1 - (1 / 2 : ℝ)) * (level : ℝ))

theorem mellinHierarchyMagnitude_pos
    (point : SpectralPoint) (level : ℤ) :
    0 < mellinHierarchyMagnitude point level := by
  unfold mellinHierarchyMagnitude
  exact Real.rpow_pos_of_pos etaReal_pos _

/-- One Hat inflation step multiplies the Mellin magnitude by `m_s`. -/
theorem mellinHierarchyMagnitude_succ
    (point : SpectralPoint) (level : ℤ) :
    mellinHierarchyMagnitude point (level + 1) =
      hierarchyMultiplier point *
        mellinHierarchyMagnitude point level := by
  unfold mellinHierarchyMagnitude hierarchyMultiplier
  push_cast
  rw [← Real.rpow_add etaReal_pos]
  congr 1
  ring

/-- Forward difference on the bilateral hierarchy. -/
def hierarchyForwardDifference
    (current : ℤ → ℝ) (level : ℤ) : ℝ :=
  current (level + 1) - current level

/-- Exact discrete Leibniz rule. -/
theorem hierarchyForwardDifference_mul
    (left right : ℤ → ℝ) (level : ℤ) :
    hierarchyForwardDifference (fun n => left n * right n) level =
      left (level + 1) * hierarchyForwardDifference right level +
        hierarchyForwardDifference left level * right level := by
  unfold hierarchyForwardDifference
  ring

/-- The Mellin weight difference is precisely the hierarchy multiplier
defect in forward orientation. -/
theorem hierarchyForwardDifference_mellinHierarchyMagnitude
    (point : SpectralPoint) (level : ℤ) :
    hierarchyForwardDifference
        (mellinHierarchyMagnitude point) level =
      (hierarchyMultiplier point - 1) *
        mellinHierarchyMagnitude point level := by
  unfold hierarchyForwardDifference
  rw [mellinHierarchyMagnitude_succ]
  ring

/-- In the orientation used by the primitive reservoir, the same difference
is `-(1-m_s)` times the incoming weight. -/
theorem hierarchyForwardDifference_mellin_eq_neg_scaleDefect
    (point : SpectralPoint) (level : ℤ) :
    hierarchyForwardDifference
        (mellinHierarchyMagnitude point) level =
      -(1 - hierarchyMultiplier point) *
        mellinHierarchyMagnitude point level := by
  rw [hierarchyForwardDifference_mellinHierarchyMagnitude]
  ring

/-! ## Finite annular telescoping -/

/-- Boundary contribution of one annulus in a chain starting at `lower`. -/
def thetaAnnulusBoundaryIncrement
    (potential : ℤ → ℝ) (lower : ℤ) (index : ℕ) : ℝ :=
  potential (lower + (index + 1 : ℕ)) -
    potential (lower + (index : ℕ))

/-- Every finite annular chain leaves only its two exterior potentials. -/
theorem finiteThetaAnnulusBoundary_telescopes
    (potential : ℤ → ℝ) (lower : ℤ) (length : ℕ) :
    ∑ index ∈ Finset.range length,
        thetaAnnulusBoundaryIncrement potential lower index =
      potential (lower + (length : ℕ)) - potential lower := by
  unfold thetaAnnulusBoundaryIncrement
  simpa [Int.ofNat_eq_natCast, Int.natCast_add, add_assoc] using
    Finset.sum_range_sub
      (fun index : ℕ => potential (lower + (index : ℕ))) length

/-- Symmetric truncation of the bilateral hierarchy.  The finite sum over
levels `-N,...,N` leaves only the two exterior interfaces. -/
theorem finiteThetaAnnulusBoundary_symmetric_telescopes
    (potential : ℤ → ℝ) (radius : ℕ) :
    ∑ index ∈ Finset.range (2 * radius + 1),
        thetaAnnulusBoundaryIncrement potential (-(radius : ℤ)) index =
      potential ((radius : ℤ) + 1) - potential (-(radius : ℤ)) := by
  rw [finiteThetaAnnulusBoundary_telescopes]
  congr 2
  push_cast
  omega

/-! ## Genuine upper and lower Mellin-tail vanishing -/

/-- The lower primitive using the common integrand orientation. -/
def centeredThetaLowerSeamPrimitive
    (alpha : ℂ) (x : ℝ) : ℂ :=
  ∫ y : ℝ in Iic x,
    centeredThetaMellinIntegrand alpha y

/-- It agrees with the lower primitive already used by the theta gauge. -/
theorem centeredThetaLowerSeamPrimitive_eq
    (alpha : ℂ) (x : ℝ) :
    centeredThetaLowerSeamPrimitive alpha x =
      centeredThetaLowerPrimitive alpha x := by
  unfold centeredThetaLowerSeamPrimitive
    centeredThetaLowerPrimitive centeredThetaMellinIntegrand
  apply integral_congr_ae
  filter_upwards with y
  ring

/-- The lower boundary tail vanishes at negative infinity. -/
theorem centeredThetaLowerSeamPrimitive_tendsto_zero
    (alpha : ℂ) :
    Tendsto
      (centeredThetaLowerSeamPrimitive alpha)
      atBot (nhds 0) := by
  unfold centeredThetaLowerSeamPrimitive
  exact tendsto_integral_Iic_zero
    (f := centeredThetaMellinIntegrand alpha) tendsto_id

/-- The upper boundary tail vanishes at positive infinity. -/
theorem centeredThetaUpperPrimitive_tendsto_zero
    (alpha : ℂ) :
    Tendsto
      (centeredThetaUpperPrimitive alpha)
      atTop (nhds 0) := by
  unfold centeredThetaUpperPrimitive
  exact tendsto_integral_Ioi_zero
    (f := centeredThetaMellinIntegrand alpha) tendsto_id

/-! ## Exact remaining coupling boundary -/

/-
The missing local theorem after the unconditional constructions above.

It asks that the scale defect produced by the discrete Mellin Leibniz rule,
after theta reciprocity routes its coarse, fine, and neutral channels through
the authenticated CAP occurrence complex, be exactly the independently
constructed primitive reservoir current.

The proposition deliberately does not mention a zero, centeredness,
passivity, or RH.  A concrete proof must supply `thetaToCAP` from primitive
incidence and show this equality occurrence by occurrence.
-/
/-- A candidate incidence router may use the arithmetic cutoff and spectral
parameter, but its output must live on the already authenticated five-role,
twenty-two-occurrence CAP carrier. -/
abbrev ThetaCAPIncidenceRouter :=
  ℕ → SpectralPoint → ThetaCAPAnnulus →
    ArithmeticScaleFace → PhaseScalar

/-- Exact coefficient comparison requested by the proposed construction.
The theta annulus is first given its native Mellin magnitude; the router must
then recover the independently constructed primitive prism-side current. -/
def ThetaCAPPrimitiveReservoirIntertwining
    (thetaToCAP : ThetaCAPIncidenceRouter) : Prop :=
  ∀ (cutoff : ℕ) (point : SpectralPoint) (level : ℤ),
    thetaToCAP cutoff point
        ((thetaCAPAnnulus level).scale
          (mellinHierarchyMagnitude point level)) =
      primitiveReservoirSideCurrent cutoff point

/-- A router preserves theta closedness when a closed three-channel annulus
is sent to a cellular CAP cocycle at every authenticated occurrence. -/
def ThetaCAPClosednessPreserving
    (thetaToCAP : ThetaCAPIncidenceRouter) : Prop :=
  ∀ (cutoff : ℕ) (point : SpectralPoint)
      (annulus : ThetaCAPAnnulus),
    annulus.netBoundary = 0 →
      ∀ occurrence,
        authenticatedCrossRoleBoundaryAt cutoff
          (spectralPointComplex point)
          (thetaToCAP cutoff point annulus) occurrence = 0

/-- A closed theta annulus cannot be identified with the primitive reservoir
off the center line by a closedness-preserving router.  The primitive side
has a genuine collar trace, so an additional external seam is mathematically
necessary.  This is the precise reason the intended Green construction must
retain (and later telescope) an Euler/theta boundary potential. -/
theorem centered_of_closed_thetaCAP_router_intertwines
    {thetaToCAP : ThetaCAPIncidenceRouter}
    (hclosed : ThetaCAPClosednessPreserving thetaToCAP)
    (hintertwines :
      ThetaCAPPrimitiveReservoirIntertwining thetaToCAP)
    {cutoff : ℕ} {point : SpectralPoint} (level : ℤ)
    (occurrence : NativeEulerCAPOccurrencePorts.CAPOccurrence)
    (hboundary : junctionBoundarySource cutoff
      (spectralPointComplex point) = 0)
    (hcollar : junctionCollarSource cutoff
      (spectralPointComplex point) ≠ 0) :
    point.1 = (1 / 2 : ℝ) := by
  have hannulus :
      ((thetaCAPAnnulus level).scale
        (mellinHierarchyMagnitude point level)).netBoundary = 0 :=
    thetaCAPAnnulus_scaled_netBoundary_zero _ _
  have hcell := hclosed cutoff point
    ((thetaCAPAnnulus level).scale
      (mellinHierarchyMagnitude point level)) hannulus occurrence
  rw [hintertwines cutoff point level] at hcell
  rw [primitiveReservoirSide_boundaryAt] at hcell
  exact
    (primitiveReservoirBoundaryTrace_eq_zero_iff_centered
      hboundary hcollar).mp hcell

/-- The exact completed-tail package needed after a concrete intertwiner is
constructed.  Its tail fields are now theorems above; only the finite local
Green coupling is intentionally left as data rather than manufactured from a
desired norm deficit. -/
structure ThetaCAPTailGluingLaw where
  thetaToCAP : ThetaCAPIncidenceRouter
  intertwines : ThetaCAPPrimitiveReservoirIntertwining thetaToCAP
  /-- The seam is kept explicit: a closed theta annulus cannot by itself
  produce the nonzero primitive collar trace away from the center. -/
  externalSeam :
    ℕ → SpectralPoint → ThetaCAPAnnulus →
      NativeEulerCAPCrossRoleScaleIncidence.CrossRoleScaleJunction →
        PhaseScalar
  boundary_eq_externalSeam :
    ∀ (cutoff : ℕ) (point : SpectralPoint) (annulus : ThetaCAPAnnulus)
      (occurrence : NativeEulerCAPOccurrencePorts.CAPOccurrence),
      authenticatedCrossRoleBoundaryAt cutoff
          (spectralPointComplex point)
          (thetaToCAP cutoff point annulus) occurrence =
        externalSeam cutoff point annulus
  oneAnnulusGreen :
    ∀ (cutoff : ℕ) (point : SpectralPoint) (level : ℤ)
      (state : DegreeTwoHatParentHilbert),
      ‖state‖ ^ 2 -
          ‖gradedGreenVisible (hierarchyMultiplier point) state‖ ^ 2 =
        ‖gradedGreenDetail (hierarchyMultiplier point) state‖ ^ 2 +
          signedGreenFlux
            (gradedGreenPort (hierarchyMultiplier point) state)

/-- The Green component requested by the tail-gluing interface is already
the independently proved finite graded Green identity. -/
theorem thetaCAPTailGluing_oneAnnulusGreen_available
    (cutoff : ℕ) (point : SpectralPoint) (level : ℤ)
    (state : DegreeTwoHatParentHilbert) :
    ‖state‖ ^ 2 -
        ‖gradedGreenVisible (hierarchyMultiplier point) state‖ ^ 2 =
      ‖gradedGreenDetail (hierarchyMultiplier point) state‖ ^ 2 +
        signedGreenFlux
          (gradedGreenPort (hierarchyMultiplier point) state) := by
  exact gradedGreen_oneCellIdentity
    (hierarchyMultiplier point) state

end

end NativeEulerCAPThetaTailGluing
end AnalyticEEP
end HatHull
end EEPRH
