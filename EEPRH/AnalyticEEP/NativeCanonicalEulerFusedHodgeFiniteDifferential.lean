import EEPRH.AnalyticEEP.NativeCanonicalEulerFusedHodgeCarrier

/-!
# The finite fused Hodge differential and exhaustive port carrier

This file replaces the former collection of parallel finite readouts by one
dependent port map on `CanonicalEulerFusedHodgeCarrier`.  Its five named
outputs retain:

* source conservation;
* both oriented physical normal rows;
* the authenticated stationary-`H` transverse theta detail; and
* the nonzero role-coloured AP boundary.

The positive energy is the sum of the four Hilbert norms.  The integral AP
chain is retained as an exposed topological port rather than silently given
an unrelated norm.  Thus arithmetic, physical geometry, and topology remain
in one finite object while the later Green--Stokes theorem decides which AP
directions cancel and which remain on the boundary.

No spectral zero or terminal theorem is used.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCanonicalEulerFusedHodgeFiniteDifferential

open scoped RealInnerProductSpace
open NativeCanonicalEulerFullHodgeFiniteAcceptance
open NativeCanonicalEulerFullHodgeThetaProfileBridge
open NativeCanonicalEulerFusedHodgeCarrier
open NativeCanonicalEulerQECCPhysicalRoleScaleIncidence
open NativeCanonicalEulerRoleScaleColouredOccurrenceGreen
open NativeProfileFaithfulHatThetaCanonicalSourceCutoff
open NativeProfileFaithfulHatThetaSourceSystemNode
open NativeSpectralHatCoupling

noncomputable section

/-! ## The exhaustive finite port family -/

/-- Every output exposed by the present finite fused differential. -/
inductive FusedHodgeFinitePort where
  | sourceConservation
  | physicalInitial
  | physicalTerminal
  | thetaTransverse
  | topologicalBoundary
  deriving DecidableEq, Repr

instance : Fintype FusedHodgeFinitePort where
  elems := {.sourceConservation, .physicalInitial, .physicalTerminal,
    .thetaTransverse, .topologicalBoundary}
  complete port := by cases port <;> simp

/-- Heterogeneous values of all five ports, retained in one record. -/
structure FusedHodgeFiniteDifferentialValue where
  sourceConservation : SpectralHatHilbert
  physicalInitial : SpectralHatHilbert
  physicalTerminal : SpectralHatHilbert
  thetaTransverse :
    NativeProfileFaithfulHatThetaScaleMemoryColligation.ThetaProfileOccurrenceHilbert 0
  topologicalBoundary : RoleScaleColouredEdgeChain

/-- The fixed finite differential on one fused cutoff.  The definition is
portwise and contains no test for Xi, a zero, admission, or the critical
line. -/
def fusedHodgeFiniteDifferential
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau) :
    FusedHodgeFiniteDifferentialValue where
  sourceConservation :=
    fullHodgeFiniteDifferential
        (cutoffPhysicalCurrent cutoff.toThetaCutoff)
        FullHodgeFiniteDirection.sourceConservation
  physicalInitial :=
    fullHodgeFiniteDifferential
        (cutoffPhysicalCurrent cutoff.toThetaCutoff)
        FullHodgeFiniteDirection.physicalInitial
  physicalTerminal :=
    fullHodgeFiniteDifferential
        (cutoffPhysicalCurrent cutoff.toThetaCutoff)
        FullHodgeFiniteDirection.physicalTerminal
  thetaTransverse := cutoffThetaSourceDetail cutoff.toThetaCutoff
  topologicalBoundary := fusedPhysicalAPBoundary cutoff.carrier

/-! ## Exact same-current port equations -/

@[simp]
theorem fusedHodgeFiniteDifferential_source_eq_zero
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau) :
    (fusedHodgeFiniteDifferential cutoff).sourceConservation = 0 := by
  exact carrierFullHodge_sourceDifferential_eq_zero cutoff.carrier.tile

@[simp]
theorem fusedHodgeFiniteDifferential_initial
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau) :
    (fusedHodgeFiniteDifferential cutoff).physicalInitial =
      physicalRoleScaleBoundaryOperator
        (fusedPhysicalNormalCurrent cutoff.carrier) .initial :=
  rfl

@[simp]
theorem fusedHodgeFiniteDifferential_terminal
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau) :
    (fusedHodgeFiniteDifferential cutoff).physicalTerminal =
      physicalRoleScaleBoundaryOperator
        (fusedPhysicalNormalCurrent cutoff.carrier) .terminal :=
  rfl

@[simp]
theorem fusedHodgeFiniteDifferential_topology
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau) :
    (fusedHodgeFiniteDifferential cutoff).topologicalBoundary =
      hMiddleRoleScaleBoundary := by
  exact fusedPhysicalAPBoundary_eq_coloured cutoff.carrier

/-- The topological port is genuinely retained, not projected to zero. -/
theorem fusedHodgeFiniteDifferential_topology_ne_zero
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau) :
    (fusedHodgeFiniteDifferential cutoff).topologicalBoundary ≠ 0 := by
  rw [fusedHodgeFiniteDifferential_topology]
  exact hMiddleRoleScaleBoundary_ne_zero

/-- A nonzero theta source produces a genuinely nonzero transverse finite
direction in the fused differential. -/
theorem fusedHodgeFiniteDifferential_theta_ne_zero
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau)
    (hsource : cutoffThetaSourceProfile cutoff.toThetaCutoff ≠ 0) :
    (fusedHodgeFiniteDifferential cutoff).thetaTransverse ≠ 0 := by
  exact thetaSourceOccurrenceDetail_ne_zero hsource

/-- Every positive geometric cutoff carries a nonzero transverse theta
direction.  No extra source witness is required. -/
theorem fusedHodgeFiniteDifferential_theta_ne_zero_of_radius_pos
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau)
    (hradius : 0 < cutoff.radius) :
    (fusedHodgeFiniteDifferential cutoff).thetaTransverse ≠ 0 := by
  apply fusedHodgeFiniteDifferential_theta_ne_zero cutoff
  exact thetaKernelSourceCutoffProfile_ne_zero hradius

/-! ## Positive local metric -/

/-- Positive energy of every Hilbert-valued differential row.  The AP chain
remains an explicit boundary value and is not discarded or assigned an
ad-hoc scalar metric. -/
def fusedHodgeFiniteEnergy
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau) : ℝ :=
  ‖(fusedHodgeFiniteDifferential cutoff).sourceConservation‖ ^ 2 +
    ‖(fusedHodgeFiniteDifferential cutoff).physicalInitial‖ ^ 2 +
    ‖(fusedHodgeFiniteDifferential cutoff).physicalTerminal‖ ^ 2 +
    ‖(fusedHodgeFiniteDifferential cutoff).thetaTransverse‖ ^ 2

theorem fusedHodgeFiniteEnergy_nonnegative
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau) :
    0 ≤ fusedHodgeFiniteEnergy cutoff := by
  unfold fusedHodgeFiniteEnergy
  positivity

/-- The new portwise metric is exactly the already audited combined positive
energy, now with its AP boundary retained in the same finite differential. -/
theorem fusedHodgeFiniteEnergy_eq_cutoffFullHodgeEnergy
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau) :
    fusedHodgeFiniteEnergy cutoff =
      cutoffFullHodgeEnergy cutoff.toThetaCutoff := by
  unfold fusedHodgeFiniteEnergy cutoffFullHodgeEnergy
  unfold fullHodgeFiniteEnergy
  rfl

/-- Constructive H1--H2 certificate: the port census is exhaustive, the
metric is positive, the AP port is nonzero, and a nonzero theta inlet gives a
nonzero transverse direction. -/
structure FusedHodgeFiniteDifferentialCertificate : Prop where
  sourceClosed :
    ∀ {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau),
      (fusedHodgeFiniteDifferential cutoff).sourceConservation = 0
  topologyRetained :
    ∀ {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau),
      (fusedHodgeFiniteDifferential cutoff).topologicalBoundary ≠ 0
  metricPositive :
    ∀ {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau),
      0 ≤ fusedHodgeFiniteEnergy cutoff
  thetaNontrivial :
    ∀ {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau),
      cutoffThetaSourceProfile cutoff.toThetaCutoff ≠ 0 →
        (fusedHodgeFiniteDifferential cutoff).thetaTransverse ≠ 0
  thetaNontrivialAtPositiveRadius :
    ∀ {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau),
      0 < cutoff.radius →
        (fusedHodgeFiniteDifferential cutoff).thetaTransverse ≠ 0

theorem fusedHodgeFiniteDifferentialCertificate :
    FusedHodgeFiniteDifferentialCertificate where
  sourceClosed := fusedHodgeFiniteDifferential_source_eq_zero
  topologyRetained := fusedHodgeFiniteDifferential_topology_ne_zero
  metricPositive := fusedHodgeFiniteEnergy_nonnegative
  thetaNontrivial := fusedHodgeFiniteDifferential_theta_ne_zero
  thetaNontrivialAtPositiveRadius :=
    fusedHodgeFiniteDifferential_theta_ne_zero_of_radius_pos

end

end NativeCanonicalEulerFusedHodgeFiniteDifferential
end AnalyticEEP
end HatHull
end EEPRH
