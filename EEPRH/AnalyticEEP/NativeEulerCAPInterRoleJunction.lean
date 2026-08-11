import EEPRH.AnalyticEEP.NativeDirectedEulerCAPCells
import EEPRH.AnalyticEEP.NativeSourceCoupledEulerTransfer

/-!
# The finite inter-role Euler--CAP junction

The authenticated CAP occurrence table routes the five Euler roles
independently.  This file adds the first genuinely inter-role object: a
finite Fold junction generated from the independently constructed prime,
Archimedean, and pole sources.

The collar is the prime--Archimedean Fold and the outer boundary is the
pole--collar Fold.  Thus the finite completed Euler response is a derived
boundary port rather than an independently supplied scalar.  The resulting
legality predicate rejects the geometry-only Wave 30 counterexample.

No critical-line inequality, Xi-zero premise, positive residual, or RH
statement occurs in this construction.  This module establishes the source
and legality part of the proposed Euler--CAP junction.  A positive Green
factorization for the completed current remains a separate theorem.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeEulerCAPInterRoleJunction

open scoped QuadraticAlgebra
open Complex
open Filter
open NativeDirectedEulerCAPCells
open NativeEulerCAPTileFirst
open NativeHatFrequencyModule
open NativeIntrinsicEulerCAPCurrent
open NativePrimitiveEulerCAPIntertwining
open NativeSpectralEulerHalfPlane
open ClassicalAnalyticLegalHierarchyState

noncomputable section

/-! ## The source-derived five-role Fold junction -/

/-- Prime source in the finite junction. -/
def junctionPrimeSource (cutoff : ℕ) (s : ℂ) : PhaseScalar :=
  primitiveEulerCAPSource cutoff s primeCell

/-- Archimedean source in the finite junction. -/
def junctionArchimedeanSource (cutoff : ℕ) (s : ℂ) : PhaseScalar :=
  primitiveEulerCAPSource cutoff s archimedeanCell

/-- Pole source in the finite junction. -/
def junctionPoleSource (cutoff : ℕ) (s : ℂ) : PhaseScalar :=
  primitiveEulerCAPSource cutoff s poleCell

/-- The collar is forced by the prime--Archimedean Fold. -/
def junctionCollarSource (cutoff : ℕ) (s : ℂ) : PhaseScalar :=
  junctionArchimedeanSource cutoff s * junctionPrimeSource cutoff s

/-- The exterior port is forced by the pole--collar Fold. -/
def junctionBoundarySource (cutoff : ℕ) (s : ℂ) : PhaseScalar :=
  junctionPoleSource cutoff s * junctionCollarSource cutoff s

/--
The complete source grid of the Fold junction.  The three primitive sources
and the collar use the contracting reciprocal channel.  Their completed Fold
is exposed in the expanding boundary channel.
-/
def finiteEulerCAPJunctionSource
    (cutoff : ℕ) (s : ℂ) :
    EulerCAPCellKind → Fin 2 → PhaseScalar :=
  ![
    ![0, junctionPrimeSource cutoff s],
    ![0, junctionArchimedeanSource cutoff s],
    ![0, junctionPoleSource cutoff s],
    ![0, junctionCollarSource cutoff s],
    ![junctionBoundarySource cutoff s, 0]
  ]

@[simp] theorem finiteEulerCAPJunctionSource_prime
    (cutoff : ℕ) (s : ℂ) :
    finiteEulerCAPJunctionSource cutoff s primeCell 1 =
      junctionPrimeSource cutoff s := by
  rfl

@[simp] theorem finiteEulerCAPJunctionSource_archimedean
    (cutoff : ℕ) (s : ℂ) :
    finiteEulerCAPJunctionSource cutoff s archimedeanCell 1 =
      junctionArchimedeanSource cutoff s := by
  rfl

@[simp] theorem finiteEulerCAPJunctionSource_pole
    (cutoff : ℕ) (s : ℂ) :
    finiteEulerCAPJunctionSource cutoff s poleCell 1 =
      junctionPoleSource cutoff s := by
  rfl

@[simp] theorem finiteEulerCAPJunctionSource_collar
    (cutoff : ℕ) (s : ℂ) :
    finiteEulerCAPJunctionSource cutoff s collarCell 1 =
      finiteEulerCAPJunctionSource cutoff s archimedeanCell 1 *
        finiteEulerCAPJunctionSource cutoff s primeCell 1 := by
  rfl

@[simp] theorem finiteEulerCAPJunctionSource_boundary
    (cutoff : ℕ) (s : ℂ) :
    finiteEulerCAPJunctionSource cutoff s boundaryCell 0 =
      finiteEulerCAPJunctionSource cutoff s poleCell 1 *
        finiteEulerCAPJunctionSource cutoff s collarCell 1 := by
  rfl

/-! ## The exterior port is the finite completed Euler response -/

theorem junctionBoundarySource_eq_finiteResponse
    (cutoff : ℕ) (s : ℂ) :
    junctionBoundarySource cutoff s =
      complexToNativePhase
        (EEPRH.Hat.AnalyticEEP.NativeSourceCoupledEulerTransfer.finiteEulerTransferResponse
          cutoff s) := by
  rw [EEPRH.Hat.AnalyticEEP.NativeSourceCoupledEulerTransfer.finiteEulerTransferResponse_eq]
  have harch :
      EEPRH.Hat.xiArchimedeanFactor s =
        (s * (s - 1) / 2) * Complex.Gammaℝ s := by
    rw [EEPRH.Hat.xiArchimedeanFactor]
    ring
  rw [harch, map_mul]
  simp [junctionBoundarySource, junctionCollarSource,
    junctionPrimeSource, junctionArchimedeanSource,
    junctionPoleSource, primitiveEulerCAPSource,
    primeCell, archimedeanCell, poleCell]
  ring

/--
On the unconditional Euler-product half-plane, the exterior port of the
source-derived junction converges to the native EEP insertion of the
completed Euler function.  This theorem uses no critical-line or positivity
assumption; its domain is exactly the independently proved source-convergence
domain `Re(s) > 1`.
-/
theorem junctionBoundarySource_tendsto_eepXi
    {s : ℂ} (hs : 1 < s.re) :
    Tendsto
      (fun cutoff : ℕ => junctionBoundarySource cutoff s)
      atTop
      (nhds (complexToNativePhase (EEPRH.Hat.eepXi s))) := by
  simp_rw [junctionBoundarySource_eq_finiteResponse]
  exact
    (NativeClassicalEulerAgreement.continuous_complexToNativePhase.tendsto
      (EEPRH.Hat.eepXi s)).comp
        (EEPRH.Hat.AnalyticEEP.NativeSourceCoupledEulerTransfer.finiteEulerTransferResponse_tendsto_eepXi
          hs)

/-! ## An explicit nonlinear junction differential -/

/--
Five local defects.  The first three authenticate the independently
constructed source ports; the last two enforce the inter-role Fold laws.
The Fold components make this a nonlinear EEP junction rather than five
independent linear CAP copies.
-/
def eulerCAPJunctionDefect
    (cutoff : ℕ) (s : ℂ)
    (source : EulerCAPCellKind → Fin 2 → PhaseScalar) :
    Fin 5 → PhaseScalar :=
  ![
    source primeCell 1 - junctionPrimeSource cutoff s,
    source archimedeanCell 1 - junctionArchimedeanSource cutoff s,
    source poleCell 1 - junctionPoleSource cutoff s,
    source collarCell 1 -
      source archimedeanCell 1 * source primeCell 1,
    source boundaryCell 0 -
      source poleCell 1 * source collarCell 1
  ]

/-- Local legality means that every source and Fold defect vanishes. -/
def SatisfiesEulerCAPJunction
    (cutoff : ℕ) (s : ℂ)
    (source : EulerCAPCellKind → Fin 2 → PhaseScalar) : Prop :=
  eulerCAPJunctionDefect cutoff s source = 0

@[simp]
theorem finiteEulerCAPJunctionSource_defect_zero
    (cutoff : ℕ) (s : ℂ) :
    eulerCAPJunctionDefect cutoff s
      (finiteEulerCAPJunctionSource cutoff s) = 0 := by
  funext index
  fin_cases index <;>
    simp [eulerCAPJunctionDefect,
      finiteEulerCAPJunctionSource,
      junctionCollarSource, junctionBoundarySource,
      primeCell, archimedeanCell, poleCell, collarCell, boundaryCell]

theorem finiteEulerCAPJunctionSource_legal
    (cutoff : ℕ) (s : ℂ) :
    SatisfiesEulerCAPJunction cutoff s
      (finiteEulerCAPJunctionSource cutoff s) :=
  finiteEulerCAPJunctionSource_defect_zero cutoff s

/--
Typed legality also removes the five reciprocal channels that do not belong
to the junction's port orientation.  This prevents them from becoming a new
unconstrained copy of the Wave-30 carrier.
-/
def SatisfiesTypedEulerCAPJunction
    (cutoff : ℕ) (s : ℂ)
    (source : EulerCAPCellKind → Fin 2 → PhaseScalar) : Prop :=
  SatisfiesEulerCAPJunction cutoff s source ∧
    source primeCell 0 = 0 ∧
    source archimedeanCell 0 = 0 ∧
    source poleCell 0 = 0 ∧
    source collarCell 0 = 0 ∧
    source boundaryCell 1 = 0

/-- The canonical Fold source satisfies the full typed junction rule. -/
theorem finiteEulerCAPJunctionSource_typed_legal
    (cutoff : ℕ) (s : ℂ) :
    SatisfiesTypedEulerCAPJunction cutoff s
      (finiteEulerCAPJunctionSource cutoff s) := by
  refine ⟨finiteEulerCAPJunctionSource_legal cutoff s, ?_⟩
  simp [finiteEulerCAPJunctionSource, primeCell, archimedeanCell,
    poleCell, collarCell, boundaryCell]

/--
Unlike bare five-role CAP closedness, the typed nonlinear junction has a
unique legal source at each finite cutoff and spectral parameter.
-/
theorem typedEulerCAPJunction_unique
    (cutoff : ℕ) (s : ℂ)
    {source : EulerCAPCellKind → Fin 2 → PhaseScalar}
    (hsource : SatisfiesTypedEulerCAPJunction cutoff s source) :
    source = finiteEulerCAPJunctionSource cutoff s := by
  rcases hsource with
    ⟨hdefect, hp0, ha0, ho0, hc0, hb1⟩
  have hp1 := congrFun hdefect 0
  have ha1 := congrFun hdefect 1
  have ho1 := congrFun hdefect 2
  have hc1 := congrFun hdefect 3
  have hb0 := congrFun hdefect 4
  simp [SatisfiesEulerCAPJunction, eulerCAPJunctionDefect,
    primeCell, archimedeanCell, poleCell, collarCell, boundaryCell]
      at hp1 ha1 ho1 hc1 hb0
  have hp0' : source 0 0 = 0 := by simpa [primeCell] using hp0
  have ha0' : source 1 0 = 0 := by simpa [archimedeanCell] using ha0
  have ho0' : source 2 0 = 0 := by simpa [poleCell] using ho0
  have hc0' : source 3 0 = 0 := by simpa [collarCell] using hc0
  have hb1' : source 4 1 = 0 := by simpa [boundaryCell] using hb1
  have hp1' : source 0 1 = junctionPrimeSource cutoff s :=
    sub_eq_zero.mp hp1
  have ha1' : source 1 1 = junctionArchimedeanSource cutoff s :=
    sub_eq_zero.mp ha1
  have ho1' : source 2 1 = junctionPoleSource cutoff s :=
    sub_eq_zero.mp ho1
  have hc1' : source 3 1 = junctionCollarSource cutoff s := by
    rw [sub_eq_zero] at hc1
    rw [hc1, hp1', ha1']
    rfl
  have hb0' : source 4 0 = junctionBoundarySource cutoff s := by
    rw [sub_eq_zero] at hb0
    rw [hb0, ho1', hc1']
    rfl
  funext kind channel
  fin_cases kind <;> fin_cases channel <;>
    simp [finiteEulerCAPJunctionSource,
      primeCell, archimedeanCell, poleCell, collarCell, boundaryCell,
      hp0', ha0', ho0', hc0', hb1', hp1', ha1', ho1', hc1', hb0']

/-! ## Concrete CAP realization and scale coherence -/

/-- Refine the coupled reciprocal source through `depth` CAP substitutions. -/
def finiteEulerCAPJunctionReciprocalAt
    (cutoff : ℕ) (s : ℂ) (depth : ℕ)
    (kind : EulerCAPCellKind) : Fin 2 → PhaseScalar :=
  (refineReciprocalCAPAmplitude^[depth])
    (finiteEulerCAPJunctionSource cutoff s kind)

/-- Realize every role and depth in the two authenticated closed cycles. -/
def finiteEulerCAPJunctionCoordinateLayer
    (cutoff : ℕ) (s : ℂ) (depth : ℕ) :
    ClosedCoordinateEulerCAPLayer PhaseScalar where
  coordinate kind :=
    reciprocalToClosedCAPCoordinates
      (finiteEulerCAPJunctionReciprocalAt cutoff s depth kind)

/-- Complete the source-derived junction by exact CAP refinement. -/
def finiteEulerCAPJunctionCurrent
    (cutoff : ℕ) (s : ℂ) :
    CompletedClosedEulerCAPCurrent PhaseScalar where
  coordinateLayer depth :=
    finiteEulerCAPJunctionCoordinateLayer cutoff s depth
  refine_coherent depth := by
    apply ClosedCoordinateEulerCAPLayer.ext
    funext kind
    change
      reciprocalToClosedCAPCoordinates
          (finiteEulerCAPJunctionReciprocalAt cutoff s (depth + 1) kind) =
        refineClosedCoordinates
          (reciprocalToClosedCAPCoordinates
            (finiteEulerCAPJunctionReciprocalAt cutoff s depth kind))
    rw [finiteEulerCAPJunctionReciprocalAt,
      Function.iterate_succ_apply']
    exact
      (refineClosedCoordinates_reciprocalToClosed
        ((refineReciprocalCAPAmplitude^[depth])
          (finiteEulerCAPJunctionSource cutoff s kind))).symm

/-- Concrete decoding agrees with the recursively refined source. -/
theorem finiteEulerCAPJunctionCurrent_decode
    (cutoff : ℕ) (s : ℂ) (depth : ℕ)
    (kind : EulerCAPCellKind) :
    closedCAPCoordinatesToReciprocal
        ((finiteEulerCAPJunctionCurrent cutoff s).coordinateLayer depth
          |>.coordinate kind) =
      finiteEulerCAPJunctionReciprocalAt cutoff s depth kind := by
  exact closedCAPCoordinatesToReciprocal_roundtrip _

/-- Root decoding recovers the coupled source, role by role. -/
@[simp]
theorem finiteEulerCAPJunctionCurrent_root_decode
    (cutoff : ℕ) (s : ℂ)
    (kind : EulerCAPCellKind) :
    closedCAPCoordinatesToReciprocal
        ((finiteEulerCAPJunctionCurrent cutoff s).coordinateLayer 0
          |>.coordinate kind) =
      finiteEulerCAPJunctionSource cutoff s kind := by
  simpa [finiteEulerCAPJunctionReciprocalAt] using
    finiteEulerCAPJunctionCurrent_decode cutoff s 0 kind

/-- The actual decoded CAP root satisfies the nonlinear junction law. -/
theorem finiteEulerCAPJunctionCurrent_root_legal
    (cutoff : ℕ) (s : ℂ) :
    SatisfiesEulerCAPJunction cutoff s
      (fun kind =>
        closedCAPCoordinatesToReciprocal
          ((finiteEulerCAPJunctionCurrent cutoff s).coordinateLayer 0
            |>.coordinate kind)) := by
  simpa only [finiteEulerCAPJunctionCurrent_root_decode] using
    finiteEulerCAPJunctionSource_legal cutoff s

/-- Source amplitude recovered after normalized depth transport. -/
def normalizedJunctionCellAt
    (cutoff : ℕ) (s : ℂ)
    (depth : ℕ) (kind : EulerCAPCellKind)
    (channel : Fin 2) : PhaseScalar :=
  let decoded :=
    closedCAPCoordinatesToReciprocal
      ((finiteEulerCAPJunctionCurrent cutoff s).coordinateLayer depth
        |>.coordinate kind)
  if channel = 0 then
    phaseRealScale (etaConjReal ^ depth) * decoded 0
  else
    phaseRealScale (etaReal ^ depth) * decoded 1

/-- Normalize one expanding refinement step by the conjugate Hat unit. -/
theorem phaseRealScale_etaConj_pow_succ_mul_etaReal
    (depth : ℕ) (value : PhaseScalar) :
    phaseRealScale (etaConjReal ^ (depth + 1)) *
        (phaseRealScale etaReal * value) =
      phaseRealScale (etaConjReal ^ depth) * value := by
  have hpow :
      phaseRealScale (etaConjReal ^ (depth + 1)) =
        phaseRealScale (etaConjReal ^ depth) *
          phaseRealScale etaConjReal := by
    rw [pow_succ, phaseRealScale, phaseRealScale, phaseRealScale, map_mul]
  have hunit :
      phaseRealScale etaConjReal * phaseRealScale etaReal = 1 := by
    rw [phaseRealScale, phaseRealScale, ← map_mul,
      mul_comm, etaReal_mul_etaConjReal, map_one]
  rw [hpow]
  calc
    (phaseRealScale (etaConjReal ^ depth) * phaseRealScale etaConjReal) *
          (phaseRealScale etaReal * value) =
        phaseRealScale (etaConjReal ^ depth) *
          ((phaseRealScale etaConjReal * phaseRealScale etaReal) * value) := by
            ring
    _ = phaseRealScale (etaConjReal ^ depth) * value := by
      rw [hunit, one_mul]

/-- Normalized decoding is unchanged by one CAP refinement. -/
theorem normalizedJunctionCellAt_succ
    (cutoff : ℕ) (s : ℂ)
    (depth : ℕ) (kind : EulerCAPCellKind)
    (channel : Fin 2) :
    normalizedJunctionCellAt cutoff s (depth + 1) kind channel =
      normalizedJunctionCellAt cutoff s depth kind channel := by
  fin_cases channel
  · rw [normalizedJunctionCellAt, normalizedJunctionCellAt,
      finiteEulerCAPJunctionCurrent_decode,
      finiteEulerCAPJunctionCurrent_decode,
      finiteEulerCAPJunctionReciprocalAt,
      Function.iterate_succ_apply']
    change
      phaseRealScale (etaConjReal ^ (depth + 1)) *
          (phaseRealScale etaReal *
            ((refineReciprocalCAPAmplitude^[depth])
              (finiteEulerCAPJunctionSource cutoff s kind)) 0) =
        phaseRealScale (etaConjReal ^ depth) *
          ((refineReciprocalCAPAmplitude^[depth])
            (finiteEulerCAPJunctionSource cutoff s kind)) 0
    exact phaseRealScale_etaConj_pow_succ_mul_etaReal _ _
  · rw [normalizedJunctionCellAt, normalizedJunctionCellAt,
      finiteEulerCAPJunctionCurrent_decode,
      finiteEulerCAPJunctionCurrent_decode,
      finiteEulerCAPJunctionReciprocalAt,
      Function.iterate_succ_apply']
    change
      phaseRealScale (etaReal ^ (depth + 1)) *
          (phaseRealScale etaConjReal *
            ((refineReciprocalCAPAmplitude^[depth])
              (finiteEulerCAPJunctionSource cutoff s kind)) 1) =
        phaseRealScale (etaReal ^ depth) *
          ((refineReciprocalCAPAmplitude^[depth])
            (finiteEulerCAPJunctionSource cutoff s kind)) 1
    exact phaseRealScale_pow_succ_mul_etaConj _ _

/-- Both reciprocal channels normalize back to the source at every depth. -/
theorem normalizedJunctionCellAt_eq_source
    (cutoff : ℕ) (s : ℂ)
    (depth : ℕ) (kind : EulerCAPCellKind)
    (channel : Fin 2) :
    normalizedJunctionCellAt cutoff s depth kind channel =
      finiteEulerCAPJunctionSource cutoff s kind channel := by
  induction depth with
  | zero =>
      fin_cases channel <;>
        simp [normalizedJunctionCellAt,
          finiteEulerCAPJunctionCurrent_decode,
          finiteEulerCAPJunctionReciprocalAt,
          phaseRealScale]
  | succ depth ih =>
      rw [normalizedJunctionCellAt_succ]
      exact ih

/-- The normalized decoded current satisfies the same junction at every depth. -/
theorem normalizedJunction_legal_at_every_depth
    (cutoff : ℕ) (s : ℂ) (depth : ℕ) :
    SatisfiesEulerCAPJunction cutoff s
      (fun kind channel =>
        normalizedJunctionCellAt cutoff s depth kind channel) := by
  have hsource :
      (fun kind channel =>
        normalizedJunctionCellAt cutoff s depth kind channel) =
        finiteEulerCAPJunctionSource cutoff s := by
    funext kind channel
    exact normalizedJunctionCellAt_eq_source
      cutoff s depth kind channel
  rw [hsource]
  exact finiteEulerCAPJunctionSource_legal cutoff s

/-! ## Regression: the Wave 30 arbitrary current is no longer legal -/

/-- At `s = 2`, the independently fixed pole source is the unit phase. -/
theorem junctionPoleSource_two (cutoff : ℕ) :
    junctionPoleSource cutoff (2 : ℂ) = 1 := by
  simp [junctionPoleSource, primitiveEulerCAPSource,
    poleCell, complexToNativePhase]
  have htwo : (2 : ℝ) - 1 = 1 := by norm_num
  rw [htwo]
  exact phaseMk_one

/--
The old geometry-only source fails the new local junction rule.  Its pole
port is zero, whereas the independently constructed pole source at `s = 2`
is one.
-/
theorem geometryOnlyClosedSource_not_junction_legal
    (cutoff : ℕ) :
    ¬ SatisfiesEulerCAPJunction cutoff (2 : ℂ)
      geometryOnlyClosedSource := by
  intro hlegal
  have hcoordinate := congrFun hlegal 2
  simp [SatisfiesEulerCAPJunction, eulerCAPJunctionDefect,
    geometryOnlyClosedSource, unitMellinReciprocal,
    poleCell, primeCell, junctionPoleSource_two] at hcoordinate

end

end NativeEulerCAPInterRoleJunction
end AnalyticEEP
end HatHull
end EEPRH
