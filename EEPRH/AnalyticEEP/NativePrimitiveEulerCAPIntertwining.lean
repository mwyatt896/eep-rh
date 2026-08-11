import EEPRH.AnalyticEEP.NativeIntrinsicEulerCAPCurrent
import EEPRH.AnalyticEEP.NativeSourceCoupledEulerTransfer
import EEPRH.AnalyticEEP.NativeClassicalEulerAgreement

/-!
# Primitive source-coupled Euler currents on the authenticated CAP carrier

This file joins two constructions that previously lived on opposite sides of
the analytic EEP development:

* the exact prime, Archimedean, and pole sources of the finite Euler transfer;
* the five-cell, occurrence-refined, closed Hat/CAP current.

Each arithmetic source is inserted into the contracting reciprocal channel
of its own genuine closed CAP face current.  Collar and boundary cells are
kept explicit and zero at the seed.  The reciprocal Hat identity
`etaReal * etaConjReal = 1` supplies a canonical normalization.  We prove one
finite commuting identity for that normalized cell, iterate it over every
finite patch, and then state the result on the completed inverse-limit
current.

The final cutoff theorem is unconditional on `re s > 1`, the domain on which
the source Euler product itself converges.  No zero-location, forward
admission, weighted-completion, or Riemann-hypothesis premise occurs here.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativePrimitiveEulerCAPIntertwining

open scoped BigOperators QuadraticAlgebra
open Complex Filter Topology
open NativeEulerCAPTileFirst
open NativeIntrinsicEulerCAPCurrent
open NativeHatFrequencyModule
open NativeSpectralEulerHalfPlane
open ClassicalAnalyticLegalHierarchyState

noncomputable section

/-! ## Primitive arithmetic sources as genuine CAP cells -/

/--
The five primitive source amplitudes.  Prime, Archimedean, and pole factors
are separate.  Collar and outer-boundary reservoirs are explicit zero cells
at the seed rather than omitted coordinates.
-/
def primitiveEulerCAPSource
    (cutoff : ℕ) (s : ℂ) : EulerCAPCellKind → PhaseScalar :=
  ![
    complexToNativePhase
      ((EEPRH.Hat.primeTransferDenominator cutoff s)⁻¹),
    complexToNativePhase (Complex.Gammaℝ s),
    complexToNativePhase (s * (s - 1) / 2),
    0,
    0
  ]

/-- Every source starts in the contracting reciprocal Hat channel. -/
def primitiveEulerCAPReciprocalSeed
    (cutoff : ℕ) (s : ℂ)
    (kind : EulerCAPCellKind) : Fin 2 → PhaseScalar :=
  ![0, primitiveEulerCAPSource cutoff s kind]

/--
The reciprocal source after `depth` applications of the authenticated CAP
substitution.
-/
def primitiveEulerCAPReciprocalAt
    (cutoff : ℕ) (s : ℂ)
    (depth : ℕ) (kind : EulerCAPCellKind) : Fin 2 → PhaseScalar :=
  (refineReciprocalCAPAmplitude^[depth])
    (primitiveEulerCAPReciprocalSeed cutoff s kind)

/--
One finite layer of actual closed CAP face currents.  The arithmetic values
are not free scalar fields on the layer: they are coefficients of the two
published closed CAP cycles.
-/
def primitiveEulerCAPCoordinateLayer
    (cutoff : ℕ) (s : ℂ) (depth : ℕ) :
    ClosedCoordinateEulerCAPLayer PhaseScalar where
  coordinate kind :=
    reciprocalToClosedCAPCoordinates
      (primitiveEulerCAPReciprocalAt cutoff s depth kind)

/-- The five-cell Euler current completed through every Hat/CAP scale. -/
def primitiveEulerCAPCurrent
    (cutoff : ℕ) (s : ℂ) :
    CompletedClosedEulerCAPCurrent PhaseScalar where
  coordinateLayer depth :=
    primitiveEulerCAPCoordinateLayer cutoff s depth
  refine_coherent depth := by
    apply ClosedCoordinateEulerCAPLayer.ext
    funext kind
    change
      reciprocalToClosedCAPCoordinates
          (primitiveEulerCAPReciprocalAt cutoff s (depth + 1) kind) =
        refineClosedCoordinates
          (reciprocalToClosedCAPCoordinates
            (primitiveEulerCAPReciprocalAt cutoff s depth kind))
    rw [primitiveEulerCAPReciprocalAt,
      Function.iterate_succ_apply']
    exact
      (refineClosedCoordinates_reciprocalToClosed
        ((refineReciprocalCAPAmplitude^[depth])
          (primitiveEulerCAPReciprocalSeed cutoff s kind))).symm

/-- Decode one cell's two reciprocal amplitudes from the concrete CAP layer. -/
def primitiveEulerCAPDecodedAt
    (cutoff : ℕ) (s : ℂ)
    (depth : ℕ) (kind : EulerCAPCellKind) : Fin 2 → PhaseScalar :=
  closedCAPCoordinatesToReciprocal
    ((primitiveEulerCAPCurrent cutoff s).coordinateLayer depth |>.coordinate kind)

/-- The concrete cell current decodes to the source-generated reciprocal pair. -/
theorem primitiveEulerCAPDecodedAt_eq
    (cutoff : ℕ) (s : ℂ)
    (depth : ℕ) (kind : EulerCAPCellKind) :
    primitiveEulerCAPDecodedAt cutoff s depth kind =
      primitiveEulerCAPReciprocalAt cutoff s depth kind := by
  exact closedCAPCoordinatesToReciprocal_roundtrip _

/-! ## One finite commuting identity -/

/--
Normalize the contracting channel by the reciprocal expanding scale.  This
normalizer is geometry-derived: it uses only the Hat unit relation and does
not depend on `s`.
-/
def normalizedPrimitiveEulerCAPCellAt
    (cutoff : ℕ) (s : ℂ)
    (depth : ℕ) (kind : EulerCAPCellKind) : PhaseScalar :=
  phaseRealScale (etaReal ^ depth) *
    primitiveEulerCAPDecodedAt cutoff s depth kind 1

/-- The native Hat expanding and contracting scale factors cancel exactly. -/
theorem phaseRealScale_pow_succ_mul_etaConj
    (depth : ℕ) (value : PhaseScalar) :
    phaseRealScale (etaReal ^ (depth + 1)) *
        (phaseRealScale etaConjReal * value) =
      phaseRealScale (etaReal ^ depth) * value := by
  have hpow :
      phaseRealScale (etaReal ^ (depth + 1)) =
        phaseRealScale (etaReal ^ depth) * phaseRealScale etaReal := by
    rw [pow_succ, phaseRealScale, phaseRealScale, phaseRealScale, map_mul]
  have hunit :
      phaseRealScale etaReal * phaseRealScale etaConjReal = 1 := by
    rw [phaseRealScale, phaseRealScale, ← map_mul,
      etaReal_mul_etaConjReal, map_one]
  rw [hpow]
  calc
    (phaseRealScale (etaReal ^ depth) * phaseRealScale etaReal) *
          (phaseRealScale etaConjReal * value) =
        phaseRealScale (etaReal ^ depth) *
          ((phaseRealScale etaReal * phaseRealScale etaConjReal) * value) := by
            ring
    _ = phaseRealScale (etaReal ^ depth) * value := by
      rw [hunit, one_mul]

/--
The single-cell commuting square: refine the CAP cell once, then normalize,
or normalize at the previous scale.  The results are identical.
-/
theorem normalizedPrimitiveEulerCAPCellAt_succ
    (cutoff : ℕ) (s : ℂ)
    (depth : ℕ) (kind : EulerCAPCellKind) :
    normalizedPrimitiveEulerCAPCellAt cutoff s (depth + 1) kind =
      normalizedPrimitiveEulerCAPCellAt cutoff s depth kind := by
  rw [normalizedPrimitiveEulerCAPCellAt,
    normalizedPrimitiveEulerCAPCellAt,
    primitiveEulerCAPDecodedAt_eq,
    primitiveEulerCAPDecodedAt_eq,
    primitiveEulerCAPReciprocalAt,
    Function.iterate_succ_apply']
  change
    phaseRealScale (etaReal ^ (depth + 1)) *
        (phaseRealScale etaConjReal *
          ((refineReciprocalCAPAmplitude^[depth])
            (primitiveEulerCAPReciprocalSeed cutoff s kind)) 1) =
      phaseRealScale (etaReal ^ depth) *
        ((refineReciprocalCAPAmplitude^[depth])
          (primitiveEulerCAPReciprocalSeed cutoff s kind)) 1
  exact phaseRealScale_pow_succ_mul_etaConj _ _

/-! ## Finite induction and Fold -/

/-- The one-cell identity iterates through every finite Hat/CAP patch. -/
theorem normalizedPrimitiveEulerCAPCellAt_eq_source
    (cutoff : ℕ) (s : ℂ)
    (depth : ℕ) (kind : EulerCAPCellKind) :
    normalizedPrimitiveEulerCAPCellAt cutoff s depth kind =
      primitiveEulerCAPSource cutoff s kind := by
  induction depth with
  | zero =>
      simp [normalizedPrimitiveEulerCAPCellAt,
        primitiveEulerCAPDecodedAt_eq,
        primitiveEulerCAPReciprocalAt,
        primitiveEulerCAPReciprocalSeed, phaseRealScale]
  | succ depth ih =>
      rw [normalizedPrimitiveEulerCAPCellAt_succ, ih]

/--
Fold the three nontrivial normalized source cells.  This is multiplication
of cell values only after each value has been realized by, transported in,
and decoded from an actual CAP current.
-/
def primitiveEulerCAPFoldAt
    (cutoff : ℕ) (s : ℂ) (depth : ℕ) : PhaseScalar :=
  normalizedPrimitiveEulerCAPCellAt cutoff s depth poleCell *
    normalizedPrimitiveEulerCAPCellAt cutoff s depth archimedeanCell *
      normalizedPrimitiveEulerCAPCellAt cutoff s depth primeCell

/-- One refinement step commutes with the complete three-source Fold. -/
theorem primitiveEulerCAPFoldAt_succ
    (cutoff : ℕ) (s : ℂ) (depth : ℕ) :
    primitiveEulerCAPFoldAt cutoff s (depth + 1) =
      primitiveEulerCAPFoldAt cutoff s depth := by
  simp only [primitiveEulerCAPFoldAt,
    normalizedPrimitiveEulerCAPCellAt_succ]

/-- Every finite CAP depth evaluates to the same source-coupled response. -/
theorem primitiveEulerCAPFoldAt_eq_response
    (cutoff : ℕ) (s : ℂ) (depth : ℕ) :
    primitiveEulerCAPFoldAt cutoff s depth =
      complexToNativePhase
        (EEPRH.Hat.AnalyticEEP.NativeSourceCoupledEulerTransfer.finiteEulerTransferResponse
          cutoff s) := by
  rw [primitiveEulerCAPFoldAt,
    normalizedPrimitiveEulerCAPCellAt_eq_source,
    normalizedPrimitiveEulerCAPCellAt_eq_source,
    normalizedPrimitiveEulerCAPCellAt_eq_source]
  rw [EEPRH.Hat.AnalyticEEP.NativeSourceCoupledEulerTransfer.finiteEulerTransferResponse_eq]
  have harch :
      EEPRH.Hat.xiArchimedeanFactor s =
        (s * (s - 1) / 2) * Complex.Gammaℝ s := by
    rw [EEPRH.Hat.xiArchimedeanFactor]
    ring
  rw [harch, map_mul]
  simp [primitiveEulerCAPSource, primeCell,
    archimedeanCell, poleCell]
  ring

/-! ## Completion and global theorem -/

/--
Global inverse-limit scale theorem: every finite observation of the completed
primitive Euler current has the same normalized Fold response.
-/
theorem primitiveEulerCAPCurrent_global_scale_theorem
    (cutoff : ℕ) (s : ℂ) :
    ∀ depth : ℕ,
      primitiveEulerCAPFoldAt cutoff s depth =
        complexToNativePhase
          (EEPRH.Hat.AnalyticEEP.NativeSourceCoupledEulerTransfer.finiteEulerTransferResponse
            cutoff s) := by
  intro depth
  exact primitiveEulerCAPFoldAt_eq_response cutoff s depth

/--
On the Euler half-plane, the completed finite-source CAP currents converge,
after their intrinsic Fold, to the native insertion of the completed Euler
function.  The CAP depth is arbitrary because the finite commuting identity
has already removed it.
-/
theorem primitiveEulerCAPCurrent_global_cutoff_limit
    {s : ℂ} (hs : 1 < s.re) (depth : ℕ) :
    Tendsto
      (fun cutoff : ℕ =>
        primitiveEulerCAPFoldAt cutoff s depth)
      atTop
      (nhds (complexToNativePhase (EEPRH.Hat.eepXi s))) := by
  simp_rw [primitiveEulerCAPFoldAt_eq_response]
  exact
    (NativeClassicalEulerAgreement.continuous_complexToNativePhase.tendsto
      (EEPRH.Hat.eepXi s)).comp
        (EEPRH.Hat.AnalyticEEP.NativeSourceCoupledEulerTransfer.finiteEulerTransferResponse_tendsto_eepXi
          hs)

/--
The global result in one statement: finite CAP refinement commutes at every
depth, and the source cutoff converges to the completed Euler response on its
unconditional convergence half-plane.
-/
theorem primitiveEulerCAPIntertwining_global
    {s : ℂ} (hs : 1 < s.re) :
    (∀ cutoff depth : ℕ,
      primitiveEulerCAPFoldAt cutoff s (depth + 1) =
        primitiveEulerCAPFoldAt cutoff s depth) ∧
    (∀ depth : ℕ,
      Tendsto
        (fun cutoff : ℕ =>
          primitiveEulerCAPFoldAt cutoff s depth)
        atTop
        (nhds (complexToNativePhase (EEPRH.Hat.eepXi s)))) := by
  constructor
  · intro cutoff depth
    exact primitiveEulerCAPFoldAt_succ cutoff s depth
  · intro depth
    exact primitiveEulerCAPCurrent_global_cutoff_limit hs depth

end

end NativePrimitiveEulerCAPIntertwining
end AnalyticEEP
end HatHull
end EEPRH
