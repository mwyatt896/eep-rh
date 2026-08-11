import EEPRH.HatHull.CAPAPFaceSubstitution
import EEPRH.AnalyticEEP.NativeHatFrequencyModule
import EEPRH.AnalyticEEP.NativePaperCAPMellinLedger

/-!
# The explicit Euler-to-CAP closing route

This file turns Section 3.4 of
`The Riemann Hypothesis and the Einstein Extension Plane` into a typed Lean
construction.  It does four things.

1. It realizes the two reciprocal CAP scale channels whose eigenvalues are
   the two roots of `z² - 3z + 1`.
2. It constructs one CAP current from the single intrinsic Euler current:
   the expanding channel is the completed outer boundary acting on the
   canonical Hat test state, and the contracting channel is the nonzero
   Mellin state of that same current.
3. It proves directly that a completed-Xi zero kills the expanding CAP
   channel without collapsing the contracting channel.
4. It writes the manuscript's direct CAP-to-admission statement (3.22) on
   this exact current, proves that it is precisely `EEPForwardAdmission`, and
   connects it to the existing RH reduction.  The former positive-detail
   decomposition remains only as a legacy equivalent interface.

No square-root deficit, arbitrary scalar reservoir, Mellin-selection premise,
critical-line premise, or RH premise occurs in the construction of the Euler
CAP current, its annihilation theorem, or its strict CAP-substitution
contraction theorem.  The paper's parameter-weighted forward-admission law is
kept visibly separate: the audit proves its exact equivalence to the native
critical-line law rather than silently identifying it with the distinct
reciprocal CAP contraction.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeEulerCAPClosingRoute

open scoped Classical RealInnerProductSpace
open NativeAnalyticEEP.NativeAnalyticEEPPoint
open NativeAnalyticEEPBoundaryFirewall
open NativeHatFrequencyModule
open NativePaperCAPMellinLedger
open NativePhaseRationalReservoir
open NativeSpectralEulerHalfPlane
open NativeSpectralHatCoupling
open NativeXiHatOperator
open NativeXiMellinSelectionBoundary
open NativeCompletedXiEEP
open NativeRiemannReduction

noncomputable section

/-! ## Reciprocal CAP scale carrier -/

/--
The real spectral normal form of the exact two-dimensional closed CAP-current
sector.  Coordinate `0` is the expanding `etaReal` channel and coordinate `1`
is the reciprocal `etaConjReal` channel.
-/
abbrev CAPReciprocalCurrent := Fin 2 → SpectralHatHilbert

/-- Expanding CAP component. -/
def expandingCAPComponent
    (current : CAPReciprocalCurrent) : SpectralHatHilbert :=
  current 0

/-- Contracting CAP component. -/
def contractingCAPComponent
    (current : CAPReciprocalCurrent) : SpectralHatHilbert :=
  current 1

/-- Spectral projector onto the expanding reciprocal CAP channel. -/
def expandingCAPProjector
    (current : CAPReciprocalCurrent) : CAPReciprocalCurrent :=
  ![expandingCAPComponent current, 0]

/-- Spectral projector onto the contracting reciprocal CAP channel. -/
def contractingCAPProjector
    (current : CAPReciprocalCurrent) : CAPReciprocalCurrent :=
  ![0, contractingCAPComponent current]

/-- The two reciprocal spectral projectors reconstruct every CAP current. -/
theorem expanding_add_contracting_projector
    (current : CAPReciprocalCurrent) :
    expandingCAPProjector current + contractingCAPProjector current =
      current := by
  funext channel
  fin_cases channel <;>
    simp [expandingCAPProjector, contractingCAPProjector,
      expandingCAPComponent, contractingCAPComponent]

/-- The expanding projector is idempotent. -/
@[simp]
theorem expandingCAPProjector_idem
    (current : CAPReciprocalCurrent) :
    expandingCAPProjector (expandingCAPProjector current) =
      expandingCAPProjector current := by
  funext channel
  fin_cases channel <;>
    simp [expandingCAPProjector, expandingCAPComponent]

/-- The contracting projector is idempotent. -/
@[simp]
theorem contractingCAPProjector_idem
    (current : CAPReciprocalCurrent) :
    contractingCAPProjector (contractingCAPProjector current) =
      contractingCAPProjector current := by
  funext channel
  fin_cases channel <;>
    simp [contractingCAPProjector, contractingCAPComponent]

/-- The two reciprocal projectors have disjoint images. -/
@[simp]
theorem expanding_contracting_projector_disjoint
    (current : CAPReciprocalCurrent) :
    expandingCAPProjector (contractingCAPProjector current) = 0 := by
  funext channel
  fin_cases channel <;>
    simp [expandingCAPProjector, contractingCAPProjector,
      expandingCAPComponent, contractingCAPComponent]

@[simp]
theorem contracting_expanding_projector_disjoint
    (current : CAPReciprocalCurrent) :
    contractingCAPProjector (expandingCAPProjector current) = 0 := by
  funext channel
  fin_cases channel <;>
    simp [expandingCAPProjector, contractingCAPProjector,
      expandingCAPComponent, contractingCAPComponent]

/--
Substitution in the reciprocal eigenbasis of the occurrence-derived closed
CAP-current sector.
-/
def reciprocalCAPSubstitution
    (current : CAPReciprocalCurrent) : CAPReciprocalCurrent :=
  ![
    etaReal • expandingCAPComponent current,
    etaConjReal • contractingCAPComponent current
  ]

@[simp]
theorem expandingCAPComponent_substitution
    (current : CAPReciprocalCurrent) :
    expandingCAPComponent (reciprocalCAPSubstitution current) =
      etaReal • expandingCAPComponent current :=
  rfl

@[simp]
theorem contractingCAPComponent_substitution
    (current : CAPReciprocalCurrent) :
    contractingCAPComponent (reciprocalCAPSubstitution current) =
      etaConjReal • contractingCAPComponent current :=
  rfl

/-- Substitution acts by `etaReal` on the expanding spectral projector. -/
theorem reciprocalCAPSubstitution_expandingProjector
    (current : CAPReciprocalCurrent) :
    reciprocalCAPSubstitution (expandingCAPProjector current) =
      etaReal • expandingCAPProjector current := by
  funext channel
  fin_cases channel <;>
    simp [reciprocalCAPSubstitution, expandingCAPProjector,
      expandingCAPComponent, contractingCAPComponent]

/-- Substitution acts by `etaConjReal` on the contracting projector. -/
theorem reciprocalCAPSubstitution_contractingProjector
    (current : CAPReciprocalCurrent) :
    reciprocalCAPSubstitution (contractingCAPProjector current) =
      etaConjReal • contractingCAPProjector current := by
  funext channel
  fin_cases channel <;>
    simp [reciprocalCAPSubstitution, contractingCAPProjector,
      expandingCAPComponent, contractingCAPComponent]

/--
The two reciprocal CAP scales are exactly the roots of the characteristic
polynomial already proved for `closedCycleSubstitution`.
-/
theorem reciprocalCAP_characteristic_relations :
    etaReal ^ 2 - 3 * etaReal + 1 = 0 ∧
      etaConjReal ^ 2 - 3 * etaConjReal + 1 = 0 :=
  ⟨etaReal_relation, etaConjReal_relation⟩

/-- Determinant-one reciprocity in the real CAP eigenbasis. -/
theorem reciprocalCAP_scale_product :
    etaReal * etaConjReal = 1 :=
  etaReal_mul_etaConjReal

/-- The reciprocal CAP substitution itself satisfies `S² - 3S + I = 0`. -/
theorem reciprocalCAPSubstitution_quadratic
    (current : CAPReciprocalCurrent) :
    reciprocalCAPSubstitution (reciprocalCAPSubstitution current) -
          3 • reciprocalCAPSubstitution current + current =
      0 := by
  funext channel
  fin_cases channel
  · simp [reciprocalCAPSubstitution, expandingCAPComponent,
      contractingCAPComponent, smul_smul]
    rw [show etaReal * etaReal = 3 * etaReal - 1 by
      nlinarith [etaReal_relation]]
    module
  · simp [reciprocalCAPSubstitution, expandingCAPComponent,
      contractingCAPComponent, smul_smul]
    rw [show etaConjReal * etaConjReal = 3 * etaConjReal - 1 by
      nlinarith [etaConjReal_relation]]
    module

/-! ## Scalar extension of the integral companion carrier -/

/--
The integral companion coordinates after scalar extension to the spectral Hat
Hilbert carrier.  Coordinate substitution is the same integral rule
`(a,b) |-> (-b,a+3b)` proved for the Hat frequency module.
-/
abbrev CAPCompanionCurrent := Fin 2 → SpectralHatHilbert

/-- Scalar-extended integral Hat companion substitution. -/
def companionCAPSubstitution
    (current : CAPCompanionCurrent) : CAPCompanionCurrent :=
  ![-current 1, current 0 + 3 • current 1]

/-- The two real embeddings of one scalar-extended companion current. -/
def companionToReciprocal
    (current : CAPCompanionCurrent) : CAPReciprocalCurrent :=
  ![
    current 0 + etaReal • current 1,
    current 0 + etaConjReal • current 1
  ]

/--
Inverse real-embedding transform.  Distinctness of the two Hat inflation roots
makes the transform globally invertible on the Hilbert-valued carrier.
-/
def reciprocalToCompanion
    (current : CAPReciprocalCurrent) : CAPCompanionCurrent :=
  let second :=
    (etaReal - etaConjReal)⁻¹ • (current 0 - current 1)
  ![current 0 - etaReal • second, second]

/-- Companion substitution diagonalizes to the reciprocal CAP substitution. -/
theorem companionToReciprocal_intertwines
    (current : CAPCompanionCurrent) :
    companionToReciprocal (companionCAPSubstitution current) =
      reciprocalCAPSubstitution (companionToReciprocal current) := by
  funext channel
  fin_cases channel
  · simp [companionToReciprocal, companionCAPSubstitution,
      reciprocalCAPSubstitution, expandingCAPComponent,
      contractingCAPComponent, smul_add, smul_smul]
    rw [show etaReal * etaReal = 3 * etaReal - 1 by
      nlinarith [etaReal_relation]]
    module
  · simp [companionToReciprocal, companionCAPSubstitution,
      reciprocalCAPSubstitution, expandingCAPComponent,
      contractingCAPComponent, smul_add, smul_smul]
    rw [show etaConjReal * etaConjReal = 3 * etaConjReal - 1 by
      nlinarith [etaConjReal_relation]]
    module

@[simp]
theorem reciprocalToCompanion_companionToReciprocal
    (current : CAPCompanionCurrent) :
    reciprocalToCompanion (companionToReciprocal current) = current := by
  have hdelta : etaReal - etaConjReal ≠ 0 :=
    sub_ne_zero.mpr etaReal_ne_etaConjReal
  have hinv :
      (etaReal - etaConjReal)⁻¹ *
          (etaReal - etaConjReal) = 1 :=
    inv_mul_cancel₀ hdelta
  let second :=
    (etaReal - etaConjReal)⁻¹ •
      (companionToReciprocal current 0 -
        companionToReciprocal current 1)
  have hsecond : second = current 1 := by
    dsimp [second, companionToReciprocal]
    calc
      (etaReal - etaConjReal)⁻¹ •
            ((current 0 + etaReal • current 1) -
              (current 0 + etaConjReal • current 1)) =
          ((etaReal - etaConjReal)⁻¹ *
            (etaReal - etaConjReal)) • current 1 := by
              module
      _ = current 1 := by rw [hinv, one_smul]
  funext channel
  fin_cases channel
  · simp only [reciprocalToCompanion]
    change
      companionToReciprocal current 0 - etaReal • second =
        current 0
    rw [hsecond]
    simp [companionToReciprocal]
  · simp only [reciprocalToCompanion]
    exact hsecond

@[simp]
theorem companionToReciprocal_reciprocalToCompanion
    (current : CAPReciprocalCurrent) :
    companionToReciprocal (reciprocalToCompanion current) = current := by
  have hdelta : etaReal - etaConjReal ≠ 0 :=
    sub_ne_zero.mpr etaReal_ne_etaConjReal
  have hmul :
      (etaReal - etaConjReal) *
          (etaReal - etaConjReal)⁻¹ = 1 :=
    mul_inv_cancel₀ hdelta
  let second :=
    (etaReal - etaConjReal)⁻¹ • (current 0 - current 1)
  have hdeltaSecond :
      (etaReal - etaConjReal) • second =
        current 0 - current 1 := by
    dsimp [second]
    rw [smul_smul, hmul, one_smul]
  funext channel
  fin_cases channel
  · simp only [reciprocalToCompanion, companionToReciprocal,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    change
      (current 0 - etaReal • second) + etaReal • second =
        current 0
    module
  · simp only [reciprocalToCompanion, companionToReciprocal,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    change
      (current 0 - etaReal • second) + etaConjReal • second =
        current 1
    calc
      (current 0 - etaReal • second) + etaConjReal • second =
          current 0 - (etaReal - etaConjReal) • second := by
            module
      _ = current 0 - (current 0 - current 1) := by
        rw [hdeltaSecond]
      _ = current 1 := by module

/--
The occurrence-derived CAP substitution and its real reciprocal normal form
obey the same quadratic scale law.
-/
theorem occurrenceCAP_and_reciprocalCAP_share_scale_polynomial :
    (CAPAPFaceSubstitution.closedCycleSubstitution *
          CAPAPFaceSubstitution.closedCycleSubstitution -
          3 • CAPAPFaceSubstitution.closedCycleSubstitution + 1 = 0) ∧
      (etaReal ^ 2 - 3 * etaReal + 1 = 0) ∧
      (etaConjReal ^ 2 - 3 * etaConjReal + 1 = 0) :=
  ⟨CAPAPFaceSubstitution.closedCycleSubstitution_quadratic,
    etaReal_relation, etaConjReal_relation⟩

/-- Determinant one of the exact occurrence matrix is the reciprocal-root law. -/
theorem occurrenceCAP_determinant_matches_reciprocal_scales :
    CAPAPFaceSubstitution.closedCycleSubstitution.det = 1 ∧
      etaReal * etaConjReal = 1 :=
  ⟨CAPAPFaceSubstitution.closedCycleSubstitution_det,
    etaReal_mul_etaConjReal⟩

/-!
## What is already derived from the occurrence table

The following certificate packages only identities computed from the
twenty-two authenticated CAP child occurrences.  In particular, it contains
no Euler zero, Mellin-selection, critical-line, positive-energy, or RH
premise.  Keeping this certificate separate from
`CAPCellEnergyDecomposition` prevents the cellular symplectic conservation
law from being silently treated as a positive Hilbert-space ledger.
-/

/-- Exact structural laws supplied by the occurrence-derived CAP complex. -/
structure CAPOccurrenceStructuralCertificate : Prop where
  cellular_chain_map :
    (AP.boundary2 (R := ℤ)) *
          CAPAPFaceSubstitution.faceSubstitution =
      (AP.substitution1 (R := ℤ)) *
          (AP.boundary2 (R := ℤ))
  closed_sector_quadratic :
    CAPAPFaceSubstitution.closedCycleSubstitution *
          CAPAPFaceSubstitution.closedCycleSubstitution -
          3 • CAPAPFaceSubstitution.closedCycleSubstitution + 1 =
      0
  closed_sector_determinant :
    CAPAPFaceSubstitution.closedCycleSubstitution.det = 1
  alternating_flux_conservation :
    CAPAPFaceSubstitution.closedCycleSubstitution.transpose *
          CAPAPFaceSubstitution.closedCycleAlternatingForm *
          CAPAPFaceSubstitution.closedCycleSubstitution =
      CAPAPFaceSubstitution.closedCycleAlternatingForm
  companion_intertwining :
    CAPAPFaceSubstitution.closedCycleSubstitution *
          CAPAPFaceSubstitution.closedCycleCompanionBasis =
      CAPAPFaceSubstitution.closedCycleCompanionBasis *
          CAPAPFaceSubstitution.frequencyCompanionSubstitution
  companion_basis_left_inverse :
    CAPAPFaceSubstitution.closedCycleCompanionBasisInv *
          CAPAPFaceSubstitution.closedCycleCompanionBasis =
      1
  companion_basis_right_inverse :
    CAPAPFaceSubstitution.closedCycleCompanionBasis *
          CAPAPFaceSubstitution.closedCycleCompanionBasisInv =
      1
  companion_signed_conservation :
    CAPAPFaceSubstitution.frequencyCompanionSubstitution.transpose *
          CAPAPFaceSubstitution.frequencyCompanionLorentzForm *
          CAPAPFaceSubstitution.frequencyCompanionSubstitution =
      CAPAPFaceSubstitution.frequencyCompanionLorentzForm
  companion_signed_form_det :
    CAPAPFaceSubstitution.frequencyCompanionLorentzForm.det = -5

/-- The published occurrence table constructs the full structural certificate. -/
theorem capOccurrenceStructuralCertificate :
    CAPOccurrenceStructuralCertificate where
  cellular_chain_map :=
    CAPAPFaceSubstitution.boundary2_faceSubstitution
  closed_sector_quadratic :=
    CAPAPFaceSubstitution.closedCycleSubstitution_quadratic
  closed_sector_determinant :=
    CAPAPFaceSubstitution.closedCycleSubstitution_det
  alternating_flux_conservation :=
    CAPAPFaceSubstitution.closedCycleSubstitution_preserves_alternatingForm
  companion_intertwining :=
    CAPAPFaceSubstitution.closedCycleSubstitution_companion_intertwining
  companion_basis_left_inverse :=
    CAPAPFaceSubstitution.closedCycleCompanionBasisInv_mul
  companion_basis_right_inverse :=
    CAPAPFaceSubstitution.closedCycleCompanionBasis_mul_inv
  companion_signed_conservation :=
    CAPAPFaceSubstitution.frequencyCompanion_preserves_lorentzForm
  companion_signed_form_det :=
    CAPAPFaceSubstitution.frequencyCompanionLorentzForm_det

/-! ## The single-source Euler CAP cellular current -/

/--
The cellular source package stores only the intrinsic Euler current.  Its
neutral, pole--Mellin, outer-boundary, and Mellin cells below are all derived
functions; none can be supplied independently by a caller.
-/
structure EulerCAPCellCurrent where
  source : IntrinsicEulerCurrent

/-- Canonical cellular package of one intrinsic Euler source. -/
def intrinsicEulerCAPCells
    (current : IntrinsicEulerCurrent) : EulerCAPCellCurrent :=
  ⟨current⟩

/-- The neutral half-reservoir as an actual Hat-channel cell. -/
def capNeutralHatCell
    (_cells : EulerCAPCellCurrent) : SpectralHatHilbert :=
  spectralHatMultiplicationOperator nativeHalf xiOperatorTestState

/-- The pole-weighted Mellin coefficient of the cellular Euler source. -/
def capPoleMellinCoefficient
    (cells : EulerCAPCellCurrent) : PhaseScalar :=
  nativeQuarter *
    (nativeS cells.source.sigma cells.source.tau *
      nativeSSubOne cells.source.sigma cells.source.tau) *
    cells.source.mellinIntegral

/-- The pole-weighted Mellin term as an actual Hat-channel cell. -/
def capPoleMellinHatCell
    (cells : EulerCAPCellCurrent) : SpectralHatHilbert :=
  spectralHatMultiplicationOperator
    (capPoleMellinCoefficient cells) xiOperatorTestState

/-- The completed outer cell obtained by adding the two source cells. -/
def capCompletedOuterHatCell
    (cells : EulerCAPCellCurrent) : SpectralHatHilbert :=
  capNeutralHatCell cells + capPoleMellinHatCell cells

/-- The noncollapsed Mellin channel of the same cellular source. -/
def capSourceMellinHatCell
    (cells : EulerCAPCellCurrent) : SpectralHatHilbert :=
  cells.source.mellinMode

/-- Native phase multiplication distributes over addition of coefficients. -/
theorem spectralHatMultiplicationOperator_add_apply
    (left right : PhaseScalar)
    (state : SpectralHatHilbert) :
    spectralHatMultiplicationOperator (left + right) state =
      spectralHatMultiplicationOperator left state +
        spectralHatMultiplicationOperator right state := by
  apply spectralHat_ext <;>
    simp [spectralHatMultiplicationOperator,
      spectralHatMultiplicationLinear, spectralHatAction]
  <;> module

/--
The cellular outer cell is exactly multiplication by the completed Euler
boundary.  This is now a derived identity, not the definition of the cell
package.
-/
theorem capCompletedOuterHatCell_eq_boundaryAction
    (cells : EulerCAPCellCurrent) :
    capCompletedOuterHatCell cells =
      spectralHatMultiplicationOperator
        (capOuterBoundary cells.source) xiOperatorTestState := by
  rw [capCompletedOuterHatCell, capNeutralHatCell,
    capPoleMellinHatCell, ← spectralHatMultiplicationOperator_add_apply]
  simp [capPoleMellinCoefficient, capOuterBoundary,
    outerBoundary, coordinate]

/--
Project the source cells into the two reciprocal CAP channels.  The first
coordinate is the completed outer cell assembled above; the second is the
Mellin cell of the same source.
-/
def capCellSpectralProjection
    (cells : EulerCAPCellCurrent) : CAPReciprocalCurrent :=
  ![capCompletedOuterHatCell cells, capSourceMellinHatCell cells]

/-! ## The single-source Euler CAP current -/

/--
The explicit Euler-to-CAP coefficient map in reciprocal coordinates, obtained
by projecting the cellular source package.  Neither reciprocal coordinate is
an independently supplied readout.
-/
def eulerCAPCurrent
    (current : IntrinsicEulerCurrent) : CAPReciprocalCurrent :=
  capCellSpectralProjection (intrinsicEulerCAPCells current)

/--
The same Euler current in the scalar-extended integral companion coordinates.
Together with the exact occurrence-to-companion conjugacy in
`CAPAPFaceSubstitution`, this is the constructed normal-form bridge promised
by equation (3.17).
-/
def eulerCAPCompanionCurrent
    (current : IntrinsicEulerCurrent) : CAPCompanionCurrent :=
  reciprocalToCompanion (eulerCAPCurrent current)

@[simp]
theorem eulerCAPCompanionCurrent_toReciprocal
    (current : IntrinsicEulerCurrent) :
    companionToReciprocal (eulerCAPCompanionCurrent current) =
      eulerCAPCurrent current :=
  companionToReciprocal_reciprocalToCompanion _

/--
Substitution on the occurrence-derived companion carrier agrees exactly with
the reciprocal spectral substitution used by the Euler CAP current.
-/
theorem eulerCAPCompanionCurrent_substitution_intertwining
    (current : IntrinsicEulerCurrent) :
    companionToReciprocal
        (companionCAPSubstitution (eulerCAPCompanionCurrent current)) =
      reciprocalCAPSubstitution (eulerCAPCurrent current) := by
  rw [companionToReciprocal_intertwines,
    eulerCAPCompanionCurrent_toReciprocal]

@[simp]
theorem expandingCAPComponent_eulerCAPCurrent
    (current : IntrinsicEulerCurrent) :
    expandingCAPComponent (eulerCAPCurrent current) =
      spectralHatMultiplicationOperator
        (capOuterBoundary current) xiOperatorTestState :=
  capCompletedOuterHatCell_eq_boundaryAction
    (intrinsicEulerCAPCells current)

@[simp]
theorem contractingCAPComponent_eulerCAPCurrent
    (current : IntrinsicEulerCurrent) :
    contractingCAPComponent (eulerCAPCurrent current) =
      capMellinMode current :=
  rfl

/--
The completed-Xi boundary condition annihilates the expanding CAP component.
This is a theorem about the explicit source formula, not a definition or an
admission predicate.
-/
theorem xiZero_annihilates_expandingCAP
    {sigma tau : ℝ}
    (hzero :
      capOuterBoundary (intrinsicEulerCurrent sigma tau) = 0) :
    expandingCAPComponent
        (eulerCAPCurrent (intrinsicEulerCurrent sigma tau)) = 0 := by
  rw [expandingCAPComponent_eulerCAPCurrent, hzero,
    spectralHatMultiplicationOperator_zero]
  rfl

/--
At the same completed-Xi zero the reciprocal contracting CAP channel remains
nonzero.  Thus all zero parameters do not collapse to the zero hierarchy.
-/
theorem xiZero_preserves_nonzero_contractingCAP
    {sigma tau : ℝ}
    (hzero :
      capOuterBoundary (intrinsicEulerCurrent sigma tau) = 0) :
    contractingCAPComponent
        (eulerCAPCurrent (intrinsicEulerCurrent sigma tau)) ≠ 0 := by
  rw [contractingCAPComponent_eulerCAPCurrent]
  exact mellin_mode_nonzero_at_closed_outer_boundary hzero

/-- The two source conclusions at a completed-Xi zero, bundled together. -/
theorem xiZero_eulerCAP_split
    {sigma tau : ℝ}
    (hzero :
      capOuterBoundary (intrinsicEulerCurrent sigma tau) = 0) :
    expandingCAPComponent
          (eulerCAPCurrent (intrinsicEulerCurrent sigma tau)) = 0 ∧
      contractingCAPComponent
          (eulerCAPCurrent (intrinsicEulerCurrent sigma tau)) ≠ 0 :=
  ⟨xiZero_annihilates_expandingCAP hzero,
    xiZero_preserves_nonzero_contractingCAP hzero⟩

/--
At a completed-Xi zero, the full Euler CAP current lies in the contracting
spectral subspace.  This is the projector form of equation (3.19).
-/
theorem xiZero_eulerCAPCurrent_eq_contractingProjector
    {sigma tau : ℝ}
    (hzero :
      capOuterBoundary (intrinsicEulerCurrent sigma tau) = 0) :
    eulerCAPCurrent (intrinsicEulerCurrent sigma tau) =
      contractingCAPProjector
        (eulerCAPCurrent (intrinsicEulerCurrent sigma tau)) := by
  funext channel
  fin_cases channel
  · simpa [contractingCAPProjector, expandingCAPComponent,
      contractingCAPComponent] using
      xiZero_annihilates_expandingCAP hzero
  · simp [contractingCAPProjector, contractingCAPComponent]

/--
Consequently the occurrence-normal-form substitution acts on a zero current
by the contracting reciprocal scale.  This is an unconditional CAP spectral
statement; it is distinct from the parameter-weighted Mellin passivity law.
-/
theorem reciprocalCAPSubstitution_eulerCAPCurrent_at_zero
    {sigma tau : ℝ}
    (hzero :
      capOuterBoundary (intrinsicEulerCurrent sigma tau) = 0) :
    reciprocalCAPSubstitution
        (eulerCAPCurrent (intrinsicEulerCurrent sigma tau)) =
      etaConjReal •
        eulerCAPCurrent (intrinsicEulerCurrent sigma tau) := by
  rw [xiZero_eulerCAPCurrent_eq_contractingProjector hzero,
    reciprocalCAPSubstitution_contractingProjector]

/-! ## The paper's direct CAP--Mellin admission interface -/

/--
The Mellin observation of a reciprocal CAP current is its contracting
component.  On the single-source Euler current this is not an independently
supplied readout: it is definitionally the Mellin mode of the same source.
-/
def capMellinObservation
    (current : CAPReciprocalCurrent) : SpectralHatHilbert :=
  contractingCAPComponent current

@[simp]
theorem capMellinObservation_eulerCAPCurrent
    (current : IntrinsicEulerCurrent) :
    capMellinObservation (eulerCAPCurrent current) =
      capMellinMode current :=
  rfl

/-- CAP substitution acts on the Mellin observation by the reciprocal root. -/
@[simp]
theorem capMellinObservation_reciprocalCAPSubstitution
    (current : CAPReciprocalCurrent) :
    capMellinObservation (reciprocalCAPSubstitution current) =
      etaConjReal • capMellinObservation current :=
  rfl

/-- The reciprocal Hat root is strictly below one. -/
theorem etaConjReal_lt_one_for_CAP :
    etaConjReal < 1 := by
  have hsqrtSquare : (Real.sqrt 5) ^ 2 = 5 := by
    norm_num
  have hsqrtNonnegative : 0 ≤ Real.sqrt 5 :=
    Real.sqrt_nonneg 5
  rw [etaConjReal]
  nlinarith

/--
At a completed-Xi zero, the CAP Mellin observation is nonzero and CAP
substitution strictly contracts its Hilbert norm.  This is the exact positive
norm consequence of the already-proved reciprocal CAP eigenspace statement.
It concerns `reciprocalCAPSubstitution`; the parameter-weighted operator
`spectralForwardHierarchyTransfer` is treated separately below.
-/
theorem capMellinObservation_strictly_contracts_at_zero
    {sigma tau : ℝ}
    (hzero :
      capOuterBoundary (intrinsicEulerCurrent sigma tau) = 0) :
    ‖capMellinObservation
          (reciprocalCAPSubstitution
            (eulerCAPCurrent (intrinsicEulerCurrent sigma tau)))‖ <
      ‖capMellinObservation
          (eulerCAPCurrent (intrinsicEulerCurrent sigma tau))‖ := by
  rw [capMellinObservation_reciprocalCAPSubstitution,
    norm_smul, Real.norm_eq_abs, abs_of_pos etaConjReal_pos]
  have hmode :
      capMellinObservation
          (eulerCAPCurrent (intrinsicEulerCurrent sigma tau)) ≠ 0 := by
    simpa [capMellinObservation] using
      xiZero_preserves_nonzero_contractingCAP hzero
  have hnorm :
      0 <
        ‖capMellinObservation
          (eulerCAPCurrent (intrinsicEulerCurrent sigma tau))‖ :=
    norm_pos_iff.mpr hmode
  nlinarith [etaConjReal_lt_one_for_CAP]

/--
The reciprocal CAP contraction and the paper's parameter-weighted forward
transfer are different operators.  In particular, at a hypothetical zero on
the strict right half-plane their outputs on the nonzero source Mellin mode
cannot be identified: CAP substitution contracts, whereas the weighted
forward transfer expands.  Thus equation (3.22) needs its stated
CAP--Mellin scale-compatibility argument; it does not follow by replacing
`T_s` with `reciprocalCAPSubstitution`.
-/
theorem forwardWeightedTransfer_ne_CAPSubstitution_at_rightZero
    {sigma tau : ℝ}
    (hzero :
      capOuterBoundary (intrinsicEulerCurrent sigma tau) = 0)
    (hsigma : (1 / 2 : ℝ) < sigma) :
    spectralForwardHierarchyTransfer (sigma, tau)
        (capMellinObservation
          (eulerCAPCurrent (intrinsicEulerCurrent sigma tau))) ≠
      capMellinObservation
        (reciprocalCAPSubstitution
          (eulerCAPCurrent (intrinsicEulerCurrent sigma tau))) := by
  intro heq
  have hmode :
      capMellinObservation
          (eulerCAPCurrent (intrinsicEulerCurrent sigma tau)) ≠ 0 := by
    simpa [capMellinObservation] using
      xiZero_preserves_nonzero_contractingCAP hzero
  have hcontracted :=
    capMellinObservation_strictly_contracts_at_zero hzero
  have hforwardLe :
      ‖spectralForwardHierarchyTransfer (sigma, tau)
          (capMellinObservation
            (eulerCAPCurrent (intrinsicEulerCurrent sigma tau)))‖ ≤
        ‖capMellinObservation
          (eulerCAPCurrent (intrinsicEulerCurrent sigma tau))‖ := by
    rw [heq]
    exact hcontracted.le
  have hsigmaLe : sigma ≤ (1 / 2 : ℝ) :=
    (norm_spectralForwardHierarchyTransfer_le_iff
      (sigma, tau) hmode).mp hforwardLe
  linarith

/--
Equation (3.22) of the manuscript, written directly on the explicit CAP
current.  This is the CAP-coordinate form of forward EEP admission; it is not
the deprecated complementary-energy ledger.
-/
def PaperDirectCAPToAdmission : Prop :=
  ∀ sigma tau : ℝ,
    capOuterBoundary (intrinsicEulerCurrent sigma tau) = 0 →
      ‖spectralForwardHierarchyTransfer (sigma, tau)
          (capMellinObservation
            (eulerCAPCurrent (intrinsicEulerCurrent sigma tau)))‖ ≤
        ‖capMellinObservation
          (eulerCAPCurrent (intrinsicEulerCurrent sigma tau))‖

/--
The paper's equation (3.22) is exactly `EEPForwardAdmission` after expanding
the source-derived CAP Mellin observation.
-/
theorem paperDirectCAPToAdmission_iff_eepForwardAdmission :
    PaperDirectCAPToAdmission ↔
      EEPRH.HatHull.AnalyticEEP.NativeAnalyticEEPBoundaryFirewall.EEPForwardAdmission := by
  simp only [PaperDirectCAPToAdmission,
    EEPRH.HatHull.AnalyticEEP.NativeAnalyticEEPBoundaryFirewall.EEPForwardAdmission,
    EEPRH.HatHull.AnalyticEEP.NativeAnalyticEEPBoundaryFirewall.CurrentDerivedMellinSelection,
    capMellinObservation_eulerCAPCurrent,
    capOuterBoundary, capMellinMode, intrinsicEulerCurrent]

/-- Equation (3.22) has exactly the native critical-line strength. -/
theorem paperDirectCAPToAdmission_iff_criticalLine :
    PaperDirectCAPToAdmission ↔ NativeXiCriticalLineLaw := by
  rw [paperDirectCAPToAdmission_iff_eepForwardAdmission]
  exact
    EEPRH.HatHull.AnalyticEEP.NativeAnalyticEEPBoundaryFirewall.eepForwardAdmission_iff_criticalLine

/-- The paper's direct CAP admission law closes the verified RH reduction. -/
theorem riemannHypothesis_of_paperDirectCAPToAdmission
    (hadmission : PaperDirectCAPToAdmission) :
    RiemannHypothesis := by
  exact
    EEPRH.HatHull.AnalyticEEP.NativeAnalyticEEPBoundaryFirewall.riemannHypothesis_of_eepForwardAdmission
    (paperDirectCAPToAdmission_iff_eepForwardAdmission.mp hadmission)

/-! ## Legacy source-derived energy certificate

The current manuscript closes through direct `EEPForwardAdmission` followed
by reflection.  The structures below are retained as an equivalent legacy
formulation and for compatibility with the earlier CAP energy audit.
-/

/--
The visible channel is formed from the contracting component of the explicit
Euler CAP current, followed by the already-defined parameter-weighted Hat
transfer.
-/
def canonicalCAPVisible
    (current : IntrinsicEulerCurrent) : SpectralHatHilbert :=
  spectralForwardHierarchyTransfer (current.sigma, current.tau)
    (contractingCAPComponent (eulerCAPCurrent current))

@[simp]
theorem canonicalCAPVisible_eq
    (current : IntrinsicEulerCurrent) :
    canonicalCAPVisible current =
      spectralForwardHierarchyTransfer (current.sigma, current.tau)
        (capMellinMode current) :=
  rfl

/--
The former CAP coefficient formulation of the direct admission law.

The detail and boundary remainder are actual functions of the explicit source
current.  `energy_decomposition` is the cell-partition identity, while
`boundary_remainder_zero` says that the source remainder vanishes when both
the expanding CAP coordinate and the Euler outer boundary vanish.
-/
structure CAPCellEnergyDecomposition where
  detail : IntrinsicEulerCurrent → SpectralHatHilbert
  boundaryRemainder :
    CAPReciprocalCurrent → PhaseScalar → ℝ
  energy_decomposition :
    ∀ current : IntrinsicEulerCurrent,
      ‖capMellinMode current‖ ^ 2 -
          ‖canonicalCAPVisible current‖ ^ 2 -
          ‖detail current‖ ^ 2 =
        boundaryRemainder (eulerCAPCurrent current)
          (capOuterBoundary current)
  boundary_remainder_zero :
    ∀ (current : CAPReciprocalCurrent) (boundary : PhaseScalar),
      expandingCAPComponent current = 0 →
      boundary = 0 →
      boundaryRemainder current boundary = 0

/-- The canonical manuscript extractor supplied by a CAP cell decomposition. -/
def canonicalCAPDetailExtractor
    (decomposition : CAPCellEnergyDecomposition) :
    IntrinsicCAPDetailExtractor :=
  ⟨decomposition.detail⟩

@[simp]
theorem intrinsicCAPDetail_canonical
    (decomposition : CAPCellEnergyDecomposition)
    (current : IntrinsicEulerCurrent) :
    intrinsicCAPDetail (canonicalCAPDetailExtractor decomposition) current =
      decomposition.detail current :=
  rfl

/--
The explicit source CAP split and cell-energy formula produce equation (3.22)
at every completed-Xi zero.
-/
theorem canonicalCAPDetailExtractor_ledger
    (decomposition : CAPCellEnergyDecomposition) :
    PaperIntrinsicCAPDetailLedger
      (canonicalCAPDetailExtractor decomposition) := by
  intro sigma tau hzero
  let current := intrinsicEulerCurrent sigma tau
  have hexpanding :
      expandingCAPComponent (eulerCAPCurrent current) = 0 := by
    exact xiZero_annihilates_expandingCAP hzero
  have hremainder :
      decomposition.boundaryRemainder
          (eulerCAPCurrent current) (capOuterBoundary current) = 0 := by
    exact decomposition.boundary_remainder_zero
      (eulerCAPCurrent current) (capOuterBoundary current)
      hexpanding hzero
  have henergy := decomposition.energy_decomposition current
  rw [hremainder] at henergy
  simp [current, canonicalCAPVisible, intrinsicEulerCurrent,
    point] at henergy ⊢
  linarith

/--
Any source-derived CAP cell-energy decomposition contains the full native
critical-line theorem.  This makes its logical strength explicit at the
constructor boundary: the positive decomposition is not a consequence of
the occurrence-level alternating-flux certificate alone.
-/
theorem nativeXiCriticalLine_of_eulerCAPCellEnergyDecomposition
    (decomposition : CAPCellEnergyDecomposition) :
    NativeXiCriticalLineLaw := by
  exact paperIntrinsicLosslessLedger_iff_criticalLine.mp
    (paperIntrinsicCAPDetailLedger_implies_losslessLedger
      (canonicalCAPDetailExtractor decomposition)
      (canonicalCAPDetailExtractor_ledger decomposition))

/--
Consequently, an off-critical native Xi zero rules out an inhabitant of the
positive CAP cell-energy interface.  This is a symbolic theorem, not a
finite or numerical test.
-/
theorem no_eulerCAPCellEnergyDecomposition_of_offCriticalZero
    {sigma tau : ℝ}
    (hzero : nativeXiEEP sigma tau = 0)
    (hoff : sigma ≠ (1 / 2 : ℝ)) :
    ¬ Nonempty CAPCellEnergyDecomposition := by
  rintro ⟨decomposition⟩
  exact hoff
    (nativeXiCriticalLine_of_eulerCAPCellEnergyDecomposition
      decomposition sigma tau hzero)

/--
End-to-end closure of the manuscript route: a CAP cell-energy decomposition
for the explicit Euler CAP current yields Mathlib's `RiemannHypothesis`.
-/
theorem riemannHypothesis_of_eulerCAPCellEnergyDecomposition
    (decomposition : CAPCellEnergyDecomposition) :
    RiemannHypothesis := by
  exact riemannHypothesis_of_paperIntrinsicCAPDetailLedger
    (canonicalCAPDetailExtractor decomposition)
    (canonicalCAPDetailExtractor_ledger decomposition)

end

end NativeEulerCAPClosingRoute
end AnalyticEEP
end HatHull
end EEPRH
