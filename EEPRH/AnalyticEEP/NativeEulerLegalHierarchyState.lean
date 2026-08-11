import EEPRH.AnalyticEEP.NativeSpectralEulerNonvanishing
import EEPRH.AnalyticEEP.NativeUnifiedAnalyticEEP
import EEPRH.AnalyticEEP.NativeHilbertFoldObstruction

/-!
# The native Euler value as a completed legal Hat hierarchy state

The spectral Euler construction on `σ > 1` produces an intrinsic
two-coordinate EEP phase value.  This module places that value on genuine
legal Hat hierarchy cylinders and then in their PF Hilbert completion.

The construction uses two real Hat-energy channels.  At level zero the two
channels are the scalar-line Hat cells carrying the real and phase
coordinates.  Every deeper representative is obtained by the published
PF-normalized legal refinement.  Hence the family is exactly projective, and
all of its representatives determine one completed state.

We prove:

* faithful evaluation at the root legal Hat patch;
* exact compatibility with every legal hierarchy refinement;
* exact agreement between every finite representative and the completed
  state;
* exact root-level Fold for the native phase multiplication;
* convergence of finite Euler products to the completed legal hierarchy
  state on `σ > 1`; and
* chirality/phase-conjugation compatibility.

The root Fold is the strongest multiplication statement available for this
PF-normalized carrier.  The already-proved refinement obstruction shows that
pointwise finite-cylinder Fold cannot descend to an ambient Fold on the
whole Hilbert completion.  Accordingly this module does not claim an
arbitrary completed-carrier Fold, analytic continuation, a functional
equation, an identification with classical `Xi`, or RH.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeEulerLegalHierarchyState

open scoped BigOperators Topology RealInnerProductSpace
open Filter
open NativeSpectralEulerHalfPlane

noncomputable section

/-! ## Two legal Hat channels -/

/-- Two phase channels at one genuine finite legal Hat hierarchy level. -/
abbrev FinitePhaseHierarchyState (level : ℕ) :=
  PiLp 2 (fun _ : Fin 2 => AnalyticTowerObject level)

/-- Two phase channels in the completed PF legal-Hat hierarchy carrier. -/
abbrev CompletedPhaseHierarchyState :=
  PiLp 2 (fun _ : Fin 2 => AnalyticHilbertCompletion)

/-- Constructor for a two-channel finite legal hierarchy state. -/
def finitePhaseMk
    {level : ℕ}
    (realChannel phaseChannel : AnalyticTowerObject level) :
    FinitePhaseHierarchyState level :=
  WithLp.toLp 2 ![realChannel, phaseChannel]

/-- Real channel of a finite legal hierarchy state. -/
def finitePhaseRe
    {level : ℕ}
    (state : FinitePhaseHierarchyState level) :
    AnalyticTowerObject level :=
  WithLp.ofLp state 0

/-- Phase channel of a finite legal hierarchy state. -/
def finitePhaseIm
    {level : ℕ}
    (state : FinitePhaseHierarchyState level) :
    AnalyticTowerObject level :=
  WithLp.ofLp state 1

@[simp]
theorem finitePhaseRe_mk
    {level : ℕ}
    (realChannel phaseChannel : AnalyticTowerObject level) :
    finitePhaseRe (finitePhaseMk realChannel phaseChannel) =
      realChannel := by
  simp [finitePhaseRe, finitePhaseMk]

@[simp]
theorem finitePhaseIm_mk
    {level : ℕ}
    (realChannel phaseChannel : AnalyticTowerObject level) :
    finitePhaseIm (finitePhaseMk realChannel phaseChannel) =
      phaseChannel := by
  simp [finitePhaseIm, finitePhaseMk]

/-- Constructor for a two-channel completed legal hierarchy state. -/
def completedPhaseMk
    (realChannel phaseChannel : AnalyticHilbertCompletion) :
    CompletedPhaseHierarchyState :=
  WithLp.toLp 2 ![realChannel, phaseChannel]

/-- Real channel of a completed legal hierarchy state. -/
def completedPhaseRe
    (state : CompletedPhaseHierarchyState) :
    AnalyticHilbertCompletion :=
  WithLp.ofLp state 0

/-- Phase channel of a completed legal hierarchy state. -/
def completedPhaseIm
    (state : CompletedPhaseHierarchyState) :
    AnalyticHilbertCompletion :=
  WithLp.ofLp state 1

@[simp]
theorem completedPhaseRe_mk
    (realChannel phaseChannel : AnalyticHilbertCompletion) :
    completedPhaseRe (completedPhaseMk realChannel phaseChannel) =
      realChannel := by
  simp [completedPhaseRe, completedPhaseMk]

@[simp]
theorem completedPhaseIm_mk
    (realChannel phaseChannel : AnalyticHilbertCompletion) :
    completedPhaseIm (completedPhaseMk realChannel phaseChannel) =
      phaseChannel := by
  simp [completedPhaseIm, completedPhaseMk]

/-! ## Root cells and their exact legal refinement tower -/

/-- One real number on the scalar line of the real Hat coefficient ring. -/
def scalarHatCell (value : ℝ) : NativeAnalyticCell :=
  Hat.mk value 0

@[simp]
theorem scalarHatCell_zero :
    scalarHatCell 0 = 0 := by
  ext <;> simp [scalarHatCell]

@[simp]
theorem scalarHatCell_add
    (left right : ℝ) :
    scalarHatCell (left + right) =
      scalarHatCell left + scalarHatCell right := by
  ext <;> simp [scalarHatCell]

@[simp]
theorem scalarHatCell_neg
    (value : ℝ) :
    scalarHatCell (-value) = -scalarHatCell value := by
  ext <;> simp [scalarHatCell]

@[simp]
theorem scalarHatCell_smul
    (scalar value : ℝ) :
    scalarHatCell (scalar * value) =
      scalar • scalarHatCell value := by
  ext <;> simp [scalarHatCell]

@[simp]
theorem scalarHatCell_mul
    (left right : ℝ) :
    scalarHatCell left * scalarHatCell right =
      scalarHatCell (left * right) := by
  ext <;> simp [scalarHatCell, Hat.mk_mul_mk]

/-- Root legal cylinder carrying one real scalar-line Hat cell. -/
def rootScalarCylinder (value : ℝ) : AnalyticTowerObject 0 :=
  nativeAnalyticCellCylinder 0 (scalarHatCell value)

/-- The zero scalar gives the zero legal root cylinder. -/
@[simp]
theorem rootScalarCylinder_zero :
    rootScalarCylinder 0 = 0 := by
  apply PiLp.ext
  intro patch
  apply Hat.RealEnergySector.equivCoeff.injective
  change Hat.mk 0 0 = 0
  ext <;> simp

/-- Root scalar cylinders preserve addition exactly. -/
@[simp]
theorem rootScalarCylinder_add
    (left right : ℝ) :
    rootScalarCylinder (left + right) =
      rootScalarCylinder left + rootScalarCylinder right := by
  apply PiLp.ext
  intro patch
  apply Hat.RealEnergySector.equivCoeff.injective
  change
    Hat.mk (left + right) 0 =
      Hat.mk left 0 + Hat.mk right 0
  ext <;> simp

/-- Root scalar cylinders preserve negation exactly. -/
@[simp]
theorem rootScalarCylinder_neg
    (value : ℝ) :
    rootScalarCylinder (-value) =
      -rootScalarCylinder value := by
  apply PiLp.ext
  intro patch
  apply Hat.RealEnergySector.equivCoeff.injective
  change Hat.mk (-value) 0 = -(Hat.mk value 0)
  ext <;> simp

/-- Root scalar cylinders preserve subtraction exactly. -/
@[simp]
theorem rootScalarCylinder_sub
    (left right : ℝ) :
    rootScalarCylinder (left - right) =
      rootScalarCylinder left - rootScalarCylinder right := by
  rw [sub_eq_add_neg, sub_eq_add_neg,
    rootScalarCylinder_add, rootScalarCylinder_neg]

/-- Root scalar cylinders preserve real scalar multiplication exactly. -/
@[simp]
theorem rootScalarCylinder_smul
    (scalar value : ℝ) :
    rootScalarCylinder (scalar * value) =
      scalar • rootScalarCylinder value := by
  apply PiLp.ext
  intro patch
  apply Hat.RealEnergySector.equivCoeff.injective
  change
    Hat.mk (scalar * value) 0 =
      scalar • Hat.mk value 0
  ext <;> simp

/-- Root scalar cylinders preserve the native pointwise Hat Fold. -/
@[simp]
theorem rootScalarCylinder_fold
    (left right : ℝ) :
    cylinderL2Fold
        (rootScalarCylinder left)
        (rootScalarCylinder right) =
      rootScalarCylinder (left * right) := by
  unfold rootScalarCylinder
  rw [nativeAnalyticCellCylinder_fold,
    scalarHatCell_mul]

/-- The root scalar cylinder as a real-linear map. -/
def rootScalarCylinderLinear :
    ℝ →ₗ[ℝ] AnalyticTowerObject 0 where
  toFun := rootScalarCylinder
  map_add' := rootScalarCylinder_add
  map_smul' := by
    intro scalar value
    simpa only [RingHom.id_apply, smul_eq_mul] using
      rootScalarCylinder_smul scalar value

/-- The root scalar cylinder as a bounded real-linear map. -/
def rootScalarCylinderCLM :
    ℝ →L[ℝ] AnalyticTowerObject 0 :=
  rootScalarCylinderLinear.toContinuousLinearMap

/-- One scalar channel embedded in the completed legal hierarchy. -/
def scalarToCompletedHierarchy :
    ℝ →L[ℝ] AnalyticHilbertCompletion :=
  (cylinderToAnalyticHilbertCompletion 0).toContinuousLinearMap.comp
    rootScalarCylinderCLM

@[simp]
theorem scalarToCompletedHierarchy_apply
    (value : ℝ) :
    scalarToCompletedHierarchy value =
      cylinderToAnalyticHilbertCompletion 0
        (rootScalarCylinder value) :=
  rfl

/-- Root two-channel legal Hat representative of one native phase scalar. -/
def rootPhaseState (value : PhaseScalar) :
    FinitePhaseHierarchyState 0 :=
  finitePhaseMk
    (rootScalarCylinder (phaseRe value))
    (rootScalarCylinder (phaseIm value))

/--
The canonical finite representative at level `level`, obtained only by the
published PF-normalized legal hierarchy refinement.
-/
def phaseStateAtLevel
    (level : ℕ)
    (value : PhaseScalar) :
    FinitePhaseHierarchyState level :=
  finitePhaseMk
    (finiteNativeScaleOperator (Nat.zero_le level)
      (rootScalarCylinder (phaseRe value)))
    (finiteNativeScaleOperator (Nat.zero_le level)
      (rootScalarCylinder (phaseIm value)))

@[simp]
theorem phaseStateAtLevel_zero
    (value : PhaseScalar) :
    phaseStateAtLevel 0 value = rootPhaseState value := by
  apply PiLp.ext
  intro channel
  fin_cases channel <;>
    simp [phaseStateAtLevel, rootPhaseState,
      finiteNativeScaleOperator_refl]

/-- Channelwise PF refinement of a finite two-channel hierarchy state. -/
def finitePhaseRefine
    {source target : ℕ}
    (h : source ≤ target)
    (state : FinitePhaseHierarchyState source) :
    FinitePhaseHierarchyState target :=
  finitePhaseMk
    (finiteNativeScaleOperator h (finitePhaseRe state))
    (finiteNativeScaleOperator h (finitePhaseIm state))

/-- The canonical finite representatives are exactly projective. -/
theorem phaseStateAtLevel_refine
    {source target : ℕ}
    (h : source ≤ target)
    (value : PhaseScalar) :
    finitePhaseRefine h (phaseStateAtLevel source value) =
      phaseStateAtLevel target value := by
  apply PiLp.ext
  intro channel
  fin_cases channel
  · simp only [finitePhaseRefine, finitePhaseRe_mk,
      phaseStateAtLevel]
    exact LinearMap.congr_fun
      (finiteNativeScaleOperator_comp
        (Nat.zero_le source) h)
      (rootScalarCylinder (phaseRe value))
  · simp only [finitePhaseRefine, finitePhaseIm_mk,
      phaseStateAtLevel]
    exact LinearMap.congr_fun
      (finiteNativeScaleOperator_comp
        (Nat.zero_le source) h)
      (rootScalarCylinder (phaseIm value))

/-! ## The completed legal hierarchy state -/

/-- Channelwise embedding of a finite state into the PF Hilbert completion. -/
def finitePhaseToCompletion
    (level : ℕ)
    (state : FinitePhaseHierarchyState level) :
    CompletedPhaseHierarchyState :=
  completedPhaseMk
    (cylinderToAnalyticHilbertCompletion level
      (finitePhaseRe state))
    (cylinderToAnalyticHilbertCompletion level
      (finitePhaseIm state))

/-- Canonical completed legal Hat hierarchy representative of a phase value. -/
def phaseCompletedState
    (value : PhaseScalar) :
    CompletedPhaseHierarchyState :=
  finitePhaseToCompletion 0 (rootPhaseState value)

@[simp]
theorem phaseCompletedState_zero :
    phaseCompletedState 0 = 0 := by
  change
    completedPhaseMk
        (scalarToCompletedHierarchy 0)
        (scalarToCompletedHierarchy 0) =
      0
  apply PiLp.ext
  intro channel
  fin_cases channel <;>
    simp [completedPhaseMk]

/-- Real-coordinate projection is continuous in the faithful phase norm. -/
theorem continuous_phaseRe :
    Continuous phaseRe := by
  change
    Continuous
      (fun value : PhaseScalar =>
        (phaseIsometryEquivPair value).fst)
  exact
    (WithLp.continuous_fst 1 ℝ ℝ).comp
      phaseIsometryEquivPair.continuous

/-- Phase-coordinate projection is continuous in the faithful phase norm. -/
theorem continuous_phaseIm :
    Continuous phaseIm := by
  change
    Continuous
      (fun value : PhaseScalar =>
        (phaseIsometryEquivPair value).snd)
  exact
    (WithLp.continuous_snd 1 ℝ ℝ).comp
      phaseIsometryEquivPair.continuous

/-- The faithful phase embedding into completed legal Hat states is continuous. -/
theorem continuous_phaseCompletedState :
    Continuous phaseCompletedState := by
  rw [show
      phaseCompletedState =
        fun value =>
          completedPhaseMk
            (scalarToCompletedHierarchy (phaseRe value))
            (scalarToCompletedHierarchy (phaseIm value)) by
    funext value
    rfl]
  apply
    (PiLp.continuous_toLp
      (2 : ENNReal)
      (fun _ : Fin 2 => AnalyticHilbertCompletion)).comp
  apply continuous_pi
  intro channel
  fin_cases channel
  · exact scalarToCompletedHierarchy.continuous.comp
      continuous_phaseRe
  · exact scalarToCompletedHierarchy.continuous.comp
      continuous_phaseIm

/--
Every finite legal hierarchy representative gives exactly the same completed
state.
-/
theorem finitePhaseToCompletion_phaseStateAtLevel
    (level : ℕ)
    (value : PhaseScalar) :
    finitePhaseToCompletion level
        (phaseStateAtLevel level value) =
      phaseCompletedState value := by
  apply PiLp.ext
  intro channel
  fin_cases channel
  · simp only [finitePhaseToCompletion,
      phaseStateAtLevel,
      finitePhaseRe_mk, phaseCompletedState,
      rootPhaseState]
    exact
      cylinderToAnalyticHilbertCompletion_finiteNativeScaleOperator
        (Nat.zero_le level)
        (rootScalarCylinder (phaseRe value))
  · simp only [finitePhaseToCompletion,
      phaseStateAtLevel,
      finitePhaseIm_mk, phaseCompletedState,
      rootPhaseState]
    exact
      cylinderToAnalyticHilbertCompletion_finiteNativeScaleOperator
        (Nat.zero_le level)
        (rootScalarCylinder (phaseIm value))

/-- The finite-to-completion map is invariant under legal PF refinement. -/
theorem finitePhaseToCompletion_refine
    {source target : ℕ}
    (h : source ≤ target)
    (state : FinitePhaseHierarchyState source) :
    finitePhaseToCompletion target (finitePhaseRefine h state) =
      finitePhaseToCompletion source state := by
  apply PiLp.ext
  intro channel
  fin_cases channel
  · simp only [finitePhaseToCompletion,
      finitePhaseRefine,
      finitePhaseRe_mk]
    exact
      cylinderToAnalyticHilbertCompletion_finiteNativeScaleOperator
        h (finitePhaseRe state)
  · simp only [finitePhaseToCompletion,
      finitePhaseRefine,
      finitePhaseIm_mk]
    exact
      cylinderToAnalyticHilbertCompletion_finiteNativeScaleOperator
        h (finitePhaseIm state)

/-! ## Packaged inverse-limit state -/

/--
An exact completed legal two-channel Hat hierarchy state: one state at every
finite legal scale, exact PF refinement compatibility, and one common image
in the Hilbert completion.
-/
structure CompletedLegalPhaseHierarchy where
  finite :
    (level : ℕ) → FinitePhaseHierarchyState level
  refine :
    ∀ {source target : ℕ} (h : source ≤ target),
      finitePhaseRefine h (finite source) = finite target
  completed :
    CompletedPhaseHierarchyState
  realizes :
    ∀ level : ℕ,
      finitePhaseToCompletion level (finite level) = completed

/-- Every native phase value supplies an exact completed legal hierarchy. -/
def phaseLegalHierarchy
    (value : PhaseScalar) :
    CompletedLegalPhaseHierarchy where
  finite level := phaseStateAtLevel level value
  refine h := phaseStateAtLevel_refine h value
  completed := phaseCompletedState value
  realizes level :=
    finitePhaseToCompletion_phaseStateAtLevel level value

@[simp]
theorem phaseLegalHierarchy_finite
    (value : PhaseScalar)
    (level : ℕ) :
    (phaseLegalHierarchy value).finite level =
      phaseStateAtLevel level value :=
  rfl

@[simp]
theorem phaseLegalHierarchy_completed
    (value : PhaseScalar) :
    (phaseLegalHierarchy value).completed =
      phaseCompletedState value :=
  rfl

/-! ## Faithful evaluation -/

/-- The explicit stationary legal root patch used to read a root cylinder. -/
def rootReadPatch : hierarchySystem.LegalPatch 1 :=
  ⟨stationaryHPrefix 1, stationaryHPrefix_legal 1⟩

/--
Read the two scalar coordinates from a root legal hierarchy state.
This is an evaluator for the canonical image, not a decoder for arbitrary
completed states.
-/
def evaluateRootPhase
    (state : FinitePhaseHierarchyState 0) :
    PhaseScalar :=
  phaseMk
    ((finitePhaseRe state rootReadPatch).coeff.re)
    ((finitePhaseIm state rootReadPatch).coeff.re)

/-- Root evaluation recovers every native phase value exactly. -/
@[simp]
theorem evaluateRootPhase_rootPhaseState
    (value : PhaseScalar) :
    evaluateRootPhase (rootPhaseState value) = value := by
  rw [eq_phaseMk_coordinates value]
  rfl

/-- The completed legal hierarchy representation is faithful. -/
theorem phaseCompletedState_injective :
    Function.Injective phaseCompletedState := by
  intro left right heq
  have hreal := congrArg completedPhaseRe heq
  have himag := congrArg completedPhaseIm heq
  have hreal' :
      cylinderToAnalyticHilbertCompletion 0
          (rootScalarCylinder (phaseRe left)) =
        cylinderToAnalyticHilbertCompletion 0
          (rootScalarCylinder (phaseRe right)) := by
    simpa [phaseCompletedState, finitePhaseToCompletion,
      rootPhaseState] using hreal
  have himag' :
      cylinderToAnalyticHilbertCompletion 0
          (rootScalarCylinder (phaseIm left)) =
        cylinderToAnalyticHilbertCompletion 0
          (rootScalarCylinder (phaseIm right)) := by
    simpa [phaseCompletedState, finitePhaseToCompletion,
      rootPhaseState] using himag
  have hrootReal :=
    (cylinderToAnalyticHilbertCompletion 0).injective hreal'
  have hrootImag :=
    (cylinderToAnalyticHilbertCompletion 0).injective himag'
  have hre :
      phaseRe left = phaseRe right := by
    have h := congrArg
      (fun state : AnalyticTowerObject 0 =>
        (state rootReadPatch).coeff.re)
      hrootReal
    simpa [rootScalarCylinder, scalarHatCell] using h
  have him :
      phaseIm left = phaseIm right := by
    have h := congrArg
      (fun state : AnalyticTowerObject 0 =>
        (state rootReadPatch).coeff.re)
      hrootImag
    simpa [rootScalarCylinder, scalarHatCell] using h
  apply phaseToRaw.injective
  apply QuadraticAlgebra.ext
  · exact hre
  · exact him

/-! ## Exact root Fold and phase conjugation -/

/--
Pointwise phase multiplication on one finite two-channel legal cylinder.
The formula uses native Hat Fold in each channel.
-/
def finitePhaseFold
    {level : ℕ}
    (left right : FinitePhaseHierarchyState level) :
    FinitePhaseHierarchyState level :=
  finitePhaseMk
    (cylinderL2Fold (finitePhaseRe left) (finitePhaseRe right) -
      cylinderL2Fold (finitePhaseIm left) (finitePhaseIm right))
    (cylinderL2Fold (finitePhaseRe left) (finitePhaseIm right) +
      cylinderL2Fold (finitePhaseIm left) (finitePhaseRe right))

/-- Root legal representatives preserve native phase Fold exactly. -/
theorem rootPhaseState_mul
    (left right : PhaseScalar) :
    finitePhaseFold (rootPhaseState left) (rootPhaseState right) =
      rootPhaseState (left * right) := by
  apply PiLp.ext
  intro channel
  fin_cases channel
  · change
      cylinderL2Fold
            (rootScalarCylinder (phaseRe left))
            (rootScalarCylinder (phaseRe right)) -
          cylinderL2Fold
            (rootScalarCylinder (phaseIm left))
            (rootScalarCylinder (phaseIm right)) =
        rootScalarCylinder (phaseRe (left * right))
    rw [rootScalarCylinder_fold,
      rootScalarCylinder_fold]
    rw [← rootScalarCylinder_sub, phaseRe_mul]
  · change
      cylinderL2Fold
            (rootScalarCylinder (phaseRe left))
            (rootScalarCylinder (phaseIm right)) +
          cylinderL2Fold
            (rootScalarCylinder (phaseIm left))
            (rootScalarCylinder (phaseRe right)) =
        rootScalarCylinder (phaseIm (left * right))
    rw [rootScalarCylinder_fold,
      rootScalarCylinder_fold]
    rw [← rootScalarCylinder_add, phaseIm_mul]

/-- Channelwise phase conjugation at one finite hierarchy level. -/
def finitePhaseConj
    {level : ℕ}
    (state : FinitePhaseHierarchyState level) :
    FinitePhaseHierarchyState level :=
  finitePhaseMk
    (finitePhaseRe state)
    (-finitePhaseIm state)

/-- The canonical finite hierarchy state respects phase conjugation. -/
theorem phaseStateAtLevel_conj
    (level : ℕ)
    (value : PhaseScalar) :
    finitePhaseConj (phaseStateAtLevel level value) =
      phaseStateAtLevel level (phaseConjScalar value) := by
  rw [eq_phaseMk_coordinates value]
  apply PiLp.ext
  intro channel
  fin_cases channel <;>
    simp [finitePhaseConj, phaseStateAtLevel,
      phaseConjScalar, rootScalarCylinder_neg]

/-! ## The Euler hierarchy state on `σ > 1` -/

/-- Finite legal Hat hierarchy representative of the native Euler value. -/
def spectralEulerStateAtLevel
    (level : ℕ)
    (σ τ : ℝ) :
    FinitePhaseHierarchyState level :=
  phaseStateAtLevel level
    (spectralAllNaturalValue σ τ)

/-- Completed legal Hat hierarchy state of the native Euler value. -/
def completedSpectralEulerState
    (σ τ : ℝ) :
    CompletedPhaseHierarchyState :=
  phaseCompletedState
    (spectralAllNaturalValue σ τ)

/--
The Euler object packaged simultaneously at every finite legal Hat scale and
in the completed legal hierarchy carrier.
-/
def spectralEulerLegalHierarchy
    (σ τ : ℝ) :
    CompletedLegalPhaseHierarchy :=
  phaseLegalHierarchy
    (spectralAllNaturalValue σ τ)

@[simp]
theorem spectralEulerLegalHierarchy_finite
    (σ τ : ℝ)
    (level : ℕ) :
    (spectralEulerLegalHierarchy σ τ).finite level =
      spectralEulerStateAtLevel level σ τ :=
  rfl

@[simp]
theorem spectralEulerLegalHierarchy_completed
    (σ τ : ℝ) :
    (spectralEulerLegalHierarchy σ τ).completed =
      completedSpectralEulerState σ τ :=
  rfl

/-- Exact native Euler evaluation at the root legal Hat patch. -/
theorem evaluateRootPhase_spectralEulerState
    (σ τ : ℝ) :
    evaluateRootPhase
        (spectralEulerStateAtLevel 0 σ τ) =
      spectralAllNaturalValue σ τ := by
  simp [spectralEulerStateAtLevel]

/-- Every finite Euler hierarchy representative refines exactly. -/
theorem spectralEulerStateAtLevel_refine
    {source target : ℕ}
    (h : source ≤ target)
    (σ τ : ℝ) :
    finitePhaseRefine h
        (spectralEulerStateAtLevel source σ τ) =
      spectralEulerStateAtLevel target σ τ :=
  phaseStateAtLevel_refine h _

/-- Every finite Euler hierarchy representative realizes one completed state. -/
theorem finitePhaseToCompletion_spectralEulerState
    (level : ℕ)
    (σ τ : ℝ) :
    finitePhaseToCompletion level
        (spectralEulerStateAtLevel level σ τ) =
      completedSpectralEulerState σ τ :=
  finitePhaseToCompletion_phaseStateAtLevel level _

/-- The completed Euler hierarchy state is nonzero on `σ > 1`. -/
theorem completedSpectralEulerState_ne_zero
    {σ τ : ℝ}
    (hσ : 1 < σ) :
    completedSpectralEulerState σ τ ≠ 0 := by
  intro hzero
  apply
    (NativeSpectralEulerNonvanishing.spectralAllNaturalValue_ne_zero
      hσ)
  apply phaseCompletedState_injective
  simpa [completedSpectralEulerState] using hzero

/-- Phase reflection is represented by channel reflection at every level. -/
theorem spectralEulerState_neg_phase
    {σ τ : ℝ}
    (hσ : 1 < σ)
    (level : ℕ) :
    spectralEulerStateAtLevel level σ (-τ) =
      finitePhaseConj
        (spectralEulerStateAtLevel level σ τ) := by
  rw [spectralEulerStateAtLevel,
    spectralEulerStateAtLevel,
    spectralAllNaturalValue_neg_phase hσ]
  exact (phaseStateAtLevel_conj level _).symm

/-! ## Convergence of finite Euler products in the legal hierarchy carrier -/

/-- Finite Euler product cutoff as a completed legal hierarchy state. -/
def completedFiniteEulerStateBelow
    (cutoff : ℕ)
    (σ τ : ℝ) :
    CompletedPhaseHierarchyState :=
  phaseCompletedState
    (spectralFiniteEulerProductBelow cutoff σ τ)

/--
Finite Euler products converge to the completed legal hierarchy state
throughout the unconditional native half-plane.
-/
theorem completedFiniteEulerStateBelow_tendsto
    {σ τ : ℝ}
    (hσ : 1 < σ) :
    Tendsto
      (fun cutoff : ℕ =>
        completedFiniteEulerStateBelow cutoff σ τ)
      atTop
      (𝓝 (completedSpectralEulerState σ τ)) := by
  have hphase :=
    spectralFiniteEulerProductBelow_tendsto
      (τ := τ) hσ
  exact
    (continuous_phaseCompletedState.tendsto _).comp hphase

/-! ## Exact remaining boundary -/

/--
The current PF-normalized legal hierarchy completion has no Fold
agreeing with pointwise finite-cylinder Fold at every level.
-/
theorem no_ambient_pointwise_hierarchy_fold :
    ¬ Nonempty HilbertFoldRealization :=
  NativeHilbertFoldObstruction.no_hilbertFoldRealization

/--
Summary package: on `σ > 1` the Euler value has a faithful, nonzero, exact
projective family of finite legal Hat representatives and one completed
state.  Continuation beyond this domain and any `Xi` identification remain
separate theorems.
-/
theorem nativeEulerLegalHierarchyState_exists
    {σ τ : ℝ}
    (hσ : 1 < σ) :
    evaluateRootPhase
        (spectralEulerStateAtLevel 0 σ τ) =
          spectralAllNaturalValue σ τ ∧
      (∀ {source target : ℕ}
        (h : source ≤ target),
        finitePhaseRefine h
            (spectralEulerStateAtLevel source σ τ) =
          spectralEulerStateAtLevel target σ τ) ∧
      completedSpectralEulerState σ τ ≠ 0 := by
  exact
    ⟨evaluateRootPhase_spectralEulerState σ τ,
      fun h =>
        spectralEulerStateAtLevel_refine h σ τ,
      completedSpectralEulerState_ne_zero hσ⟩

end

end NativeEulerLegalHierarchyState
end AnalyticEEP
end HatHull
end EEPRH
