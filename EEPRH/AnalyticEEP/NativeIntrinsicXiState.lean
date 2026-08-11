import EEPRH.AnalyticEEP.NativeAnalyticEEPPoint

/-!
# The intrinsic completed-Xi state and its zero fibre

The completed native Xi construction has three canonical readouts:

* its phase coordinate `nativeXiEEP σ τ`;
* its completed legal Hat hierarchy `nativeXiEEPLegalHierarchy σ τ`; and
* its paired Mellin Hat mode `pairedMellinHatMode σ τ`.

This file packages those readouts without introducing a constructor from an
arbitrary phase scalar, analytic function, legal hierarchy, or Hilbert state.
For each spectral parameter `(σ, τ)` there are exactly two typed sources:

* the canonical zero source; and
* the canonical completed-Xi source.

All analytic and geometric data are derived from that source.  Consequently
the phase coordinate is only one projection of the full state.  At a native
Xi zero, the completed-Xi source and the zero source have the same phase
coordinate, while the paired Mellin mode of the completed-Xi source is
nonzero.  This gives a precise, non-circular zero-fibre noncollapse theorem.

No energy inequality, passivity law, zero-location statement, or Riemann-
hypothesis conclusion is asserted here.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeIntrinsicXiState

open scoped Classical RealInnerProductSpace
open NativeSpectralEulerHalfPlane
open NativeEulerLegalHierarchyState
open NativeCompletedXiEEP
open NativeSpectralHatCoupling
open NativeXiMellinEnergy
open NativeAnalyticEEP.NativeAnalyticEEPPoint

noncomputable section

/-! ## The typed two-source carrier -/

/--
The two intrinsic sources available at one spectral parameter.

Unlike `PhaseScalar`, this type has no constructor carrying arbitrary
coordinates.  Unlike `CompletedLegalPhaseHierarchy`, it has no constructor
carrying arbitrary finite or completed states.  Its projections below are
therefore fixed by the source tag.
-/
inductive IntrinsicXiState (σ τ : ℝ) : Type
  | zero
  | completedXi
  deriving DecidableEq

/-- The canonical full zero state at `(σ, τ)`. -/
def zeroState (σ τ : ℝ) : IntrinsicXiState σ τ :=
  .zero

/-- The canonical completed native-Xi state at `(σ, τ)`. -/
def xiState (σ τ : ℝ) : IntrinsicXiState σ τ :=
  .completedXi

/-! ## Canonically derived readouts -/

/-- Phase-coordinate readout.  It is a projection, not the full state. -/
def coordinate
    {σ τ : ℝ} :
    IntrinsicXiState σ τ → PhaseScalar
  | .zero => 0
  | .completedXi => (point σ τ).coordinate

/-- Exact completed legal Hat hierarchy derived from the typed source. -/
def legalHierarchy
    {σ τ : ℝ} :
    IntrinsicXiState σ τ → CompletedLegalPhaseHierarchy
  | .zero => phaseLegalHierarchy 0
  | .completedXi => (point σ τ).legalHierarchy

/-- Canonical paired Mellin mode derived from the typed source. -/
def mellinMode
    {σ τ : ℝ} :
    IntrinsicXiState σ τ → SpectralHatHilbert
  | .zero => 0
  | .completedXi => (point σ τ).mellinMode

/-- The joint coordinate-and-mode readout of a full intrinsic state. -/
def fullReadout
    {σ τ : ℝ}
    (state : IntrinsicXiState σ τ) :
    PhaseScalar × SpectralHatHilbert :=
  (coordinate state, mellinMode state)

@[simp]
theorem coordinate_zeroState
    (σ τ : ℝ) :
    coordinate (zeroState σ τ) = 0 :=
  rfl

@[simp]
theorem coordinate_xiState
    (σ τ : ℝ) :
    coordinate (xiState σ τ) = nativeXiEEP σ τ :=
  rfl

@[simp]
theorem legalHierarchy_zeroState
    (σ τ : ℝ) :
    legalHierarchy (zeroState σ τ) = phaseLegalHierarchy 0 :=
  rfl

@[simp]
theorem legalHierarchy_xiState
    (σ τ : ℝ) :
    legalHierarchy (xiState σ τ) = nativeXiEEPLegalHierarchy σ τ :=
  rfl

@[simp]
theorem mellinMode_zeroState
    (σ τ : ℝ) :
    mellinMode (zeroState σ τ) = 0 :=
  rfl

@[simp]
theorem mellinMode_xiState
    (σ τ : ℝ) :
    mellinMode (xiState σ τ) = pairedMellinHatMode σ τ :=
  rfl

/--
The root legal Hat representative evaluates to the coordinate projection for
both intrinsic sources.
-/
theorem evaluateRootPhase_legalHierarchy
    {σ τ : ℝ}
    (state : IntrinsicXiState σ τ) :
    evaluateRootPhase ((legalHierarchy state).finite 0) =
      coordinate state := by
  cases state <;>
    simp [legalHierarchy, coordinate, nativeXiEEPLegalHierarchy]

/--
The completed component of the derived hierarchy is the canonical completed
representation of the coordinate projection.
-/
theorem legalHierarchy_completed
    {σ τ : ℝ}
    (state : IntrinsicXiState σ τ) :
    (legalHierarchy state).completed =
      phaseCompletedState (coordinate state) := by
  cases state <;>
    rfl

/-! ## Full-state extensionality -/

/--
The coordinate and Mellin-mode projections together determine the typed full
state.  The nontrivial mixed case uses the already proved fact that a native
Xi zero has a nonzero paired Mellin mode.
-/
@[ext]
theorem ext
    {σ τ : ℝ}
    {left right : IntrinsicXiState σ τ}
    (hcoordinate : coordinate left = coordinate right)
    (hmode : mellinMode left = mellinMode right) :
    left = right := by
  cases left <;> cases right
  · rfl
  · have hXi : nativeXiEEP σ τ = 0 := by
      simpa [coordinate] using hcoordinate.symm
    have hmodeNonzero : pairedMellinHatMode σ τ ≠ 0 :=
      pairedMellinHatMode_ne_zero_of_nativeXiEEP_eq_zero hXi
    exfalso
    apply hmodeNonzero
    simpa [mellinMode] using hmode.symm
  · have hXi : nativeXiEEP σ τ = 0 := by
      simpa [coordinate] using hcoordinate
    have hmodeNonzero : pairedMellinHatMode σ τ ≠ 0 :=
      pairedMellinHatMode_ne_zero_of_nativeXiEEP_eq_zero hXi
    exfalso
    apply hmodeNonzero
    simpa [mellinMode] using hmode
  · rfl

/-- The joint full readout is faithful. -/
theorem fullReadout_injective
    (σ τ : ℝ) :
    Function.Injective
      (fullReadout : IntrinsicXiState σ τ →
        PhaseScalar × SpectralHatHilbert) := by
  intro left right hreadout
  apply ext
  · exact congrArg Prod.fst hreadout
  · exact congrArg Prod.snd hreadout

/-! ## Typed-source and Fold boundary -/

/--
The public intrinsic source scope is exhaustive: there is no hidden third
constructor carrying an arbitrary analytic function, coordinate, hierarchy,
or mode.
-/
theorem source_scope
    {σ τ : ℝ}
    (state : IntrinsicXiState σ τ) :
    state = zeroState σ τ ∨ state = xiState σ τ := by
  cases state
  · exact Or.inl rfl
  · exact Or.inr rfl

/--
The Fold interface exported by this minimal two-source carrier is deliberately
partial.  It records only the universally valid zero-absorption cases.  In
particular, it does not turn the old total `PhaseScalar` serializer into a
purported intrinsic `Xi × Xi` closure operation.
-/
inductive TypedFold
    {σ τ : ℝ} :
    IntrinsicXiState σ τ →
      IntrinsicXiState σ τ →
      IntrinsicXiState σ τ → Prop
  | zero_left (right : IntrinsicXiState σ τ) :
      TypedFold (zeroState σ τ) right (zeroState σ τ)
  | zero_right (left : IntrinsicXiState σ τ) :
      TypedFold left (zeroState σ τ) (zeroState σ τ)

/-- Every admitted typed Fold has the expected phase-coordinate product. -/
theorem TypedFold.coordinate_mul
    {σ τ : ℝ}
    {left right output : IntrinsicXiState σ τ}
    (hfold : TypedFold left right output) :
    coordinate output = coordinate left * coordinate right := by
  cases hfold <;> simp [coordinate, zeroState]

/--
There is no completed-Xi-by-completed-Xi Fold in the minimal source scope.
Such a result requires a separately constructed intrinsic source, rather than
an arbitrary phase-coordinate lift.
-/
theorem no_completedXi_completedXi_typedFold
    (σ τ : ℝ) :
    ¬ ∃ output : IntrinsicXiState σ τ,
      TypedFold (xiState σ τ) (xiState σ τ) output := by
  rintro ⟨output, hfold⟩
  cases hfold

/-! ## The noncollapsed zero fibre -/

/-- At a native Xi zero, the intrinsic Xi mode remains nonzero. -/
theorem xiState_mellinMode_ne_zero
    {σ τ : ℝ}
    (hXi : nativeXiEEP σ τ = 0) :
    mellinMode (xiState σ τ) ≠ 0 := by
  simpa using
    pairedMellinHatMode_ne_zero_of_nativeXiEEP_eq_zero hXi

/--
Explicit zero-fibre pair: at a native Xi zero the Xi source and the zero
source have the same coordinate, but different mode readouts and different
full states.
-/
theorem zero_fibre_nontrivial
    {σ τ : ℝ}
    (hXi : nativeXiEEP σ τ = 0) :
    coordinate (xiState σ τ) = coordinate (zeroState σ τ) ∧
      mellinMode (xiState σ τ) ≠ mellinMode (zeroState σ τ) ∧
      xiState σ τ ≠ zeroState σ τ := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using hXi
  · simpa using xiState_mellinMode_ne_zero hXi
  · simp [xiState, zeroState]

/--
The coordinate projection is not injective whenever the native Xi coordinate
vanishes.  This is conditional on an actual native Xi zero; the file does not
assert that such a parameter exists.
-/
theorem coordinate_not_injective_of_nativeXiEEP_eq_zero
    {σ τ : ℝ}
    (hXi : nativeXiEEP σ τ = 0) :
    ¬ Function.Injective
      (coordinate : IntrinsicXiState σ τ → PhaseScalar) := by
  intro hinjective
  have hstates : xiState σ τ = zeroState σ τ :=
    hinjective (by simpa using hXi)
  cases hstates

/--
Equivalent non-faithfulness statement with the explicit colliding pair
exposed to downstream users.
-/
theorem coordinate_has_distinct_equal_fibre_of_nativeXiEEP_eq_zero
    {σ τ : ℝ}
    (hXi : nativeXiEEP σ τ = 0) :
    ∃ left right : IntrinsicXiState σ τ,
      left ≠ right ∧ coordinate left = coordinate right := by
  exact
    ⟨xiState σ τ, zeroState σ τ,
      (zero_fibre_nontrivial hXi).2.2,
      (zero_fibre_nontrivial hXi).1⟩

end

end NativeIntrinsicXiState
end AnalyticEEP
end HatHull
end EEPRH
