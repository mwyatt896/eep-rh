import EEPRH.HatHull.CAPAncestryInternalPhase

/-!
# The one-step CAP ancestry phase cocycle

`CAPAncestryAddress` records a pointed tile inside successively larger
supertile parents.  Dropping its first letter is therefore the basic
one-chart transition in the outward direction.

This file proves:

* the dropped ancestry is legal;
* the ancestry shift is continuous;
* absolute orientations after the shift differ by one fixed sixfold
  rotation;
* multiplication by `ξ` becomes clockwise sixty-degree rotation under the
  published star embedding; and
* the canonical ancestry phase obeys an exact contracting affine cocycle.

For an ancestry `a`, write `S a` for its shift and let `θ₁` be the orientation
of its first parent.  The final identity is

`phase(a) = digit₀(a) + η₋ · R⋆(θ₁)(phase(S a))`.

This is the exact transition law needed before testing phase compatibility on
concrete chart seams.  It does not construct every seam, prove
recognizability, construct a physical hull, or identify a model-set window.
-/

namespace EEPRH
namespace HatHull
namespace CAPAncestryPhaseCocycle

open scoped BigOperators Topology
open CAPReturnFourierModule
open CAPMinkowskiTorus
open CAPCutAndProjectDensity
open CAPSourceDisplacementTable
open CAPHierarchyDigits
open CAPInternalHierarchyPhase
open CAPAncestryTransversal
open CAPAncestryInternalPhase
open AnalyticEEP
open AnalyticEEP.NativeHatFrequencyModule

noncomputable section

/-! ## The outward ancestry shift -/

/-- Drop the first child-in-parent occurrence from an outward ancestry. -/
def ancestryShift
    (address : CAPAncestryAddress) :
    CAPAncestryAddress :=
  ⟨fun depth => address.1 (depth + 1),
    by
      intro depth
      exact address.2 (depth + 1)⟩

/-- The shifted sequence satisfies the outward ancestry typing rule. -/
theorem ancestryShift_legal
    (address : CAPAncestryAddress)
    (depth : ℕ) :
    ((ancestryShift address).1 depth).parentType =
      ((ancestryShift address).1
        (depth + 1)).childType :=
  address.2 (depth + 1)

@[simp] theorem ancestryLetter_shift
    (address : CAPAncestryAddress)
    (depth : ℕ) :
    ancestryLetter (ancestryShift address) depth =
      ancestryLetter address (depth + 1) :=
  rfl

/-- Dropping one occurrence is continuous in the finite-cylinder topology. -/
theorem continuous_ancestryShift :
    Continuous ancestryShift := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro depth
  exact
    (continuous_apply (depth + 1)).comp
      continuous_subtype_val

@[simp] theorem ancestryShift_stationaryHAncestry :
    ancestryShift stationaryHAncestry =
      stationaryHAncestry := by
  apply Subtype.ext
  funext depth
  rfl

/-! ## Orientation transport across the chart transition -/

theorem addOrientation_zero_right
    (orientation : Fin 6) :
    addOrientation orientation 0 = orientation := by
  apply Fin.ext
  simp [addOrientation]

/--
Subtracting the next relative orientation commutes with a fixed rotation on
the left in the cyclic sixfold orientation group.
-/
theorem subtract_addOrientation_left
    (left right relative : Fin 6) :
    subtractAncestryOrientation
        (addOrientation left right) relative =
      addOrientation left
        (subtractAncestryOrientation right relative) := by
  apply Fin.ext
  simp [subtractAncestryOrientation, addOrientation]
  omega

/--
After dropping the first occurrence, every old absolute orientation is the
new normalized orientation followed by the fixed orientation of the first
parent.
-/
theorem ancestryTileOrientation_shift
    (address : CAPAncestryAddress) :
    ∀ depth : ℕ,
      ancestryTileOrientation address (depth + 1) =
        addOrientation
          (ancestryParentOrientation address 0)
          (ancestryTileOrientation
            (ancestryShift address) depth) := by
  intro depth
  induction depth with
  | zero =>
      simp [ancestryParentOrientation,
        addOrientation_zero_right]
  | succ depth inductionHypothesis =>
      change
        subtractAncestryOrientation
            (ancestryTileOrientation address
              (depth + 1))
            (hierarchyDigit
              (ancestryLetter address
                (depth + 1))).childOrientation =
          addOrientation
            (ancestryParentOrientation address 0)
            (subtractAncestryOrientation
              (ancestryTileOrientation
                (ancestryShift address) depth)
              (hierarchyDigit
                (ancestryLetter
                  (ancestryShift address)
                  depth)).childOrientation)
      rw [inductionHypothesis,
        ancestryLetter_shift]
      exact
        subtract_addOrientation_left _ _ _

theorem ancestryParentOrientation_shift
    (address : CAPAncestryAddress)
    (depth : ℕ) :
    ancestryParentOrientation address (depth + 1) =
      addOrientation
        (ancestryParentOrientation address 0)
        (ancestryParentOrientation
          (ancestryShift address) depth) := by
  simpa [ancestryParentOrientation] using
    ancestryTileOrientation_shift address (depth + 1)

/-- Sixfold orientation addition is multiplication of the corresponding
powers of the exact CAP root `ξ`. -/
theorem capXi_pow_addOrientation
    (left right : Fin 6) :
    capXi ^ (addOrientation left right).1 =
      capXi ^ left.1 * capXi ^ right.1 := by
  change
    capXi ^ ((left.1 + right.1) % 6) =
      capXi ^ left.1 * capXi ^ right.1
  have hSix : capXi ^ 6 = 1 :=
    AP.xi_six
  rw [← pow_eq_pow_mod
      (left.1 + right.1) hSix,
    pow_add]

/-- Exact coefficient form of the shifted-digit rotation law. -/
theorem orientedAncestryDigitCoefficient_shift
    (address : CAPAncestryAddress)
    (depth : ℕ) :
    orientedAncestryDigitCoefficient
        address (depth + 1) =
      capXi ^
          (ancestryParentOrientation address 0).1 *
        orientedAncestryDigitCoefficient
          (ancestryShift address) depth := by
  rw [orientedAncestryDigitCoefficient,
    orientedAncestryDigitCoefficient,
    ancestryParentOrientation_shift,
    ancestryLetter_shift,
    capXi_pow_addOrientation]
  ring

/-! ## The star rotation -/

/--
Clockwise sixty-degree rotation in the published internal/star plane.

The sign is opposite to physical rotation because the star embedding sends
`ξ` to `ξ⁵`.
-/
def internalStarRotate60
    (point : CAPProjectionPlane) :
    CAPProjectionPlane :=
  ((1 / 2 : ℝ) * point.1 +
      (Real.sqrt 3 / 2) * point.2,
    -(Real.sqrt 3 / 2) * point.1 +
      (1 / 2 : ℝ) * point.2)

theorem continuous_internalStarRotate60 :
    Continuous internalStarRotate60 := by
  change
    Continuous
      (fun point : CAPProjectionPlane =>
        ((1 / 2 : ℝ) * point.1 +
            (Real.sqrt 3 / 2) * point.2,
          -(Real.sqrt 3 / 2) * point.1 +
            (1 / 2 : ℝ) * point.2))
  fun_prop

theorem internalStarRotate60_add
    (left right : CAPProjectionPlane) :
    internalStarRotate60 (left + right) =
      internalStarRotate60 left +
        internalStarRotate60 right := by
  apply Prod.ext <;>
    simp [internalStarRotate60] <;>
    ring

theorem internalStarRotate60_smul
    (scalar : ℝ)
    (point : CAPProjectionPlane) :
    internalStarRotate60 (scalar • point) =
      scalar • internalStarRotate60 point := by
  apply Prod.ext <;>
    simp [internalStarRotate60] <;>
    ring

/-- Repeated internal/star sixty-degree rotation. -/
def internalStarRotateBy
    (orientation : ℕ)
    (point : CAPProjectionPlane) :
    CAPProjectionPlane :=
  (internalStarRotate60^[orientation]) point

theorem continuous_internalStarRotateBy
    (orientation : ℕ) :
    Continuous (internalStarRotateBy orientation) :=
  continuous_internalStarRotate60.iterate
    orientation

theorem internalStarRotateBy_succ
    (orientation : ℕ)
    (point : CAPProjectionPlane) :
    internalStarRotateBy (orientation + 1) point =
      internalStarRotate60
        (internalStarRotateBy orientation point) :=
  Function.iterate_succ_apply'
    internalStarRotate60 orientation point

theorem internalStarRotateBy_add
    (orientation : ℕ)
    (left right : CAPProjectionPlane) :
    internalStarRotateBy orientation (left + right) =
      internalStarRotateBy orientation left +
        internalStarRotateBy orientation right := by
  induction orientation with
  | zero =>
      rfl
  | succ orientation inductionHypothesis =>
      rw [internalStarRotateBy_succ,
        internalStarRotateBy_succ,
        internalStarRotateBy_succ,
        inductionHypothesis,
        internalStarRotate60_add]

theorem internalStarRotateBy_smul
    (orientation : ℕ)
    (scalar : ℝ)
    (point : CAPProjectionPlane) :
    internalStarRotateBy orientation (scalar • point) =
      scalar • internalStarRotateBy orientation point := by
  induction orientation with
  | zero =>
      rfl
  | succ orientation inductionHypothesis =>
      rw [internalStarRotateBy_succ,
        internalStarRotateBy_succ,
        inductionHypothesis,
        internalStarRotate60_smul]

theorem internalStarRotateBy_zero
    (orientation : ℕ) :
    internalStarRotateBy orientation
        (0 : CAPProjectionPlane) =
      0 := by
  induction orientation with
  | zero =>
      rfl
  | succ orientation inductionHypothesis =>
      rw [internalStarRotateBy_succ,
        inductionHypothesis]
      apply Prod.ext <;>
        simp [internalStarRotate60]

/-- The star rotations form an additive continuous family. -/
def internalStarRotateAddHom
    (orientation : ℕ) :
    CAPProjectionPlane →+
      CAPProjectionPlane where
  toFun := internalStarRotateBy orientation
  map_zero' := internalStarRotateBy_zero orientation
  map_add' := internalStarRotateBy_add orientation

theorem continuous_internalStarRotateAddHom
    (orientation : ℕ) :
    Continuous
      (internalStarRotateAddHom orientation) :=
  continuous_internalStarRotateBy orientation

/-- The finite sixfold star action used by ancestry orientations. -/
def internalStarRotation
    (orientation : Fin 6)
    (point : CAPProjectionPlane) :
    CAPProjectionPlane :=
  internalStarRotateBy orientation.1 point

theorem continuous_internalStarRotation
    (orientation : Fin 6) :
    Continuous (internalStarRotation orientation) :=
  continuous_internalStarRotateBy orientation.1

/-- Six star rotations return every internal-plane point to itself. -/
theorem internalStarRotateBy_six
    (point : CAPProjectionPlane) :
    internalStarRotateBy 6 point = point := by
  rcases point with ⟨x, y⟩
  have hsqrt : Real.sqrt 3 ^ 2 = 3 := by
    norm_num
  have hsqrt3 :
      Real.sqrt 3 ^ 3 =
        3 * Real.sqrt 3 := by
    calc
      Real.sqrt 3 ^ 3 =
          Real.sqrt 3 ^ 2 * Real.sqrt 3 := by
        ring
      _ = 3 * Real.sqrt 3 := by
        rw [hsqrt]
  have hsqrt4 :
      Real.sqrt 3 ^ 4 = 9 := by
    calc
      Real.sqrt 3 ^ 4 =
          (Real.sqrt 3 ^ 2) ^ 2 := by
        ring
      _ = 9 := by
        rw [hsqrt]
        norm_num
  have hsqrt5 :
      Real.sqrt 3 ^ 5 =
        9 * Real.sqrt 3 := by
    calc
      Real.sqrt 3 ^ 5 =
          Real.sqrt 3 ^ 4 * Real.sqrt 3 := by
        ring
      _ = 9 * Real.sqrt 3 := by
        rw [hsqrt4]
  have hsqrt6 :
      Real.sqrt 3 ^ 6 = 27 := by
    calc
      Real.sqrt 3 ^ 6 =
          (Real.sqrt 3 ^ 2) ^ 3 := by
        ring
      _ = 27 := by
        rw [hsqrt]
        norm_num
  apply Prod.ext <;>
    simp [internalStarRotateBy,
      internalStarRotate60,
      Function.iterate_succ_apply'] <;>
    ring_nf <;>
    rw [hsqrt, hsqrt3, hsqrt4,
      hsqrt5, hsqrt6] <;>
    ring

/-! ## The exact star-image transition law -/

/-- One multiplication by `ξ` is one clockwise star rotation. -/
theorem capInternalProjection_capXi_mul
    (coefficient : CAPCoeff) :
    capInternalProjection
        (capXi * coefficient) =
      internalStarRotate60
        (capInternalProjection coefficient) := by
  rcases coefficient with
    ⟨⟨a, b⟩, ⟨c, d⟩⟩
  have hsqrt : Real.sqrt 3 ^ 2 = 3 := by
    norm_num
  apply Prod.ext
  · simp [capInternalProjection,
      internalMinkowskiProjection,
      capMinkowskiEmbedding,
      internalRealEmbedding,
      internalImagEmbedding,
      capRealFrequency, capXiFrequency,
      contractingCoordinate, capXi,
      internalStarRotate60, AP.xi]
    ring_nf
    rw [hsqrt]
    ring
  · simp [capInternalProjection,
      internalMinkowskiProjection,
      capMinkowskiEmbedding,
      internalRealEmbedding,
      internalImagEmbedding,
      capRealFrequency, capXiFrequency,
      contractingCoordinate, capXi,
      internalStarRotate60, AP.xi]
    ring

theorem capInternalProjection_capXi_pow_mul
    (orientation : ℕ)
    (coefficient : CAPCoeff) :
    capInternalProjection
        (capXi ^ orientation * coefficient) =
      internalStarRotateBy orientation
        (capInternalProjection coefficient) := by
  induction orientation with
  | zero =>
      simp [internalStarRotateBy]
  | succ orientation inductionHypothesis =>
      rw [show
        capXi ^ (orientation + 1) * coefficient =
          capXi *
            (capXi ^ orientation * coefficient) by
              rw [pow_succ]
              ring]
      rw [capInternalProjection_capXi_mul,
        inductionHypothesis]
      exact
        (Function.iterate_succ_apply'
          internalStarRotate60 orientation
          (capInternalProjection coefficient)).symm

/-- Exact internal-plane form of the shifted ancestry digit. -/
theorem ancestryInternalDigit_shift
    (address : CAPAncestryAddress)
    (depth : ℕ) :
    ancestryInternalDigit address (depth + 1) =
      internalStarRotation
        (ancestryParentOrientation address 0)
        (ancestryInternalDigit
          (ancestryShift address) depth) := by
  rw [ancestryInternalDigit,
    ancestryInternalDigit,
    internalOrientedDigit,
    internalOrientedDigit,
    ← orientedAncestryDigitCoefficient,
    ← orientedAncestryDigitCoefficient,
    orientedAncestryDigitCoefficient_shift,
    capInternalProjection_capXi_pow_mul]
  rfl

/-- Every positive-depth phase term is a contracted, star-rotated term of the
shifted ancestry. -/
theorem ancestryPhaseTerm_shift
    (address : CAPAncestryAddress)
    (depth : ℕ) :
    ancestryPhaseTerm (depth + 1) address =
      etaConjReal •
        internalStarRotation
          (ancestryParentOrientation address 0)
          (ancestryPhaseTerm depth
            (ancestryShift address)) := by
  rw [ancestryPhaseTerm,
    ancestryPhaseTerm,
    ancestryInternalDigit_shift,
    pow_succ']
  simp only [internalStarRotation]
  rw [internalStarRotateBy_smul,
    smul_smul]

/-! ## The infinite affine cocycle -/

theorem hasSum_rotatedAncestryPhase
    (address : CAPAncestryAddress)
    (orientation : ℕ) :
    HasSum
      (fun depth =>
        internalStarRotateBy orientation
          (ancestryPhaseTerm depth address))
      (internalStarRotateBy orientation
        (ancestryInternalPhase address)) := by
  simpa [internalStarRotateAddHom,
    Function.comp_def] using
    (hasSum_ancestryInternalPhase address).map
      (internalStarRotateAddHom orientation)
      (continuous_internalStarRotateAddHom
        orientation)

/-- The positive-depth tail of one chart is the contracted rotated phase of
the shifted chart. -/
theorem hasSum_shiftedAncestryTail
    (address : CAPAncestryAddress) :
    HasSum
      (fun depth =>
        ancestryPhaseTerm (depth + 1) address)
      (etaConjReal •
        internalStarRotation
          (ancestryParentOrientation address 0)
          (ancestryInternalPhase
            (ancestryShift address))) := by
  have hrotated :=
    hasSum_rotatedAncestryPhase
      (ancestryShift address)
      (ancestryParentOrientation address 0).1
  have hscaled :=
    hrotated.const_smul etaConjReal
  convert hscaled using 1
  · funext depth
    exact ancestryPhaseTerm_shift address depth
  · rfl

/--
The exact one-step outward-ancestry star-phase cocycle.

The first digit is the affine translation, `η₋` is the contracting
inflation conjugate, and the finite star rotation corrects the normalization
of the shifted chart's level-zero orientation.
-/
theorem ancestryInternalPhase_shift_cocycle
    (address : CAPAncestryAddress) :
    ancestryInternalPhase address =
      ancestryInternalDigit address 0 +
        etaConjReal •
          internalStarRotation
            (ancestryParentOrientation address 0)
            (ancestryInternalPhase
              (ancestryShift address)) := by
  let tail :=
    etaConjReal •
      internalStarRotation
        (ancestryParentOrientation address 0)
        (ancestryInternalPhase
          (ancestryShift address))
  have htail :
      HasSum
        (fun depth =>
          ancestryPhaseTerm (depth + 1) address)
        tail :=
    hasSum_shiftedAncestryTail address
  have hreconstructed :
      HasSum
        (fun depth =>
          ancestryPhaseTerm depth address)
        (tail +
          ∑ index ∈ Finset.range 1,
            ancestryPhaseTerm index address) :=
    (hasSum_nat_add_iff 1).mp htail
  have hequality :=
    (hasSum_ancestryInternalPhase address).unique
      hreconstructed
  have hfirst :
      ancestryInternalPhase address =
        tail + ancestryInternalDigit address 0 := by
    simpa [ancestryPhaseTerm] using
      hequality
  calc
    ancestryInternalPhase address =
        tail + ancestryInternalDigit address 0 :=
      hfirst
    _ =
        ancestryInternalDigit address 0 + tail :=
      add_comm _ _

/-- Name the affine reconstruction furnished by the shifted chart. -/
def ancestryPhaseTransition
    (address : CAPAncestryAddress) :
    CAPProjectionPlane :=
  ancestryInternalDigit address 0 +
    etaConjReal •
      internalStarRotation
        (ancestryParentOrientation address 0)
        (ancestryInternalPhase
          (ancestryShift address))

theorem ancestryPhaseTransition_eq
    (address : CAPAncestryAddress) :
    ancestryPhaseTransition address =
      ancestryInternalPhase address :=
  (ancestryInternalPhase_shift_cocycle
    address).symm

/--
The complete affine chart-transition expression is continuous.  This is a
consequence of the exact cocycle and the independently proved continuity of
the canonical ancestry phase, not an extra regularity premise.
-/
theorem continuous_ancestryPhaseTransition :
    Continuous ancestryPhaseTransition := by
  have hfunctions :
      ancestryPhaseTransition =
        ancestryInternalPhase := by
    funext address
    exact ancestryPhaseTransition_eq address
  rw [hfunctions]
  exact continuous_ancestryInternalPhase

/-!
The cocycle above authenticates one chart transition.  A concrete proof of
`CAPPhysicalHullScaffold.CAPQuotientOriginChart.PhaseConstantOnFibres`
still requires the full geometric seam relation and a proof that it is
generated by transitions of this kind.
-/

end

end CAPAncestryPhaseCocycle
end HatHull
end EEPRH
