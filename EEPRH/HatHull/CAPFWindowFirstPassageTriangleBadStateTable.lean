import EEPRH.HatHull.CAPFWindowFirstPassageCarryTable
import EEPRH.HatHull.CAPFWindowTriangleUpperBound
import EEPRH.HatHull.CAPInternalHierarchyPhase
import Std.Data.HashSet.Lemmas

/-!
# Exact reverse bad-state table for native triangle separation

This module is the executable half of the native three-normal terminal
certificate.  It deliberately separates two trust layers.

* All comparisons with the contracting quadratic unit are reduced to the
  rational enclosure `3/8 < eta_- < 2/5` and proved symbolically sound.
* Only saturation of a finite hash-set and exclusion of the finitely many
  unequal first-edge states are discharged by native evaluation.

The state table is not a depth cutoff.  A fixed-point computation proves
closure under every reverse legal occurrence transition, and the surrounding
induction upgrades that finite fact to all substitution depths.
-/

namespace EEPRH.HatHull.CAPFWindowFirstPassageTriangleBadStateTable

open MetaTile
open CAPReturnFourierModule
open CAPMinkowskiTorus
open CAPCutAndProjectDensity
open CAPInternalWindowIFS
open CAPWindowContactScaffold
open CAPFWindowFirstReturn
open CAPFWindowTriangleUpperBound
open CAPFWindowFirstPassageTerminalPacking
open CAPFWindowFirstPassageCarryCertificate
open CAPFWindowFirstPassageCarryTable
open CAPFWindowJointCarryEnergyBound
open CAPFWindowCollisionCarryBounds
open AnalyticEEP.NativeHatFrequencyModule

noncomputable section

set_option maxHeartbeats 2000000

/-! ## Integer coordinates for the three triangle supports -/

/-- An exact element `a + b eta_-`, retained as an integer pair. -/
abbrev EtaPair := ℤ × ℤ

/-- Real interpretation of an exact contracting quadratic pair. -/
def etaPairReal (pair : EtaPair) : ℝ :=
  (pair.1 : ℝ) + (pair.2 : ℝ) * etaConjReal

def etaPairAdd (left right : EtaPair) : EtaPair :=
  (left.1 + right.1, left.2 + right.2)

def etaPairNeg (pair : EtaPair) : EtaPair :=
  (-pair.1, -pair.2)

def etaPairSub (left right : EtaPair) : EtaPair :=
  etaPairAdd left (etaPairNeg right)

def etaPairTwice (pair : EtaPair) : EtaPair :=
  (2 * pair.1, 2 * pair.2)

@[simp] theorem etaPairReal_add (left right : EtaPair) :
    etaPairReal (etaPairAdd left right) =
      etaPairReal left + etaPairReal right := by
  simp [etaPairReal, etaPairAdd]
  ring

@[simp] theorem etaPairReal_neg (pair : EtaPair) :
    etaPairReal (etaPairNeg pair) = -etaPairReal pair := by
  simp [etaPairReal, etaPairNeg]
  ring

@[simp] theorem etaPairReal_sub (left right : EtaPair) :
    etaPairReal (etaPairSub left right) =
      etaPairReal left - etaPairReal right := by
  simp [etaPairSub, sub_eq_add_neg]

@[simp] theorem etaPairReal_twice (pair : EtaPair) :
    etaPairReal (etaPairTwice pair) = 2 * etaPairReal pair := by
  simp [etaPairReal, etaPairTwice]
  ring

/--
Integer-only sufficient test for `0 <= a + b eta_-`.

For nonnegative `b` it uses the lower rational endpoint `3/8`; for negative
`b` it uses the upper endpoint `2/5`.  The test may conservatively reject a
true inequality, but it can never certify a false one.
-/
def etaPairNonnegative (pair : EtaPair) : Bool :=
  if 0 ≤ pair.2 then
    decide (0 ≤ 8 * pair.1 + 3 * pair.2)
  else
    decide (0 ≤ 5 * pair.1 + 2 * pair.2)

/-- Executable sufficient comparison in the contracting quadratic field. -/
def etaPairLE (left right : EtaPair) : Bool :=
  etaPairNonnegative (etaPairSub right left)

theorem etaPairNonnegative_sound
    (pair : EtaPair)
    (certified : etaPairNonnegative pair = true) :
    0 ≤ etaPairReal pair := by
  rcases pair with ⟨a, b⟩
  by_cases hb : 0 ≤ b
  · simp only [etaPairNonnegative, hb, if_pos,
      decide_eq_true_eq] at certified
    have certifiedReal :
        (0 : ℝ) ≤ 8 * (a : ℝ) + 3 * (b : ℝ) := by
      exact_mod_cast certified
    have rational :
        0 ≤ (a : ℝ) + (b : ℝ) * ((3 : ℝ) / 8) := by
      nlinarith
    have monotone :
        (a : ℝ) + (b : ℝ) * ((3 : ℝ) / 8) ≤
          (a : ℝ) + (b : ℝ) * etaConjReal := by
      have hbReal : 0 ≤ (b : ℝ) := by exact_mod_cast hb
      nlinarith [three_eighths_lt_etaConjReal]
    exact rational.trans monotone
  · have hbNeg : b < 0 := lt_of_not_ge hb
    simp [etaPairNonnegative, hb] at certified
    have certifiedReal :
        (0 : ℝ) ≤ 5 * (a : ℝ) + 2 * (b : ℝ) := by
      exact_mod_cast certified
    have rational :
        0 ≤ (a : ℝ) + (b : ℝ) * ((2 : ℝ) / 5) := by
      nlinarith
    have monotone :
        (a : ℝ) + (b : ℝ) * ((2 : ℝ) / 5) ≤
          (a : ℝ) + (b : ℝ) * etaConjReal := by
      have hbReal : (b : ℝ) < 0 := by exact_mod_cast hbNeg
      nlinarith [etaConjReal_lt_two_fifths]
    exact rational.trans monotone

theorem etaPairLE_sound
    (left right : EtaPair)
    (certified : etaPairLE left right = true) :
    etaPairReal left ≤ etaPairReal right := by
  have nonnegative := etaPairNonnegative_sound
    (etaPairSub right left) certified
  simpa using nonnegative

/-- Doubled exact support of a coefficient shift in one native normal:

`2 support_d(pi_int(c)) = sqrt(3) * etaPairReal (shiftSupportPair d c)`.

The factor two makes all coefficients integral.
-/
def shiftSupportPair
    (direction : Fin 3)
    (coefficient : CAPCoeff) : EtaPair :=
  let a := coefficient.re.re
  let b := coefficient.re.im
  let c := coefficient.im.re
  let d := coefficient.im.im
  ![
    (-(2 * a + 3 * b + c), 3 * a + 7 * b - d),
    (a + 3 * b + 2 * c + 3 * d,
      -3 * a - 8 * b - 3 * c - 7 * d),
    (a - c - 3 * d, b + 3 * c + 8 * d)
  ] direction

theorem twice_triangleSupport_internalProjection_eq
    (direction : Fin 3)
    (coefficient : CAPCoeff) :
    2 * f0TriangleSupport direction
          (capInternalProjection coefficient) =
      Real.sqrt 3 *
        etaPairReal (shiftSupportPair direction coefficient) := by
  rcases coefficient with ⟨⟨a, b⟩, ⟨c, d⟩⟩
  fin_cases direction <;>
    simp [f0TriangleSupport, internalDet,
      f0LeftToRight_eq, f0LeftToTop_eq,
      capInternalProjection_apply,
      CAPMinkowskiTorus.internalRealEmbedding,
      CAPMinkowskiTorus.internalImagEmbedding,
      CAPMinkowskiTorus.capRealFrequency,
      CAPMinkowskiTorus.capXiFrequency,
      contractingCoordinate, shiftSupportPair,
      etaPairReal]
  · linear_combination
      (3 * Real.sqrt 3 * (b : ℝ)) * etaConjReal_relation
  · linear_combination
      (-3 * Real.sqrt 3 * ((b : ℝ) + (d : ℝ))) *
        etaConjReal_relation
  · linear_combination
      (3 * Real.sqrt 3 * (d : ℝ)) * etaConjReal_relation

/-- Direction-zero support in the two contracting frequency coordinates. -/
theorem etaPairReal_shiftSupport_zero_eq
    (coefficient : CAPCoeff) :
    etaPairReal (shiftSupportPair 0 coefficient) =
      (3 * etaConjReal - 2) *
          contractingCoordinate (capRealFrequency coefficient) -
        contractingCoordinate (capXiFrequency coefficient) := by
  rcases coefficient with ⟨⟨a, b⟩, ⟨c, d⟩⟩
  simp [shiftSupportPair, etaPairReal,
    capRealFrequency, capXiFrequency, contractingCoordinate]
  linear_combination (-3 * (b : ℝ)) * etaConjReal_relation

/-- Direction-two support in the two contracting frequency coordinates. -/
theorem etaPairReal_shiftSupport_two_eq
    (coefficient : CAPCoeff) :
    etaPairReal (shiftSupportPair 2 coefficient) =
      contractingCoordinate (capRealFrequency coefficient) +
        (3 * etaConjReal - 1) *
          contractingCoordinate (capXiFrequency coefficient) := by
  rcases coefficient with ⟨⟨a, b⟩, ⟨c, d⟩⟩
  simp [shiftSupportPair, etaPairReal,
    capRealFrequency, capXiFrequency, contractingCoordinate]
  linear_combination (-3 * (d : ℝ)) * etaConjReal_relation

/-! ## The exact finite upper/lower ledgers -/

/-- Exact upper support pair in reference orientation. -/
def referenceUpperPair
    (kind : MetaTile)
    (direction : Fin 6) : EtaPair :=
  match kind with
  | .H => ![(0, 0), (3, -6), (3, -6),
      (6, -15), (0, 0), (0, 0)] direction
  | .T => ![(6, -15), (3, -9), (12, -33),
      (0, 0), (3, -6), (3, -6)] direction
  | .P => ![(3, -6), (6, -15), (0, 0),
      (0, 0), (0, 0), (-3, 9)] direction
  | .F => ![(3, -6), (3, -6), (0, 0),
      (-6, 15), (-6, 15), (-3, 9)] direction

/-- Exact stopped first-passage lower support pair in reference orientation. -/
def referenceLowerPair
    (kind : MetaTile)
    (direction : Fin 6) : EtaPair :=
  match kind with
  | .H => ![(-6, 15), (0, 0), (0, 0),
      (0, 0), (-3, 6), (-3, 6)] direction
  | .T => ![(0, 0), (-3, 6), (-3, 6),
      (-6, 15), (-3, 9), (-12, 33)] direction
  | .P => ![(0, 0), (0, 0), (3, -9),
      (-3, 6), (-6, 15), (0, 0)] direction
  | .F => ![(6, -15), (6, -15), (3, -9),
      (-3, 6), (-3, 6), (0, 0)] direction

/-- Exact lower support of the open source `F0` triangle. -/
def sourceLowerPair (direction : Fin 3) : EtaPair :=
  ![(6, -15), (3, -9), (-3, 6)] direction

def componentUpperPair
    (state : CAPWindowClass)
    (direction : Fin 3) : EtaPair :=
  etaPairTwice <|
    referenceUpperPair state.1
      (f0TriangleReferenceDirection state.2 direction)

def componentLowerPair
    (state : CAPWindowClass)
    (direction : Fin 3) : EtaPair :=
  etaPairTwice <|
    referenceLowerPair state.1
      (f0TriangleReferenceDirection state.2 direction)

def doubledSourceLowerPair (direction : Fin 3) : EtaPair :=
  etaPairTwice (sourceLowerPair direction)

/-- One certified order gap in one of the three native normals. -/
def triangleGapAtBool
    (state : CAPWindowContactState)
    (direction : Fin 3) : Bool :=
  let h := shiftSupportPair direction state.shift
  if state.left = f0WindowClass ∧ state.right = f0WindowClass then
    etaPairLE (componentUpperPair f0WindowClass direction)
        (etaPairAdd (doubledSourceLowerPair direction) h) ||
      etaPairLE
        (etaPairAdd (componentUpperPair f0WindowClass direction) h)
        (doubledSourceLowerPair direction)
  else if state.left = f0WindowClass then
    etaPairLE (componentUpperPair f0WindowClass direction)
        (etaPairAdd (componentLowerPair state.right direction) h) ||
      etaPairLE
        (etaPairAdd (componentUpperPair state.right direction) h)
        (doubledSourceLowerPair direction)
  else if state.right = f0WindowClass then
    etaPairLE (componentUpperPair state.left direction)
        (etaPairAdd (doubledSourceLowerPair direction) h) ||
      etaPairLE
        (etaPairAdd (componentUpperPair f0WindowClass direction) h)
        (componentLowerPair state.left direction)
  else
    false

/-- Whether one native normal has a rationally certified separation. -/
def triangleGapBool (state : CAPWindowContactState) : Bool :=
  triangleGapAtBool state 0 ||
    triangleGapAtBool state 1 ||
      triangleGapAtBool state 2

/-- First certified native normal; direction zero is an irrelevant fallback
when `triangleGapBool` is false. -/
def triangleGapDirection (state : CAPWindowContactState) : Fin 3 :=
  if triangleGapAtBool state 0 then 0
  else if triangleGapAtBool state 1 then 1
  else 2

theorem triangleGapAtBool_of_triangleGapBool
    (state : CAPWindowContactState)
    (gap : triangleGapBool state = true) :
    triangleGapAtBool state (triangleGapDirection state) = true := by
  by_cases hzero : triangleGapAtBool state 0 = true
  · simp [triangleGapDirection, hzero]
  · have hzeroFalse : triangleGapAtBool state 0 = false :=
      Bool.eq_false_of_not_eq_true hzero
    by_cases hone : triangleGapAtBool state 1 = true
    · simp [triangleGapDirection, hzero, hone]
    · have honeFalse : triangleGapAtBool state 1 = false :=
        Bool.eq_false_of_not_eq_true hone
      simp [triangleGapBool, hzeroFalse, honeFalse] at gap
      simp [triangleGapDirection, hzero, hone, gap]

/-
/-! ## A failed rational gap remains in the sharp energy carrier -/

/-- Rational endpoint certificate for an open contracting interval of
radius seven. -/
def ContractingEndpointBoundSeven (frequency : HatFrequency) : Prop :=
  -56 < 8 * frequency.1 + 3 * frequency.2 ∧
    8 * frequency.1 + 3 * frequency.2 < 56 ∧
    -35 < 5 * frequency.1 + 2 * frequency.2 ∧
    5 * frequency.1 + 2 * frequency.2 < 35

theorem abs_contractingCoordinate_lt_seven_of_endpointBound
    (frequency : HatFrequency)
    (endpoint : ContractingEndpointBoundSeven frequency) :
    |contractingCoordinate frequency| < 7 := by
  rcases frequency with ⟨a, b⟩
  simp only [ContractingEndpointBoundSeven] at endpoint
  rcases endpoint with ⟨lo38, hi38, lo25, hi25⟩
  rw [abs_lt]
  by_cases hb : 0 ≤ b
  · have hbReal : 0 ≤ (b : ℝ) := by exact_mod_cast hb
    have lo38Cast :
        (-56 : ℝ) < 8 * (a : ℝ) + 3 * (b : ℝ) := by
      exact_mod_cast lo38
    have lo38Real :
        (-7 : ℝ) < (a : ℝ) + (b : ℝ) * ((3 : ℝ) / 8) := by
      nlinarith
    have hi25Cast :
        5 * (a : ℝ) + 2 * (b : ℝ) < 35 := by
      exact_mod_cast hi25
    have hi25Real :
        (a : ℝ) + (b : ℝ) * ((2 : ℝ) / 5) < 7 := by
      nlinarith
    constructor <;>
      simp only [contractingCoordinate] <;>
      nlinarith [three_eighths_lt_etaConjReal,
        etaConjReal_lt_two_fifths]
  · have hbReal : (b : ℝ) < 0 := by
      exact_mod_cast (lt_of_not_ge hb)
    have lo25Cast :
        (-35 : ℝ) < 5 * (a : ℝ) + 2 * (b : ℝ) := by
      exact_mod_cast lo25
    have lo25Real :
        (-7 : ℝ) < (a : ℝ) + (b : ℝ) * ((2 : ℝ) / 5) := by
      nlinarith
    have hi38Cast :
        8 * (a : ℝ) + 3 * (b : ℝ) < 56 := by
      exact_mod_cast hi38
    have hi38Real :
        (a : ℝ) + (b : ℝ) * ((3 : ℝ) / 8) < 7 := by
      nlinarith
    constructor <;>
      simp only [contractingCoordinate] <;>
      nlinarith [three_eighths_lt_etaConjReal,
        etaConjReal_lt_two_fifths]

/--
Pure Presburger consequence of the three failed rational separation tests.
It is uniform in all four coefficient coordinates; only the finite oriented
window colour is split into cases.
-/
set_option maxHeartbeats 2000000 in
theorem terminalBad_left_endpointSeven
    (coefficient : CAPCoeff)
    (active : CAPWindowClass)
    (bad :
      triangleGapBool
        (carryState coefficient f0WindowClass active) = false) :
    ContractingEndpointBoundSeven (capRealFrequency coefficient) ∧
      ContractingEndpointBoundSeven (capXiFrequency coefficient) := by
  rcases coefficient with ⟨⟨a, b⟩, ⟨c, d⟩⟩
  rcases active with ⟨kind, orientation⟩
  cases kind <;>
    fin_cases orientation <;>
    simp [triangleGapBool, triangleGapAtBool,
      triangleGapAtBool, triangleGapDirection,
      etaPairLE, etaPairNonnegative, etaPairSub,
      etaPairAdd, etaPairNeg, etaPairTwice,
      componentUpperPair, componentLowerPair,
      doubledSourceLowerPair, sourceLowerPair,
      referenceUpperPair, referenceLowerPair,
      shiftSupportPair, f0WindowClass,
      f0TriangleReferenceDirection,
      ContractingEndpointBoundSeven,
      capRealFrequency, capXiFrequency] at bad ⊢ <;>
    omega

/-- Right-exhausted symmetric endpoint certificate. -/
set_option maxHeartbeats 2000000 in
theorem terminalBad_right_endpointSeven
    (coefficient : CAPCoeff)
    (active : CAPWindowClass)
    (bad :
      triangleGapBool
        (carryState coefficient active f0WindowClass) = false) :
    ContractingEndpointBoundSeven (capRealFrequency coefficient) ∧
      ContractingEndpointBoundSeven (capXiFrequency coefficient) := by
  rcases coefficient with ⟨⟨a, b⟩, ⟨c, d⟩⟩
  rcases active with ⟨kind, orientation⟩
  cases kind <;>
    fin_cases orientation <;>
    simp [triangleGapBool, triangleGapAtBool,
      etaPairLE, etaPairNonnegative, etaPairSub,
      etaPairAdd, etaPairNeg, etaPairTwice,
      componentUpperPair, componentLowerPair,
      doubledSourceLowerPair, sourceLowerPair,
      referenceUpperPair, referenceLowerPair,
      shiftSupportPair, f0WindowClass,
      f0TriangleReferenceDirection,
      ContractingEndpointBoundSeven,
      capRealFrequency, capXiFrequency] at bad ⊢ <;>
    omega
-/

/-! ## Exact quadratic comparison -/

/-- Complete integer sign test for `a + b eta_-`.  Squaring is performed
only after the signs of the radical terms are fixed. -/
def etaPairNonnegativeExact (pair : EtaPair) : Bool :=
  let u := 2 * pair.1 + 3 * pair.2
  let v := pair.2
  if 0 ≤ v then
    decide (0 ≤ u ∧ 5 * v ^ 2 ≤ u ^ 2)
  else if 0 ≤ u then
    true
  else
    decide (u ^ 2 ≤ 5 * v ^ 2)

def etaPairLEExact (left right : EtaPair) : Bool :=
  etaPairNonnegativeExact (etaPairSub right left)

theorem twice_etaPairReal_eq_radical (pair : EtaPair) :
    2 * etaPairReal pair =
      ((2 * pair.1 + 3 * pair.2 : ℤ) : ℝ) -
        (pair.2 : ℝ) * Real.sqrt 5 := by
  rcases pair with ⟨a, b⟩
  simp [etaPairReal, etaConjReal]
  ring

/-
theorem etaPairNonnegativeExact_iff_draft (pair : EtaPair) :
    etaPairNonnegativeExact pair = true ↔
      0 ≤ etaPairReal pair := by
  rcases pair with ⟨a, b⟩
  let u : ℤ := 2 * a + 3 * b
  have hsqrt : (Real.sqrt 5) ^ 2 = 5 := by norm_num
  have hsqrtNonneg : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have identity :
      2 * etaPairReal (a, b) =
        (u : ℝ) - (b : ℝ) * Real.sqrt 5 := by
    simpa [u] using twice_etaPairReal_eq_radical (a, b)
  change
    (if 0 ≤ b then
      decide
        (0 ≤ 2 * a + 3 * b ∧
          5 * b ^ 2 ≤ (2 * a + 3 * b) ^ 2)
    else if 0 ≤ 2 * a + 3 * b then true
    else decide ((2 * a + 3 * b) ^ 2 ≤ 5 * b ^ 2)) = true ↔
      0 ≤ etaPairReal (a, b)
  by_cases hb : 0 ≤ b
  · simp only [hb, if_pos, decide_eq_true_eq]
    constructor
    · rintro ⟨hu, hsquare⟩
      have huReal : 0 ≤ (u : ℝ) := by exact_mod_cast hu
      have hbReal : 0 ≤ (b : ℝ) := by exact_mod_cast hb
      have hradicalNonneg :
          0 ≤ (b : ℝ) * Real.sqrt 5 :=
        mul_nonneg hbReal hsqrtNonneg
      have hsquareReal :
          5 * (b : ℝ) ^ 2 ≤ (u : ℝ) ^ 2 := by
        exact_mod_cast hsquare
      have radicalSquare :
          ((b : ℝ) * Real.sqrt 5) ^ 2 =
            5 * (b : ℝ) ^ 2 := by
        rw [mul_pow, hsqrt]
        ring
      have radical_le :
          (b : ℝ) * Real.sqrt 5 ≤ (u : ℝ) :=
        (sq_le_sq₀ hradicalNonneg huReal).mp (by
          rw [radicalSquare]
          exact hsquareReal)
      nlinarith [identity]
    · intro hreal
      have hbReal : 0 ≤ (b : ℝ) := by exact_mod_cast hb
      have hradical :
          0 ≤ (u : ℝ) - (b : ℝ) * Real.sqrt 5 := by
        rw [← identity]
        linarith
      have hradicalNonneg :
          0 ≤ (b : ℝ) * Real.sqrt 5 :=
        mul_nonneg hbReal hsqrtNonneg
      have huReal : 0 ≤ (u : ℝ) := by linarith
      constructor
      · exact_mod_cast huReal
      · have hsquareReal :
            5 * (b : ℝ) ^ 2 ≤ (u : ℝ) ^ 2 := by
          have radicalSquare :
              ((b : ℝ) * Real.sqrt 5) ^ 2 =
                5 * (b : ℝ) ^ 2 := by
            rw [mul_pow, hsqrt]
            ring
          rw [← radicalSquare]
          exact (sq_le_sq₀ hradicalNonneg huReal).mpr (by linarith)
        exact_mod_cast hsquareReal
  · have hbNeg : b < 0 := lt_of_not_ge hb
    simp only [hb, if_neg]
    by_cases hu : 0 ≤ u
    · have hu' : 0 ≤ 2 * a + 3 * b := by simpa [u] using hu
      simp only [hu', if_pos, eq_self, true_iff]
      have huReal : 0 ≤ (u : ℝ) := by exact_mod_cast hu
      have hbReal : (b : ℝ) < 0 := by exact_mod_cast hbNeg
      have productNonpos :
          (b : ℝ) * Real.sqrt 5 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg
          (le_of_lt hbReal) hsqrtNonneg
      have radicalNonneg :
          0 ≤ (u : ℝ) - (b : ℝ) * Real.sqrt 5 := by
        linarith
      have doubledNonneg : 0 ≤ 2 * etaPairReal (a, b) := by
        rw [identity]
        exact radicalNonneg
      linarith
    · have huNeg : u < 0 := lt_of_not_ge hu
      have hu' : ¬ 0 ≤ 2 * a + 3 * b := by simpa [u] using hu
      simp only [hu', if_neg, decide_eq_true_eq]
      constructor
      · intro hsquare
        have hsquareReal :
            (u : ℝ) ^ 2 ≤ 5 * (b : ℝ) ^ 2 := by
          have hsquare' : u ^ 2 ≤ 5 * b ^ 2 := by
            simpa [u] using hsquare
          exact_mod_cast hsquare'
        have huReal : (u : ℝ) < 0 := by exact_mod_cast huNeg
        have hbReal : (b : ℝ) < 0 := by exact_mod_cast hbNeg
        have hminusU : 0 ≤ -(u : ℝ) := by linarith
        have hminusBSqrt :
            0 ≤ -(b : ℝ) * Real.sqrt 5 :=
          mul_nonneg (by linarith) hsqrtNonneg
        have radicalSquare :
            (-(b : ℝ) * Real.sqrt 5) ^ 2 =
              5 * (b : ℝ) ^ 2 := by
          rw [mul_pow, hsqrt]
          ring
        have order : -(u : ℝ) ≤ -(b : ℝ) * Real.sqrt 5 :=
          (sq_le_sq₀ hminusU hminusBSqrt).mp (by
            rw [radicalSquare]
            simpa using hsquareReal)
        nlinarith [identity]
      · intro hreal
        have huReal : (u : ℝ) < 0 := by exact_mod_cast huNeg
        have hbReal : (b : ℝ) < 0 := by exact_mod_cast hbNeg
        have hradical :
            0 ≤ (u : ℝ) - (b : ℝ) * Real.sqrt 5 := by
          rw [← identity]
          linarith
        have hsquareReal :
            (u : ℝ) ^ 2 ≤ 5 * (b : ℝ) ^ 2 := by
          have hminusU : 0 ≤ -(u : ℝ) := by linarith
          have hminusBSqrt :
              0 ≤ -(b : ℝ) * Real.sqrt 5 :=
            mul_nonneg (by linarith) hsqrtNonneg
          have radicalSquare :
              (-(b : ℝ) * Real.sqrt 5) ^ 2 =
                5 * (b : ℝ) ^ 2 := by
            rw [mul_pow, hsqrt]
            ring
          rw [← radicalSquare]
          have hsqNeg :
              (-(u : ℝ)) ^ 2 ≤
                (-(b : ℝ) * Real.sqrt 5) ^ 2 :=
            (sq_le_sq₀ hminusU hminusBSqrt).mpr (by linarith)
          simpa [sq] using hsqNeg
        have hsquareInt : u ^ 2 ≤ 5 * b ^ 2 := by
          exact_mod_cast hsquareReal
        simpa [u] using hsquareInt
-/

theorem etaPairNonnegativeExact_iff (pair : EtaPair) :
    etaPairNonnegativeExact pair = true ↔
      0 ≤ etaPairReal pair := by
  rcases pair with ⟨a, b⟩
  let u : ℤ := 2 * a + 3 * b
  have hsqrt : (Real.sqrt 5) ^ 2 = 5 := by norm_num
  have hsqrtNonneg : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have identity :
      2 * etaPairReal (a, b) =
        (u : ℝ) - (b : ℝ) * Real.sqrt 5 := by
    simpa [u] using twice_etaPairReal_eq_radical (a, b)
  by_cases hb : 0 ≤ b
  · constructor
    · intro hbool
      have hparts :
          0 ≤ u ∧ 5 * b ^ 2 ≤ u ^ 2 := by
        simpa [etaPairNonnegativeExact, hb, u] using hbool
      have huReal : 0 ≤ (u : ℝ) := by exact_mod_cast hparts.1
      have hbReal : 0 ≤ (b : ℝ) := by exact_mod_cast hb
      have hradicalNonneg :
          0 ≤ (b : ℝ) * Real.sqrt 5 :=
        mul_nonneg hbReal hsqrtNonneg
      have hsquareReal :
          5 * (b : ℝ) ^ 2 ≤ (u : ℝ) ^ 2 := by
        exact_mod_cast hparts.2
      have radicalSquare :
          ((b : ℝ) * Real.sqrt 5) ^ 2 =
            5 * (b : ℝ) ^ 2 := by
        rw [mul_pow, hsqrt]
        ring
      have radical_le :
          (b : ℝ) * Real.sqrt 5 ≤ (u : ℝ) :=
        (sq_le_sq₀ hradicalNonneg huReal).mp (by
          rw [radicalSquare]
          exact hsquareReal)
      nlinarith [identity]
    · intro hreal
      have hbReal : 0 ≤ (b : ℝ) := by exact_mod_cast hb
      have hradical :
          0 ≤ (u : ℝ) - (b : ℝ) * Real.sqrt 5 := by
        rw [← identity]
        linarith
      have hradicalNonneg :
          0 ≤ (b : ℝ) * Real.sqrt 5 :=
        mul_nonneg hbReal hsqrtNonneg
      have huReal : 0 ≤ (u : ℝ) := by linarith
      have hu : 0 ≤ u := by exact_mod_cast huReal
      have hsquareReal :
          5 * (b : ℝ) ^ 2 ≤ (u : ℝ) ^ 2 := by
        have radicalSquare :
            ((b : ℝ) * Real.sqrt 5) ^ 2 =
              5 * (b : ℝ) ^ 2 := by
          rw [mul_pow, hsqrt]
          ring
        rw [← radicalSquare]
        exact (sq_le_sq₀ hradicalNonneg huReal).mpr (by linarith)
      have hsquare : 5 * b ^ 2 ≤ u ^ 2 := by
        exact_mod_cast hsquareReal
      simpa [etaPairNonnegativeExact, hb, u] using And.intro hu hsquare
  · have hbNeg : b < 0 := lt_of_not_ge hb
    by_cases hu : 0 ≤ u
    · constructor
      · intro _
        have huReal : 0 ≤ (u : ℝ) := by exact_mod_cast hu
        have hbReal : (b : ℝ) < 0 := by exact_mod_cast hbNeg
        have productNonpos :
            (b : ℝ) * Real.sqrt 5 ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg
            (le_of_lt hbReal) hsqrtNonneg
        nlinarith [identity]
      · intro _
        have hu' : 0 ≤ 2 * a + 3 * b := by simpa [u] using hu
        simp [etaPairNonnegativeExact, hb, hu']
    · have huNeg : u < 0 := lt_of_not_ge hu
      constructor
      · intro hbool
        have hsquare : u ^ 2 ≤ 5 * b ^ 2 := by
          have hu' : ¬ 0 ≤ 2 * a + 3 * b := by simpa [u] using hu
          simpa [etaPairNonnegativeExact, hb, hu', u] using hbool
        have hsquareReal :
            (u : ℝ) ^ 2 ≤ 5 * (b : ℝ) ^ 2 := by
          exact_mod_cast hsquare
        have huReal : (u : ℝ) < 0 := by exact_mod_cast huNeg
        have hbReal : (b : ℝ) < 0 := by exact_mod_cast hbNeg
        have hminusU : 0 ≤ -(u : ℝ) := by linarith
        have hminusBSqrt :
            0 ≤ -(b : ℝ) * Real.sqrt 5 :=
          mul_nonneg (by linarith) hsqrtNonneg
        have radicalSquare :
            (-(b : ℝ) * Real.sqrt 5) ^ 2 =
              5 * (b : ℝ) ^ 2 := by
          rw [mul_pow, hsqrt]
          ring
        have order : -(u : ℝ) ≤ -(b : ℝ) * Real.sqrt 5 :=
          (sq_le_sq₀ hminusU hminusBSqrt).mp (by
            rw [radicalSquare]
            simpa [sq] using hsquareReal)
        nlinarith [identity]
      · intro hreal
        have huReal : (u : ℝ) < 0 := by exact_mod_cast huNeg
        have hbReal : (b : ℝ) < 0 := by exact_mod_cast hbNeg
        have hradical :
            0 ≤ (u : ℝ) - (b : ℝ) * Real.sqrt 5 := by
          rw [← identity]
          linarith
        have hminusU : 0 ≤ -(u : ℝ) := by linarith
        have hminusBSqrt :
            0 ≤ -(b : ℝ) * Real.sqrt 5 :=
          mul_nonneg (by linarith) hsqrtNonneg
        have radicalSquare :
            (-(b : ℝ) * Real.sqrt 5) ^ 2 =
              5 * (b : ℝ) ^ 2 := by
          rw [mul_pow, hsqrt]
          ring
        have hsquareReal :
            (u : ℝ) ^ 2 ≤ 5 * (b : ℝ) ^ 2 := by
          rw [← radicalSquare]
          have hsqNeg :
              (-(u : ℝ)) ^ 2 ≤
                (-(b : ℝ) * Real.sqrt 5) ^ 2 :=
            (sq_le_sq₀ hminusU hminusBSqrt).mpr (by linarith)
          simpa [sq] using hsqNeg
        have hsquare : u ^ 2 ≤ 5 * b ^ 2 := by
          exact_mod_cast hsquareReal
        have hu' : ¬ 0 ≤ 2 * a + 3 * b := by simpa [u] using hu
        simpa [etaPairNonnegativeExact, hb, hu', u] using hsquare

theorem etaPairLEExact_iff (left right : EtaPair) :
    etaPairLEExact left right = true ↔
      etaPairReal left ≤ etaPairReal right := by
  rw [etaPairLEExact, etaPairNonnegativeExact_iff]
  simp

theorem etaPairLEExact_eq_false_iff (left right : EtaPair) :
    etaPairLEExact left right = false ↔
      etaPairReal right < etaPairReal left := by
  rw [← Bool.not_eq_true, etaPairLEExact_iff]
  simp

/-- Every comparison certified by the rational endpoint test is accepted by
the complete quadratic-field comparator. -/
theorem etaPairLEExact_of_etaPairLE
    (left right : EtaPair)
    (certified : etaPairLE left right = true) :
    etaPairLEExact left right = true := by
  rw [etaPairLEExact_iff]
  exact etaPairLE_sound left right certified

/-- Pointwise promotion of two Boolean alternatives. -/
theorem boolOr_true_of_pointwise_promotion
    {left right left' right' : Bool}
    (promoteLeft : left = true → left' = true)
    (promoteRight : right = true → right' = true)
    (accepted : (left || right) = true) :
    (left' || right') = true := by
  by_cases hleft : left = true
  · simp [promoteLeft hleft]
  · have hleftFalse : left = false :=
      Bool.eq_false_of_not_eq_true hleft
    have hright : right = true := by
      simpa [hleftFalse] using accepted
    simp [promoteRight hright]

/-! ## Exact executable triangle-gap predicate -/

def triangleGapAtExactBool
    (state : CAPWindowContactState)
    (direction : Fin 3) : Bool :=
  let h := shiftSupportPair direction state.shift
  if state.left = f0WindowClass ∧ state.right = f0WindowClass then
    etaPairLEExact (componentUpperPair f0WindowClass direction)
        (etaPairAdd (doubledSourceLowerPair direction) h) ||
      etaPairLEExact
        (etaPairAdd (componentUpperPair f0WindowClass direction) h)
        (doubledSourceLowerPair direction)
  else if state.left = f0WindowClass then
    etaPairLEExact (componentUpperPair f0WindowClass direction)
        (etaPairAdd (componentLowerPair state.right direction) h) ||
      etaPairLEExact
        (etaPairAdd (componentUpperPair state.right direction) h)
        (doubledSourceLowerPair direction)
  else if state.right = f0WindowClass then
    etaPairLEExact (componentUpperPair state.left direction)
        (etaPairAdd (doubledSourceLowerPair direction) h) ||
      etaPairLEExact
        (etaPairAdd (componentUpperPair f0WindowClass direction) h)
        (componentLowerPair state.left direction)
  else
    false

def triangleGapExactBool (state : CAPWindowContactState) : Bool :=
  triangleGapAtExactBool state 0 ||
    triangleGapAtExactBool state 1 ||
      triangleGapAtExactBool state 2

def triangleGapExactDirection (state : CAPWindowContactState) : Fin 3 :=
  if triangleGapAtExactBool state 0 then 0
  else if triangleGapAtExactBool state 1 then 1
  else 2

/-- The complete exact gap predicate accepts every separation already
certified by the rational endpoint predicate. -/
theorem triangleGapAtExactBool_of_triangleGapAtBool
    (state : CAPWindowContactState)
    (direction : Fin 3)
    (certified : triangleGapAtBool state direction = true) :
    triangleGapAtExactBool state direction = true := by
  simp only [triangleGapAtBool] at certified
  simp only [triangleGapAtExactBool]
  by_cases both :
      state.left = f0WindowClass ∧ state.right = f0WindowClass
  · simp only [if_pos both] at certified ⊢
    exact boolOr_true_of_pointwise_promotion
      (fun h => etaPairLEExact_of_etaPairLE _ _ h)
      (fun h => etaPairLEExact_of_etaPairLE _ _ h)
      certified
  · simp only [if_neg both] at certified ⊢
    by_cases left : state.left = f0WindowClass
    · simp only [if_pos left] at certified ⊢
      exact boolOr_true_of_pointwise_promotion
        (fun h => etaPairLEExact_of_etaPairLE _ _ h)
        (fun h => etaPairLEExact_of_etaPairLE _ _ h)
        certified
    · simp only [if_neg left] at certified ⊢
      by_cases right : state.right = f0WindowClass
      · simp only [if_pos right] at certified ⊢
        exact boolOr_true_of_pointwise_promotion
          (fun h => etaPairLEExact_of_etaPairLE _ _ h)
          (fun h => etaPairLEExact_of_etaPairLE _ _ h)
          certified
      · simp [right] at certified

/-- Rational three-normal acceptance promotes to exact three-normal
acceptance. -/
theorem triangleGapExactBool_of_triangleGapBool
    (state : CAPWindowContactState)
    (certified : triangleGapBool state = true) :
    triangleGapExactBool state = true := by
  have hlocal :
      triangleGapAtExactBool state (triangleGapDirection state) = true :=
    triangleGapAtExactBool_of_triangleGapAtBool
      state (triangleGapDirection state)
      (triangleGapAtBool_of_triangleGapBool state certified)
  unfold triangleGapDirection at hlocal
  by_cases hzero : triangleGapAtBool state 0 = true
  · have hzeroExact :
        triangleGapAtExactBool state 0 = true := by
      simpa [hzero] using hlocal
    simp [triangleGapExactBool, hzeroExact]
  · by_cases hone : triangleGapAtBool state 1 = true
    · have honeExact :
          triangleGapAtExactBool state 1 = true := by
        simpa [hzero, hone] using hlocal
      simp [triangleGapExactBool, honeExact]
    · simp [hzero, hone] at hlocal
      simp [triangleGapExactBool, hlocal]

/-- Exact failure therefore implies failure of the weaker rational
certificate, which is the form needed by the Presburger endpoint table. -/
theorem triangleGapBool_eq_false_of_triangleGapExactBool_eq_false
    (state : CAPWindowContactState)
    (bad : triangleGapExactBool state = false) :
    triangleGapBool state = false := by
  apply Bool.eq_false_of_not_eq_true
  intro certified
  have exactAccepted :=
    triangleGapExactBool_of_triangleGapBool state certified
  simp [bad] at exactAccepted

theorem triangleGapAtExactBool_of_triangleGapExactBool
    (state : CAPWindowContactState)
    (gap : triangleGapExactBool state = true) :
    triangleGapAtExactBool state
      (triangleGapExactDirection state) = true := by
  by_cases hzero : triangleGapAtExactBool state 0 = true
  · simp [triangleGapExactDirection, hzero]
  · have hzeroFalse : triangleGapAtExactBool state 0 = false :=
      Bool.eq_false_of_not_eq_true hzero
    by_cases hone : triangleGapAtExactBool state 1 = true
    · simp [triangleGapExactDirection, hzero, hone]
    · have honeFalse : triangleGapAtExactBool state 1 = false :=
        Bool.eq_false_of_not_eq_true hone
      simp [triangleGapExactBool, hzeroFalse, honeFalse] at gap
      simp [triangleGapExactDirection, hzero, hone, gap]

/-! ## Exact bad-terminal energy bound -/

/-- Every native support of a left-exhausted terminal bad state lies in the
open interval `(-3,3)`.  The proof is finite in the oriented active colour,
but exact in all four integral shift coordinates. -/
theorem terminalBadExact_left_shiftSupport_abs_lt_three
    (coefficient : CAPCoeff)
    (active : CAPWindowClass)
    (direction : Fin 3)
    (bad :
      triangleGapExactBool
        (carryState coefficient f0WindowClass active) = false) :
    |etaPairReal (shiftSupportPair direction coefficient)| < 3 := by
  rcases coefficient with ⟨⟨a, b⟩, ⟨c, d⟩⟩
  rcases active with ⟨kind, orientation⟩
  cases kind <;>
    fin_cases orientation <;>
    fin_cases direction <;>
    simp [triangleGapExactBool, triangleGapAtExactBool,
      carryState, etaPairLEExact_eq_false_iff,
      etaPairReal, etaPairAdd, etaPairTwice,
      componentUpperPair, componentLowerPair,
      doubledSourceLowerPair, sourceLowerPair,
      referenceUpperPair, referenceLowerPair,
      shiftSupportPair, f0WindowClass,
      f0TriangleReferenceDirection, abs_lt] at bad ⊢ <;>
    ring_nf at bad ⊢ <;>
    constructor <;>
    nlinarith [three_eighths_lt_etaConjReal,
      etaConjReal_lt_two_fifths]

/-- Symmetric support bound for a right-exhausted terminal bad state. -/
theorem terminalBadExact_right_shiftSupport_abs_lt_three
    (coefficient : CAPCoeff)
    (active : CAPWindowClass)
    (direction : Fin 3)
    (bad :
      triangleGapExactBool
        (carryState coefficient active f0WindowClass) = false) :
    |etaPairReal (shiftSupportPair direction coefficient)| < 3 := by
  rcases coefficient with ⟨⟨a, b⟩, ⟨c, d⟩⟩
  rcases active with ⟨kind, orientation⟩
  cases kind <;>
    fin_cases orientation <;>
    fin_cases direction <;>
    simp [triangleGapExactBool, triangleGapAtExactBool,
      carryState, etaPairLEExact_eq_false_iff,
      etaPairReal, etaPairAdd, etaPairTwice,
      componentUpperPair, componentLowerPair,
      doubledSourceLowerPair, sourceLowerPair,
      referenceUpperPair, referenceLowerPair,
      shiftSupportPair, f0WindowClass,
      f0TriangleReferenceDirection, abs_lt] at bad ⊢ <;>
    ring_nf at bad ⊢ <;>
    constructor <;>
    nlinarith [three_eighths_lt_etaConjReal,
      etaConjReal_lt_two_fifths]

/-- A convenient sharp rational lower bound for the contracting Hat root. -/
theorem seventeen_fortyfifths_lt_etaConjReal :
    (17 : ℝ) / 45 < etaConjReal := by
  have hsqrtSq : Real.sqrt 5 ^ 2 = 5 := by norm_num
  have hsqrtNonneg : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  rw [etaConjReal]
  nlinarith

/-- The two independent native triangle supports recover both contracting
frequency coordinates with a uniform radius-seven margin. -/
theorem contractingCoordinates_abs_lt_seven_of_supports
    (coefficient : CAPCoeff)
    (hzero :
      |etaPairReal (shiftSupportPair 0 coefficient)| < 3)
    (htwo :
      |etaPairReal (shiftSupportPair 2 coefficient)| < 3) :
    |contractingCoordinate (capRealFrequency coefficient)| < 7 ∧
      |contractingCoordinate (capXiFrequency coefficient)| < 7 := by
  let x := contractingCoordinate (capRealFrequency coefficient)
  let y := contractingCoordinate (capXiFrequency coefficient)
  let u := etaPairReal (shiftSupportPair 0 coefficient)
  let v := etaPairReal (shiftSupportPair 2 coefficient)
  have hu : u = (3 * etaConjReal - 2) * x - y := by
    simpa [u, x, y] using
      etaPairReal_shiftSupport_zero_eq coefficient
  have hv : v = x + (3 * etaConjReal - 1) * y := by
    simpa [v, x, y] using
      etaPairReal_shiftSupport_two_eq coefficient
  have hdet :
      (3 * etaConjReal - 1) * (3 * etaConjReal - 2) + 1 =
        6 * etaConjReal ^ 2 := by
    nlinarith [etaConjReal_relation]
  have hxIdentity :
      6 * etaConjReal ^ 2 * x =
        (3 * etaConjReal - 1) * u + v := by
    rw [hu, hv]
    linear_combination (-3 * x) * etaConjReal_relation
  have hyIdentity :
      6 * etaConjReal ^ 2 * y =
        -u + (3 * etaConjReal - 2) * v := by
    rw [hu, hv]
    linear_combination (-3 * y) * etaConjReal_relation
  have hq : 3 * etaConjReal - 1 = etaConjReal ^ 2 := by
    nlinarith [etaConjReal_relation]
  have hqPos : 0 < 3 * etaConjReal - 1 := by
    rw [hq]
    exact sq_pos_of_pos etaConjReal_pos
  have hkNeg : 3 * etaConjReal - 2 < 0 := by
    nlinarith [etaConjReal_lt_two_fifths]
  have hrMargin : 1 < 13 * etaConjReal ^ 2 := by
    have hprod :
        0 <
          (etaConjReal - (3 : ℝ) / 8) *
            (etaConjReal + (3 : ℝ) / 8) :=
      mul_pos (sub_pos.mpr three_eighths_lt_etaConjReal)
        (by nlinarith [etaConjReal_pos])
    nlinarith
  have hsMargin :
      3 * (1 - etaConjReal) < 14 * etaConjReal ^ 2 := by
    nlinarith [etaConjReal_relation,
      seventeen_fortyfifths_lt_etaConjReal]
  change |u| < 3 at hzero
  change |v| < 3 at htwo
  change |x| < 7 ∧ |y| < 7
  simp only [abs_lt] at hzero htwo ⊢
  rcases hzero with ⟨huLo, huHi⟩
  rcases htwo with ⟨hvLo, hvHi⟩
  have hquLo :
      (3 * etaConjReal - 1) * (-3) <
        (3 * etaConjReal - 1) * u :=
    mul_lt_mul_of_pos_left huLo hqPos
  have hquHi :
      (3 * etaConjReal - 1) * u <
        (3 * etaConjReal - 1) * 3 :=
    mul_lt_mul_of_pos_left huHi hqPos
  have hkvLo :
      (3 * etaConjReal - 2) * 3 <
        (3 * etaConjReal - 2) * v :=
    mul_lt_mul_of_neg_left hvHi hkNeg
  have hkvHi :
      (3 * etaConjReal - 2) * v <
        (3 * etaConjReal - 2) * (-3) :=
    mul_lt_mul_of_neg_left hvLo hkNeg
  constructor
  · constructor <;> nlinarith [hxIdentity]
  · constructor <;> nlinarith [hyIdentity]


/-- Failure of all three exact gap tests bounds both internal coordinates
in a left-exhausted terminal state. -/
theorem terminalBadExact_left_contracting_lt_seven
    (coefficient : CAPCoeff)
    (active : CAPWindowClass)
    (bad :
      triangleGapExactBool
        (carryState coefficient f0WindowClass active) = false) :
    |contractingCoordinate (capRealFrequency coefficient)| < 7 ∧
      |contractingCoordinate (capXiFrequency coefficient)| < 7 := by
  apply contractingCoordinates_abs_lt_seven_of_supports
  · exact terminalBadExact_left_shiftSupport_abs_lt_three
      coefficient active 0 bad
  · exact terminalBadExact_left_shiftSupport_abs_lt_three
      coefficient active 2 bad

/-- Right-exhausted symmetric internal-coordinate bound. -/
theorem terminalBadExact_right_contracting_lt_seven
    (coefficient : CAPCoeff)
    (active : CAPWindowClass)
    (bad :
      triangleGapExactBool
        (carryState coefficient active f0WindowClass) = false) :
    |contractingCoordinate (capRealFrequency coefficient)| < 7 ∧
      |contractingCoordinate (capXiFrequency coefficient)| < 7 := by
  apply contractingCoordinates_abs_lt_seven_of_supports
  · exact terminalBadExact_right_shiftSupport_abs_lt_three
      coefficient active 0 bad
  · exact terminalBadExact_right_shiftSupport_abs_lt_three
      coefficient active 2 bad

/-! ## All-depth propagation of terminal bad states -/

/-- A state is triangle-bad-coreachable when a legal reverse paired ascent
ends in a terminal state with one exhausted `F⁰` side and no exact native
triangle separation. -/
inductive TriangleBadCoreachable :
    CAPCoeff → CAPWindowClass → CAPWindowClass → Prop
  | terminal_left
      (coefficient : CAPCoeff)
      (active : CAPWindowClass)
      (bad : triangleGapExactBool
        (carryState coefficient f0WindowClass active) = false) :
      TriangleBadCoreachable coefficient f0WindowClass active
  | terminal_right
      (coefficient : CAPCoeff)
      (active : CAPWindowClass)
      (bad : triangleGapExactBool
        (carryState coefficient active f0WindowClass) = false) :
      TriangleBadCoreachable coefficient active f0WindowClass
  | step
      {childShift : CAPCoeff}
      {parentLeft parentRight : CAPWindowClass}
      (leftEdge : IncomingEdge parentLeft)
      (rightEdge : IncomingEdge parentRight)
      (parent_left_ne : parentLeft ≠ f0WindowClass)
      (parent_right_ne : parentRight ≠ f0WindowClass)
      (tail : TriangleBadCoreachable childShift
        (edgeSource leftEdge.1) (edgeSource rightEdge.1)) :
      TriangleBadCoreachable
        (ascendShift childShift leftEdge.1 rightEdge.1)
        parentLeft parentRight

/-- The terminal support bound is invariant under every legal reverse
paired ascent, hence holds at arbitrary substitution depth. -/
theorem abs_contractingCoordinate_lt_seven_of_triangleBadCoreachable
    {shift : CAPCoeff}
    {left right : CAPWindowClass}
    (coreachable : TriangleBadCoreachable shift left right)
    (channel : CAPFrequencyChannel) :
    |contractingCoordinate (channelFrequency channel shift)| < 7 := by
  induction coreachable with
  | terminal_left coefficient active bad =>
      have bound :=
        terminalBadExact_left_contracting_lt_seven
          coefficient active bad
      cases channel
      · exact bound.1
      · exact bound.2
  | terminal_right coefficient active bad =>
      have bound :=
        terminalBadExact_right_contracting_lt_seven
          coefficient active bad
      cases channel
      · exact bound.1
      · exact bound.2
  | @step childShift parentLeft parentRight leftEdge rightEdge
      parent_left_ne parent_right_ne tail inductionHypothesis =>
      exact abs_contractingCoordinate_ascendShift_lt_7
        channel childShift leftEdge.1 rightEdge.1
        inductionHypothesis

/-- Simultaneous first-passage reachability and terminal triangle-bad
coreachability lie in the same sharp `833` Minkowski carrier used by the
previous zero-return audit. -/
theorem triangleBad_joint_energy_le_833
    {shift : CAPCoeff}
    {left right : CAPWindowClass}
    (reachable : FirstPassageDivergentReachable shift left right)
    (coreachable : TriangleBadCoreachable shift left right) :
    CarryEnergyBound shift := by
  constructor
  · have expanding :=
      abs_expandingCoordinate_lt_28_of_firstPassage reachable .real
    have contracting :=
      abs_contractingCoordinate_lt_seven_of_triangleBadCoreachable
        coreachable .real
    simp only [channelFrequency] at expanding contracting
    have expandingSq :
        expandingCoordinate (capRealFrequency shift) ^ 2 <
          (28 : ℝ) ^ 2 := by
      rw [sq_lt_sq]
      norm_num
      exact expanding
    have contractingSq :
        contractingCoordinate (capRealFrequency shift) ^ 2 <
          (7 : ℝ) ^ 2 := by
      rw [sq_lt_sq]
      norm_num
      exact contracting
    have energyLt :
        minkowskiEnergy (capRealFrequency shift) < 833 := by
      unfold minkowskiEnergy
      nlinarith
    rw [minkowskiEnergy_eq_integralMinkowskiForm] at energyLt
    have integralLt :
        integralMinkowskiForm (capRealFrequency shift) < 833 := by
      exact_mod_cast energyLt
    omega
  · have expanding :=
      abs_expandingCoordinate_lt_28_of_firstPassage reachable .xi
    have contracting :=
      abs_contractingCoordinate_lt_seven_of_triangleBadCoreachable
        coreachable .xi
    simp only [channelFrequency] at expanding contracting
    have expandingSq :
        expandingCoordinate (capXiFrequency shift) ^ 2 <
          (28 : ℝ) ^ 2 := by
      rw [sq_lt_sq]
      norm_num
      exact expanding
    have contractingSq :
        contractingCoordinate (capXiFrequency shift) ^ 2 <
          (7 : ℝ) ^ 2 := by
      rw [sq_lt_sq]
      norm_num
      exact contracting
    have energyLt :
        minkowskiEnergy (capXiFrequency shift) < 833 := by
      unfold minkowskiEnergy
      nlinarith
    rw [minkowskiEnergy_eq_integralMinkowskiForm] at energyLt
    have integralLt :
        integralMinkowskiForm (capXiFrequency shift) < 833 := by
      exact_mod_cast energyLt
    omega

end

/-! ## Exact finite forward fixed point -/

/-
The executable million-state closure formerly prototyped below now lives in
`CAPFWindowFirstPassageTriangleForwardTable`.  Keeping the prototype in a
comment preserves the derivation history without creating a second native
certificate or a cyclic integration dependency.

section

/-- A structural hash of the six exact state coordinates. -/
local instance : Hashable CAPWindowContactState where
  hash state :=
    mixHash
      (hash (windowClassHashCode state.left))
      (mixHash
        (hash (windowClassHashCode state.right))
        (mixHash (hash state.shift.re.re)
          (mixHash (hash state.shift.re.im)
            (mixHash (hash state.shift.im.re)
              (hash state.shift.im.im)))))

/-- The four CAP metatile types, in a fixed executable order. -/
def triangleMetaTiles : List MetaTile := [.H, .T, .P, .F]

@[simp] theorem metaTile_mem_triangleMetaTiles
    (kind : MetaTile) :
    kind ∈ triangleMetaTiles := by
  cases kind <;> simp [triangleMetaTiles]

/-- The twenty-four oriented CAP window classes, in a fixed executable
order.  This explicit enumeration avoids importing any classical finite-set
choice into the native certificate. -/
def triangleAllWindowClasses : List CAPWindowClass :=
  triangleMetaTiles.flatMap fun kind =>
    (List.finRange 6).map fun orientation => (kind, orientation)

@[simp] theorem windowClass_mem_triangleAllWindowClasses
    (state : CAPWindowClass) :
    state ∈ triangleAllWindowClasses := by
  rcases state with ⟨kind, orientation⟩
  simp only [triangleAllWindowClasses, List.mem_flatMap]
  refine ⟨kind, metaTile_mem_triangleMetaTiles kind, ?_⟩
  simp

/-- All occurrence edges leaving one oriented source class. -/
def triangleEdgesFromWindowClass
    (source : CAPWindowClass) : List CAPWindowEdge :=
  (List.finRange (substitutionWord source.1).length).map fun slot =>
    ⟨source, slot⟩

@[simp] theorem edge_mem_triangleEdgesFromWindowClass
    (edge : CAPWindowEdge) :
    edge ∈ triangleEdgesFromWindowClass (edgeSource edge) := by
  rcases edge with ⟨source, slot⟩
  simp [triangleEdgesFromWindowClass, edgeSource]

/-- The complete finite occurrence-edge alphabet, assembled without
`Fintype.elems` so the native computation has no noncomputable dependency. -/
def triangleAllWindowEdges : List CAPWindowEdge :=
  triangleAllWindowClasses.flatMap triangleEdgesFromWindowClass

@[simp] theorem edge_mem_triangleAllWindowEdges
    (edge : CAPWindowEdge) :
    edge ∈ triangleAllWindowEdges := by
  simp only [triangleAllWindowEdges, List.mem_flatMap]
  exact ⟨edgeSource edge,
    windowClass_mem_triangleAllWindowClasses (edgeSource edge),
    edge_mem_triangleEdgesFromWindowClass edge⟩

/-- Exact incoming edges of one current oriented window class. -/
def triangleIncomingEdges
    (target : CAPWindowClass) : List CAPWindowEdge :=
  triangleAllWindowEdges.filter fun edge =>
    edgeTarget edge = target

theorem edge_mem_triangleIncomingEdges
    (target : CAPWindowClass)
    (edge : CAPWindowEdge)
    (edgeTargetEq : edgeTarget edge = target) :
    edge ∈ triangleIncomingEdges target := by
  simp [triangleIncomingEdges, edgeTargetEq]

/-- All unequal same-target first-passage entries which already lie in the
sharp energy carrier. -/
def triangleForwardInitialStates :
    List CAPWindowContactState :=
  triangleAllWindowEdges.flatMap fun leftEdge =>
    triangleAllWindowEdges.filterMap fun rightEdge =>
      let state :=
        carryState (descendShift 0 leftEdge rightEdge)
          (edgeSource leftEdge) (edgeSource rightEdge)
      if edgeTarget leftEdge = edgeTarget rightEdge ∧
          leftEdge ≠ rightEdge ∧ CarryEnergyBound state.shift then
        some state
      else
        none

theorem firstState_mem_triangleForwardInitialStates
    (leftEdge rightEdge : CAPWindowEdge)
    (sameTarget : edgeTarget leftEdge = edgeTarget rightEdge)
    (different : leftEdge ≠ rightEdge)
    (inside :
      CarryEnergyBound (descendShift 0 leftEdge rightEdge)) :
    carryState (descendShift 0 leftEdge rightEdge)
        (edgeSource leftEdge) (edgeSource rightEdge) ∈
      triangleForwardInitialStates := by
  have insideState :
      CarryEnergyBound
        (carryState (descendShift 0 leftEdge rightEdge)
          (edgeSource leftEdge) (edgeSource rightEdge)).shift := by
    exact inside
  simp only [triangleForwardInitialStates, List.mem_flatMap]
  refine ⟨leftEdge, edge_mem_triangleAllWindowEdges leftEdge, ?_⟩
  simp only [List.mem_filterMap]
  refine ⟨rightEdge, edge_mem_triangleAllWindowEdges rightEdge, ?_⟩
  simp [sameTarget, different, insideState]

/-- Energy-admissible descendants of one nonterminal first-passage state. -/
def triangleForwardChildren
    (parent : CAPWindowContactState) :
    List CAPWindowContactState :=
  if parent.left = f0WindowClass ∨
      parent.right = f0WindowClass then
    []
  else
    (triangleIncomingEdges parent.left).flatMap fun leftEdge =>
      (triangleIncomingEdges parent.right).filterMap fun rightEdge =>
        let child :=
          carryState
            (descendShift parent.shift leftEdge rightEdge)
            (edgeSource leftEdge) (edgeSource rightEdge)
        if CarryEnergyBound child.shift then some child else none

theorem child_mem_triangleForwardChildren
    (parentShift : CAPCoeff)
    (parentLeft parentRight : CAPWindowClass)
    (leftEdge : IncomingEdge parentLeft)
    (rightEdge : IncomingEdge parentRight)
    (parent_left_ne : parentLeft ≠ f0WindowClass)
    (parent_right_ne : parentRight ≠ f0WindowClass)
    (inside :
      CarryEnergyBound
        (descendShift parentShift leftEdge.1 rightEdge.1)) :
    carryState
        (descendShift parentShift leftEdge.1 rightEdge.1)
        (edgeSource leftEdge.1) (edgeSource rightEdge.1) ∈
      triangleForwardChildren
        (carryState parentShift parentLeft parentRight) := by
  have insideState :
      CarryEnergyBound
        (carryState
          (descendShift parentShift leftEdge.1 rightEdge.1)
          (edgeSource leftEdge.1) (edgeSource rightEdge.1)).shift := by
    exact inside
  simp only [triangleForwardChildren]
  have nonterminal :
      ¬ (parentLeft = f0WindowClass ∨
        parentRight = f0WindowClass) := by
    simp [parent_left_ne, parent_right_ne]
  simp only [carryState, nonterminal, if_false,
    List.mem_flatMap]
  refine ⟨leftEdge.1, ?_, ?_⟩
  · apply edge_mem_triangleIncomingEdges
    exact leftEdge.2
  · simp only [List.mem_filterMap]
    refine ⟨rightEdge.1, ?_, ?_⟩
    · apply edge_mem_triangleIncomingEdges
      exact rightEdge.2
    · simp [insideState]

/-- One inflationary forward closure step. -/
def triangleForwardClosureStep
    (states : Std.HashSet CAPWindowContactState) :
    Std.HashSet CAPWindowContactState :=
  states.fold
    (fun accumulated parent =>
      accumulated.insertMany (triangleForwardChildren parent))
    states

/-- Forward closure after the requested number of expansions. -/
def triangleForwardSeedSet :
    Std.HashSet CAPWindowContactState :=
  (∅ : Std.HashSet CAPWindowContactState).insertMany
    triangleForwardInitialStates

def triangleForwardClosureAt :
    ℕ → Std.HashSet CAPWindowContactState
  | 0 => triangleForwardSeedSet
  | rounds + 1 =>
      triangleForwardClosureStep (triangleForwardClosureAt rounds)

/-- The exact first-passage energy table. -/
def triangleForwardEnergyTable :
    Std.HashSet CAPWindowContactState :=
  triangleForwardClosureAt 6

theorem mem_triangleForwardFold_of_mem
    (items : List CAPWindowContactState)
    (initial : Std.HashSet CAPWindowContactState)
    {state : CAPWindowContactState}
    (member : state ∈ initial) :
    state ∈
      items.foldl
        (fun accumulated parent =>
          accumulated.insertMany (triangleForwardChildren parent))
        initial := by
  induction items generalizing initial with
  | nil => exact member
  | cons head tail inductionHypothesis =>
      apply inductionHypothesis
      exact Std.HashSet.mem_insertMany_of_mem member

theorem mem_triangleForwardFold_of_child
    (items : List CAPWindowContactState)
    (initial : Std.HashSet CAPWindowContactState)
    {parent child : CAPWindowContactState}
    (parentMember : parent ∈ items)
    (childMember : child ∈ triangleForwardChildren parent) :
    child ∈
      items.foldl
        (fun accumulated current =>
          accumulated.insertMany (triangleForwardChildren current))
        initial := by
  induction items generalizing initial with
  | nil => simp at parentMember
  | cons head tail inductionHypothesis =>
      simp only [List.mem_cons] at parentMember
      rcases parentMember with rfl | parentMember
      · exact
          mem_triangleForwardFold_of_mem tail
            (initial.insertMany (triangleForwardChildren parent))
            ((Std.HashSet.mem_insertMany_list
              (m := initial)
              (l := triangleForwardChildren parent)
              (k := child)).2
              (Or.inr (by simpa using childMember)))
      · exact inductionHypothesis
          (initial := initial.insertMany
            (triangleForwardChildren head)) parentMember

theorem mem_triangleForwardClosureStep_of_mem
    {states : Std.HashSet CAPWindowContactState}
    {state : CAPWindowContactState}
    (member : state ∈ states) :
    state ∈ triangleForwardClosureStep states := by
  rw [triangleForwardClosureStep,
    Std.HashSet.fold_eq_foldl_toList]
  exact mem_triangleForwardFold_of_mem _ _ member

theorem mem_triangleForwardClosureStep_of_child
    {states : Std.HashSet CAPWindowContactState}
    {parent child : CAPWindowContactState}
    (parentMember : parent ∈ states)
    (childMember : child ∈ triangleForwardChildren parent) :
    child ∈ triangleForwardClosureStep states := by
  rw [triangleForwardClosureStep,
    Std.HashSet.fold_eq_foldl_toList]
  apply mem_triangleForwardFold_of_child
  · exact (Std.HashSet.mem_toList
      (m := states) (k := parent)).2 parentMember
  · exact childMember

theorem mem_triangleForwardClosureAt_of_seed
    {state : CAPWindowContactState}
    (member : state ∈ triangleForwardSeedSet) :
    ∀ rounds, state ∈ triangleForwardClosureAt rounds := by
  intro rounds
  induction rounds with
  | zero => exact member
  | succ rounds inductionHypothesis =>
      exact mem_triangleForwardClosureStep_of_mem
        inductionHypothesis

theorem mem_triangleForwardEnergyTable_of_initial
    {state : CAPWindowContactState}
    (member : state ∈ triangleForwardInitialStates) :
    state ∈ triangleForwardEnergyTable := by
  apply mem_triangleForwardClosureAt_of_seed
  exact (Std.HashSet.mem_insertMany_list
    (m := (∅ : Std.HashSet CAPWindowContactState))
    (l := triangleForwardInitialStates)
    (k := state)).2 (Or.inr member)

/-! ## Native fixed-point facts and symbolic extraction -/

/-- The exact forward table is saturated after six proper expansions. -/
theorem triangleForwardEnergyTable_fixed_beq :
    @BEq.beq (Std.HashSet CAPWindowContactState)
        Std.HashSet.instBEq
        (triangleForwardClosureStep triangleForwardEnergyTable)
        triangleForwardEnergyTable = true := by
  native_decide

theorem triangleForwardEnergyTable_fixed :
    Std.HashSet.Equiv
      (triangleForwardClosureStep triangleForwardEnergyTable)
      triangleForwardEnergyTable :=
  Std.HashSet.equiv_of_beq triangleForwardEnergyTable_fixed_beq

/-- Auditable exact table cardinality. -/
theorem triangleForwardEnergyTable_size :
    triangleForwardEnergyTable.size = 1068046 := by
  native_decide

/-- Boolean terminal predicate used only by the finite table audit. -/
def triangleTerminalGoodAt
    (state : CAPWindowContactState) : Bool :=
  if state.left = f0WindowClass ∨
      state.right = f0WindowClass then
    triangleGapExactBool state
  else
    true

def triangleForwardEnergyTableTerminalGood : Bool :=
  triangleForwardEnergyTable.toList.all triangleTerminalGoodAt

/-- Every terminal member of the million-state table has an exact native
triangle separation. -/
theorem triangleForwardEnergyTableTerminalGood_eq_true :
    triangleForwardEnergyTableTerminalGood = true := by
  native_decide

theorem triangle_gap_of_mem_triangleForwardEnergyTable_terminal
    (state : CAPWindowContactState)
    (member : state ∈ triangleForwardEnergyTable)
    (terminal : state.left = f0WindowClass ∨
      state.right = f0WindowClass) :
    triangleGapExactBool state = true := by
  have hall := (List.all_eq_true.mp
    triangleForwardEnergyTableTerminalGood_eq_true)
      state ((Std.HashSet.mem_toList
        (m := triangleForwardEnergyTable) (k := state)).2 member)
  simpa [triangleForwardEnergyTableTerminalGood,
    triangleTerminalGoodAt, terminal] using hall

theorem triangle_forward_closed
    (parentShift : CAPCoeff)
    (parentLeft parentRight : CAPWindowClass)
    (leftEdge : IncomingEdge parentLeft)
    (rightEdge : IncomingEdge parentRight)
    (parent_left_ne : parentLeft ≠ f0WindowClass)
    (parent_right_ne : parentRight ≠ f0WindowClass)
    (child_energy : CarryEnergyBound
      (descendShift parentShift leftEdge.1 rightEdge.1))
    (parent_mem :
      carryState parentShift parentLeft parentRight ∈
        triangleForwardEnergyTable) :
    carryState
        (descendShift parentShift leftEdge.1 rightEdge.1)
        (edgeSource leftEdge.1) (edgeSource rightEdge.1) ∈
      triangleForwardEnergyTable := by
  have child_mem := child_mem_triangleForwardChildren
    parentShift parentLeft parentRight leftEdge rightEdge
    parent_left_ne parent_right_ne child_energy
  have inStep := mem_triangleForwardClosureStep_of_child
    parent_mem child_mem
  exact triangleForwardEnergyTable_fixed.mem_iff.mp inStep

/-- Every reachable state which still has a bad terminal continuation occurs
in the saturated forward table. -/
theorem mem_triangleForwardEnergyTable_of_reachable_badCoreachable
    {shift : CAPCoeff}
    {left right : CAPWindowClass}
    (reachable : FirstPassageDivergentReachable shift left right)
    (coreachable : TriangleBadCoreachable shift left right) :
    carryState shift left right ∈ triangleForwardEnergyTable := by
  induction reachable with
  | first leftEdge rightEdge sameTarget different =>
      apply mem_triangleForwardEnergyTable_of_initial
      exact firstState_mem_triangleForwardInitialStates
        leftEdge rightEdge sameTarget different
        (triangleBad_joint_energy_le_833
          (FirstPassageDivergentReachable.first
            leftEdge rightEdge sameTarget different)
          coreachable)
  | @step parentShift parentLeft parentRight parentReachable
      parent_left_ne parent_right_ne leftEdge rightEdge
      inductionHypothesis =>
      have parentCoreachable :
          TriangleBadCoreachable
            parentShift parentLeft parentRight := by
        have ascended := TriangleBadCoreachable.step
          leftEdge rightEdge parent_left_ne parent_right_ne
          coreachable
        rw [ascendShift_descendShift] at ascended
        exact ascended
      have parentMem := inductionHypothesis parentCoreachable
      exact triangle_forward_closed
        parentShift parentLeft parentRight leftEdge rightEdge
        parent_left_ne parent_right_ne
        (triangleBad_joint_energy_le_833
          (FirstPassageDivergentReachable.step
            parentReachable parent_left_ne parent_right_ne
            leftEdge rightEdge)
          coreachable)
        parentMem

/-- Unconditional all-depth exact three-normal terminal separation. -/
theorem triangleGapExactBool_of_firstPassage_terminal
    {shift : CAPCoeff}
    {left right : CAPWindowClass}
    (reachable : FirstPassageDivergentReachable shift left right)
    (terminal : left = f0WindowClass ∨ right = f0WindowClass) :
    triangleGapExactBool (carryState shift left right) = true := by
  by_contra notGap
  have bad :
      triangleGapExactBool (carryState shift left right) = false :=
    Bool.eq_false_of_not_eq_true notGap
  have coreachable : TriangleBadCoreachable shift left right := by
    rcases terminal with leftTerminal | rightTerminal
    · subst left
      exact TriangleBadCoreachable.terminal_left shift right bad
    · subst right
      exact TriangleBadCoreachable.terminal_right shift left bad
  have member :=
    mem_triangleForwardEnergyTable_of_reachable_badCoreachable
      reachable coreachable
  have good :=
    triangle_gap_of_mem_triangleForwardEnergyTable_terminal
      (carryState shift left right) member terminal
  simp [bad] at good

end

-/

end EEPRH.HatHull.CAPFWindowFirstPassageTriangleBadStateTable
