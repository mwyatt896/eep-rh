import EEPRH.HatHull.CAPFWindowFirstPassageTriangleBadStateTable

/-!
# Inverting the native triangle-support coordinates

The reverse bad-state table controls three exact support functionals.  This
module records the purely algebraic bridge from two of those functionals to
the two contracting Minkowski coordinates.  No finite-state computation is
used here.

Writing `q = eta_-`, `x` for the real contracting channel and `y` for the
xi contracting channel, the zeroth and second native supports are

`s0 = (3q - 2)x - y`,
`s2 = x + (3q - 1)y`.

Their determinant is `6q^2`, using `q^2 = 3q - 1`.  Exact support bounds
`|s0|, |s2| < 3` therefore force `|x|, |y| < 7`.
-/

namespace EEPRH.HatHull.CAPFWindowFirstPassageTriangleSupportInverse

open CAPReturnFourierModule
open CAPMinkowskiTorus
open CAPInternalHierarchyPhase
open CAPFWindowCollisionCarryBounds
open CAPFWindowFirstPassageTriangleBadStateTable
open AnalyticEEP.NativeHatFrequencyModule

noncomputable section

/-! ## A rational lower enclosure for the contracting Hat unit -/

/-- A slightly sharper rational lower bound than `3/8 < eta_-`.

The constant `17/45` is exactly what is needed by the second inverse row.
It follows solely from `eta_-^2 - 3 eta_- + 1 = 0` and selection of the
contracting root in `(0,1)`.
-/
theorem seventeen_forty_fifths_lt_etaConjReal :
    (17 : ℝ) / 45 < etaConjReal := by
  nlinarith [etaConjReal_relation, etaConjReal_pos,
    etaConjReal_lt_one]

/-! ## Exact inverse identities -/

/-- The first row of the inverse native-support transform. -/
theorem six_etaConjReal_sq_mul_realCoordinate_eq
    (coefficient : CAPCoeff) :
    6 * etaConjReal ^ 2 *
          contractingCoordinate (capRealFrequency coefficient) =
      (3 * etaConjReal - 1) *
          etaPairReal (shiftSupportPair 0 coefficient) +
        etaPairReal (shiftSupportPair 2 coefficient) := by
  rw [etaPairReal_shiftSupport_zero_eq,
    etaPairReal_shiftSupport_two_eq]
  linear_combination
    (-3 * contractingCoordinate (capRealFrequency coefficient)) *
      etaConjReal_relation

/-- The second row of the inverse native-support transform. -/
theorem six_etaConjReal_sq_mul_xiCoordinate_eq
    (coefficient : CAPCoeff) :
    6 * etaConjReal ^ 2 *
          contractingCoordinate (capXiFrequency coefficient) =
      -etaPairReal (shiftSupportPair 0 coefficient) +
        (3 * etaConjReal - 2) *
          etaPairReal (shiftSupportPair 2 coefficient) := by
  rw [etaPairReal_shiftSupport_zero_eq,
    etaPairReal_shiftSupport_two_eq]
  linear_combination
    (-3 * contractingCoordinate (capXiFrequency coefficient)) *
      etaConjReal_relation

/-! ## Support bounds imply channel bounds -/

/-- Two native support bounds control the real contracting channel. -/
theorem abs_contractingCoordinate_capReal_lt_seven_of_shiftSupport
    (coefficient : CAPCoeff)
    (hzero :
      |etaPairReal (shiftSupportPair 0 coefficient)| < 3)
    (htwo :
      |etaPairReal (shiftSupportPair 2 coefficient)| < 3) :
    |contractingCoordinate (capRealFrequency coefficient)| < 7 := by
  rw [abs_lt] at hzero htwo ⊢
  let q : ℝ := etaConjReal
  let x : ℝ := contractingCoordinate (capRealFrequency coefficient)
  let s0 : ℝ := etaPairReal (shiftSupportPair 0 coefficient)
  let s2 : ℝ := etaPairReal (shiftSupportPair 2 coefficient)
  have hq : 0 < q := by
    simpa [q] using etaConjReal_pos
  have hqSq : 0 < q ^ 2 := sq_pos_of_pos hq
  have hs0Upper : 0 < q ^ 2 * (3 - s0) :=
    mul_pos hqSq (sub_pos.mpr hzero.2)
  have hs0Lower : 0 < q ^ 2 * (s0 + 3) :=
    mul_pos hqSq (by linarith [hzero.1])
  have inverse :
      6 * q ^ 2 * x = (3 * q - 1) * s0 + s2 := by
    simpa [q, x, s0, s2] using
      six_etaConjReal_sq_mul_realCoordinate_eq coefficient
  have relation : q ^ 2 - 3 * q + 1 = 0 := by
    simpa [q] using etaConjReal_relation
  have lower : (17 : ℝ) / 45 < q := by
    simpa [q] using seventeen_forty_fifths_lt_etaConjReal
  constructor <;> nlinarith

/-- Two native support bounds control the xi contracting channel. -/
theorem abs_contractingCoordinate_capXi_lt_seven_of_shiftSupport
    (coefficient : CAPCoeff)
    (hzero :
      |etaPairReal (shiftSupportPair 0 coefficient)| < 3)
    (htwo :
      |etaPairReal (shiftSupportPair 2 coefficient)| < 3) :
    |contractingCoordinate (capXiFrequency coefficient)| < 7 := by
  rw [abs_lt] at hzero htwo ⊢
  let q : ℝ := etaConjReal
  let y : ℝ := contractingCoordinate (capXiFrequency coefficient)
  let s0 : ℝ := etaPairReal (shiftSupportPair 0 coefficient)
  let s2 : ℝ := etaPairReal (shiftSupportPair 2 coefficient)
  have hc : 0 < 2 - 3 * q := by
    have upper : q < (2 : ℝ) / 5 := by
      simpa [q] using etaConjReal_lt_two_fifths
    linarith
  have hs2Upper : 0 < (2 - 3 * q) * (3 - s2) :=
    mul_pos hc (sub_pos.mpr htwo.2)
  have hs2Lower : 0 < (2 - 3 * q) * (s2 + 3) :=
    mul_pos hc (by linarith [htwo.1])
  have inverse :
      6 * q ^ 2 * y = -s0 + (3 * q - 2) * s2 := by
    simpa [q, y, s0, s2] using
      six_etaConjReal_sq_mul_xiCoordinate_eq coefficient
  have relation : q ^ 2 - 3 * q + 1 = 0 := by
    simpa [q] using etaConjReal_relation
  have lower : (17 : ℝ) / 45 < q := by
    simpa [q] using seventeen_forty_fifths_lt_etaConjReal
  constructor <;> nlinarith

/-- The generic algebraic inverse used by either terminal orientation. -/
theorem contractingCoordinates_lt_seven_of_shiftSupports
    (coefficient : CAPCoeff)
    (supports :
      ∀ direction : Fin 3,
        |etaPairReal (shiftSupportPair direction coefficient)| < 3) :
    |contractingCoordinate (capRealFrequency coefficient)| < 7 ∧
      |contractingCoordinate (capXiFrequency coefficient)| < 7 := by
  exact ⟨
    abs_contractingCoordinate_capReal_lt_seven_of_shiftSupport
      coefficient (supports 0) (supports 2),
    abs_contractingCoordinate_capXi_lt_seven_of_shiftSupport
      coefficient (supports 0) (supports 2)⟩

end

end EEPRH.HatHull.CAPFWindowFirstPassageTriangleSupportInverse
