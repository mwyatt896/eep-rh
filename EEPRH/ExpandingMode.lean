import EEPRH.GlobalEEP

/-!
# Expanding hierarchy modes are incompatible with global EEP recovery

This is the algebraic contradiction at the center of the proposed EEP–RH
argument.  It is deliberately independent of the Riemann zeta function.
-/

namespace EEPRH

namespace GlobalEEPSystem

variable (S : GlobalEEPSystem)

/-- A real observable evaluated after recovery at hierarchy depth `J`. -/
noncomputable def recoveredAmplitude
    (observable : S.State → ℝ)
    (x : S.State)
    (J : ℕ) : ℝ :=
  observable (S.recoveredAt J x)

theorem recoveredAmplitude_eq
    (observable : S.State → ℝ)
    (x : S.State)
    (J : ℕ) :
    S.recoveredAmplitude observable x J = observable x := by
  exact S.observable_recoveredAt observable x J

/--
A nonzero recovered observable cannot be multiplied by a fixed hierarchy
factor other than one at each successive level.
-/
theorem expansion_factor_eq_one
    (observable : S.State → ℝ)
    (x : S.State)
    (q : ℝ)
    (hnonzero : observable x ≠ 0)
    (hstep :
      ∀ J : ℕ,
        S.recoveredAmplitude observable x (J + 1) =
          q * S.recoveredAmplitude observable x J) :
    q = 1 := by
  have h0 := hstep 0
  simp only [S.recoveredAmplitude_eq observable x] at h0
  apply mul_left_cancel₀ hnonzero
  calc
    observable x * q = q * observable x := mul_comm _ _
    _ = observable x := h0.symm
    _ = observable x * 1 := (mul_one _).symm

/-- In particular, a nonzero recovered mode cannot have factor `q > 1`. -/
theorem no_expanding_recovered_mode
    (observable : S.State → ℝ)
    (x : S.State)
    (q : ℝ)
    (hnonzero : observable x ≠ 0)
    (hq : 1 < q)
    (hstep :
      ∀ J : ℕ,
        S.recoveredAmplitude observable x (J + 1) =
          q * S.recoveredAmplitude observable x J) :
    False := by
  have hq_one : q = 1 :=
    S.expansion_factor_eq_one observable x q hnonzero hstep
  exact (ne_of_gt hq) hq_one

end GlobalEEPSystem

end EEPRH
