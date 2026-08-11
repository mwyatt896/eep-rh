import EEPRH.EEPPrimeProduct

/-!
# Analytic freedom of the transparent EEP carrier

The exact transparent EEP carrier is algebraically universal on its ordinary
complex scalar line.  Every function `f : ℂ → ℂ` has the pointwise lift

`s ↦ ⟨complexLine (f s)⟩`,

and native `KCarrier.fold` lifts pointwise multiplication exactly.

This is a useful strength of the arithmetic, but it also gives a sharp
logical boundary.  Analyticity plus membership in the present carrier cannot
by itself force zeros onto the critical line: the entire function
`s ↦ s - 3 / 4` is a valid carrier-valued analytic state and vanishes at the
off-critical point `3 / 4`.

Nothing here concerns the distinguished completed Euler element `eepXi`.
Critical-line information for that special element must come from additional
Euler/spectral structure, not from transparent carrier closure alone.
-/

namespace EEPRH
namespace Hat

/-- Pointwise scalar-line lift of an arbitrary complex-valued function. -/
noncomputable def liftComplexFunction
    (f : ℂ → ℂ) :
    ℂ → KCarrier ℂ :=
  fun s ↦ ⟨complexLine (f s)⟩

@[simp]
theorem liftComplexFunction_coeff
    (f : ℂ → ℂ)
    (s : ℂ) :
    (liftComplexFunction f s).coeff = complexLine (f s) :=
  rfl

@[simp]
theorem liftComplexFunction_decode
    (f : ℂ → ℂ)
    (s : ℂ) :
    (liftComplexFunction f s).coeff.re = f s :=
  rfl

/-- The scalar-line lift is faithful: it loses no function values. -/
theorem liftComplexFunction_injective :
    Function.Injective liftComplexFunction := by
  intro f g h
  funext s
  have hs := congrFun h s
  have hc :
      (liftComplexFunction f s).coeff =
        (liftComplexFunction g s).coeff :=
    congrArg KCarrier.coeff hs
  have hr := congrArg QuadraticAlgebra.re hc
  simpa using hr

/--
Native fixed-carrier Fold is exactly pointwise multiplication after lifting.
-/
theorem fold_liftComplexFunction
    (f g : ℂ → ℂ)
    (s : ℂ) :
    KCarrier.fold
        (liftComplexFunction f s)
        (liftComplexFunction g s) =
      liftComplexFunction (fun z ↦ f z * g z) s := by
  apply KCarrier.ext
  rw [KCarrier.fold_coeff (by norm_num : (20 : ℂ) ≠ 0)]
  exact complexLine_mul (f s) (g s)

/-- Function-level form of pointwise Fold closure. -/
theorem pointwiseFold_liftComplexFunction
    (f g : ℂ → ℂ) :
    (fun s ↦
      KCarrier.fold
        (liftComplexFunction f s)
        (liftComplexFunction g s)) =
      liftComplexFunction (fun s ↦ f s * g s) := by
  funext s
  exact fold_liftComplexFunction f g s

/--
An analytic state of the transparent EEP carrier.  The equality field makes
the relation between its carrier-valued realization and decoded complex
function explicit.
-/
structure AnalyticCarrierState where
  value : ℂ → ℂ
  entire : Differentiable ℂ value
  carrier : ℂ → KCarrier ℂ
  carrier_coeff :
    ∀ s, (carrier s).coeff = complexLine (value s)

namespace AnalyticCarrierState

/-- Every entire complex function has a canonical transparent EEP lift. -/
noncomputable def lift
    (f : ℂ → ℂ)
    (hf : Differentiable ℂ f) :
    AnalyticCarrierState where
  value := f
  entire := hf
  carrier := liftComplexFunction f
  carrier_coeff := liftComplexFunction_coeff f

@[simp]
theorem lift_value
    (f : ℂ → ℂ)
    (hf : Differentiable ℂ f) :
    (lift f hf).value = f :=
  rfl

@[simp]
theorem lift_carrier
    (f : ℂ → ℂ)
    (hf : Differentiable ℂ f) :
    (lift f hf).carrier = liftComplexFunction f :=
  rfl

/-- Every analytic carrier state decodes exactly from its scalar line. -/
@[simp]
theorem carrier_decode
    (A : AnalyticCarrierState)
    (s : ℂ) :
    (A.carrier s).coeff.re = A.value s := by
  rw [A.carrier_coeff s]
  exact complexLine_re (A.value s)

/-- Native Fold of analytic states is their pointwise product. -/
noncomputable def fold
    (A B : AnalyticCarrierState) :
    AnalyticCarrierState where
  value := fun s ↦ A.value s * B.value s
  entire := A.entire.mul B.entire
  carrier := fun s ↦ KCarrier.fold (A.carrier s) (B.carrier s)
  carrier_coeff := by
    intro s
    rw [KCarrier.fold_coeff (by norm_num : (20 : ℂ) ≠ 0),
      A.carrier_coeff s, B.carrier_coeff s]
    exact complexLine_mul (A.value s) (B.value s)

@[simp]
theorem fold_value
    (A B : AnalyticCarrierState)
    (s : ℂ) :
    (fold A B).value s = A.value s * B.value s :=
  rfl

@[simp]
theorem fold_carrier
    (A B : AnalyticCarrierState)
    (s : ℂ) :
    (fold A B).carrier s =
      KCarrier.fold (A.carrier s) (B.carrier s) :=
  rfl

end AnalyticCarrierState

/-- A concrete point strictly to the right of the critical line. -/
noncomputable def offCriticalPoint : ℂ :=
  3 / 4

/-- The entire affine function with its zero at `offCriticalPoint`. -/
noncomputable def offCriticalLinearFunction (s : ℂ) : ℂ :=
  s - offCriticalPoint

theorem differentiable_offCriticalLinearFunction :
    Differentiable ℂ offCriticalLinearFunction := by
  unfold offCriticalLinearFunction
  fun_prop

/--
The affine counterexample as a bona fide analytic state on the exact EEP
carrier.
-/
noncomputable def offCriticalLinearState : AnalyticCarrierState :=
  AnalyticCarrierState.lift
    offCriticalLinearFunction
    differentiable_offCriticalLinearFunction

@[simp]
theorem offCriticalLinearState_value
    (s : ℂ) :
    offCriticalLinearState.value s =
      s - offCriticalPoint :=
  rfl

theorem offCriticalLinearState_zero :
    offCriticalLinearState.value offCriticalPoint = 0 := by
  simp

theorem offCriticalLinearState_carrier_zero :
    (offCriticalLinearState.carrier offCriticalPoint).coeff.re = 0 := by
  rw [AnalyticCarrierState.carrier_decode]
  exact offCriticalLinearState_zero

theorem offCriticalPoint_not_on_criticalLine :
    offCriticalPoint.re ≠ (1 / 2 : ℝ) := by
  norm_num [offCriticalPoint]

/--
The present transparent carrier arithmetic alone cannot imply that every zero
of every analytic carrier state lies on the critical line.

This does not refute, weaken, or characterize any claim about the special
Euler state.  It proves only that a critical-line theorem needs hypotheses
which distinguish that state from arbitrary analytic carrier lifts.
-/
theorem not_all_analyticCarrierState_zeros_critical :
    ¬∀ (A : AnalyticCarrierState) (s : ℂ),
      A.value s = 0 →
        s.re = (1 / 2 : ℝ) := by
  intro h
  exact offCriticalPoint_not_on_criticalLine
    (h offCriticalLinearState offCriticalPoint
      offCriticalLinearState_zero)

/--
Equivalent direct formulation in terms of the pointwise scalar-line lift:
entirety and transparent carrier membership do not universally locate zeros.
-/
theorem no_criticalLine_rule_from_entire_carrier_lift :
    ¬∀ (f : ℂ → ℂ),
      Differentiable ℂ f →
      ∀ s : ℂ,
        (liftComplexFunction f s).coeff.re = 0 →
          s.re = (1 / 2 : ℝ) := by
  intro h
  have hcritical :=
    h offCriticalLinearFunction
      differentiable_offCriticalLinearFunction
      offCriticalPoint
      (by
        rw [liftComplexFunction_decode]
        exact offCriticalLinearState_zero)
  exact offCriticalPoint_not_on_criticalLine hcritical

end Hat
end EEPRH
