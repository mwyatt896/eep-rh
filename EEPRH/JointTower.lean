import EEPRH.CriticalLine
import Mathlib.Tactic.Linarith

/-!
# Joint arithmetic--tiling towers

This file formalizes the finite-obstruction version of the proposed EEP
argument.  Arithmetic is part of each patch; it is not represented by an
unrestricted type attached after the geometric state has been admitted.

The definitions deliberately expose the two concrete constructions still
needed:

* a legal projective Euler patch tower; and
* a local detector turning every expanding mode into an illegal finite patch.
-/

namespace EEPRH

open Complex
open scoped ComplexConjugate

/-- A hierarchy of finite joint arithmetic--tiling patches. -/
structure JointPatchTower where
  Patch : ℕ → Type
  Legal : {J : ℕ} → Patch J → Prop
  restrict : {J : ℕ} → Patch (J + 1) → Patch J
  inflate : {J : ℕ} → Patch J → Patch (J + 1)
  restrict_inflate :
    ∀ {J : ℕ} (x : Patch J), restrict (inflate x) = x

namespace JointPatchTower

variable (X : JointPatchTower)

/-- One compatible branch through all finite hierarchy depths. -/
structure Branch where
  patch : (J : ℕ) → X.Patch J
  legal : ∀ J : ℕ, X.Legal (patch J)
  projective :
    ∀ J : ℕ, X.restrict (patch (J + 1)) = patch J

end JointPatchTower

/--
A projectively compatible realization of every point selected by
`IsRelevant`.  In the intended application `IsRelevant` is the predicate of
nontrivial Riemann-zeta zeros.
-/
structure JointEulerRealization
    (X : JointPatchTower)
    (IsRelevant : ℂ → Prop) where
  patch :
    ∀ ρ : ℂ, IsRelevant ρ → (J : ℕ) → X.Patch J
  legal :
    ∀ (ρ : ℂ) (hzero : IsRelevant ρ) (J : ℕ),
      X.Legal (patch ρ hzero J)
  projective :
    ∀ (ρ : ℂ) (hzero : IsRelevant ρ) (J : ℕ),
      X.restrict (patch ρ hzero (J + 1)) = patch ρ hzero J

namespace JointEulerRealization

variable
  {X : JointPatchTower}
  {IsRelevant : ℂ → Prop}
  (Z : JointEulerRealization X IsRelevant)

/-- Each realized point determines a legal branch through the joint tower. -/
def branchOf
    (ρ : ℂ)
    (hzero : IsRelevant ρ) :
    X.Branch where
  patch := Z.patch ρ hzero
  legal := Z.legal ρ hzero
  projective := Z.projective ρ hzero

end JointEulerRealization

/--
A zeta-independent detector for expanding hierarchy modes.  Its essential
content is finite: every multiplier `q > 1` eventually produces an illegal
joint patch.
-/
structure ExpandingModeDetector (X : JointPatchTower) where
  modePatch : (q : ℝ) → (J : ℕ) → X.Patch J
  forbidden :
    ∀ q : ℝ, 1 < q → ∃ J : ℕ, ¬ X.Legal (modePatch q J)

/--
The arithmetic bridge identifying the patch produced by an off-critical
exponent with the detector's expanding-mode patch.
-/
structure EulerModeBridge
    (X : JointPatchTower)
    (IsRelevant : ℂ → Prop)
    (Z : JointEulerRealization X IsRelevant)
    (D : ExpandingModeDetector X) where
  factor : ℂ → ℝ → ℝ
  factor_gt_one :
    ∀ (ρ : ℂ) (ω : ℝ),
      IsRelevant ρ →
      0 < ω →
      (1 / 2 : ℝ) + ω < ρ.re →
      1 < factor ρ ω
  identifies :
    ∀ (ρ : ℂ) (hzero : IsRelevant ρ) (ω : ℝ) (J : ℕ),
      Z.patch ρ hzero J = D.modePatch (factor ρ ω) J

namespace EulerModeBridge

variable
  {X : JointPatchTower}
  {IsRelevant : ℂ → Prop}
  {Z : JointEulerRealization X IsRelevant}
  {D : ExpandingModeDetector X}
  (B : EulerModeBridge X IsRelevant Z D)

include B

/-- At every positive offset, finite legality excludes a relevant point. -/
theorem zero_re_le_half_add
    (ρ : ℂ)
    (hzero : IsRelevant ρ)
    (ω : ℝ)
    (hω : 0 < ω) :
    ρ.re ≤ (1 / 2 : ℝ) + ω := by
  by_contra hnot
  have hright : (1 / 2 : ℝ) + ω < ρ.re := lt_of_not_ge hnot
  have hfactor : 1 < B.factor ρ ω :=
    B.factor_gt_one ρ ω hzero hω hright
  obtain ⟨J, hillegal⟩ := D.forbidden (B.factor ρ ω) hfactor
  apply hillegal
  rw [← B.identifies ρ hzero ω J]
  exact Z.legal ρ hzero J

/-- Letting the positive offset shrink gives the one-sided critical bound. -/
theorem zero_re_le_half
    (ρ : ℂ)
    (hzero : IsRelevant ρ) :
    ρ.re ≤ (1 / 2 : ℝ) := by
  by_contra hnot
  have hright : (1 / 2 : ℝ) < ρ.re := lt_of_not_ge hnot
  let ω : ℝ := (ρ.re - (1 / 2 : ℝ)) / 2
  have hω : 0 < ω := by
    dsimp [ω]
    linarith
  have hbound := B.zero_re_le_half_add ρ hzero ω hω
  dsimp [ω] at hbound
  linarith

/-- Reflection upgrades the finite-obstruction result to the critical line. -/
theorem criticalLineHypothesis
    (hreflect : HasCriticalReflection IsRelevant) :
    CriticalLineHypothesis IsRelevant := by
  intro ρ hzero
  have hupper : ρ.re ≤ (1 / 2 : ℝ) :=
    B.zero_re_le_half ρ hzero
  have hreflectedZero : IsRelevant (1 - conj ρ) :=
    hreflect ρ hzero
  have hreflectedUpper :
      (1 - conj ρ).re ≤ (1 / 2 : ℝ) :=
    B.zero_re_le_half (1 - conj ρ) hreflectedZero
  simp only [sub_re, one_re, conj_re] at hreflectedUpper
  linarith

end EulerModeBridge

end EEPRH
