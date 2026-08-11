import EEPRH.HatHull.CAPFWindowRenewalCounts

/-!
# Exact cardinality of `F⁰` first-passage words

The renewal recurrence is defined as an integral transition count on the
twenty-four oriented CAP window classes.  The geometric first-return union,
however, is indexed by the dependent type `CAPF0FirstPassageWord`.

This file constructs that dependent type as an explicit finite type at every
fixed depth and proves that its cardinality is exactly the corresponding
coordinate of the renewal transition.  In particular, the number of
depth-`n` first-return words to `F⁰` is exactly
`firstReturnCountAtDepth n`.

The proof is structural.  It does not enumerate a cutoff or use native
evaluation.
-/

namespace EEPRH
namespace HatHull
namespace CAPFWindowFirstReturnCounting

open CAPInternalWindowIFS
open CAPFWindowFirstReturn

structure PassageOneCode (initial : CAPWindowClass) where
  edge : CAPWindowEdge
  target_eq : edgeTarget edge = initial
  source_eq : edgeSource edge = f0WindowClass

structure PassageStepCode
    (depth : ℕ) (initial : CAPWindowClass) where
  edge : CAPWindowEdge
  next : CAPWindowClass
  target_eq : edgeTarget edge = initial
  source_eq : edgeSource edge = next
  next_ne_f0 : next ≠ f0WindowClass
  tail : CAPF0FirstPassageWord (depth + 1) next

abbrev IncomingNonF0 (initial : CAPWindowClass) :=
  { edge : CAPWindowEdge //
    edgeTarget edge = initial ∧
    edgeSource edge ≠ f0WindowClass }

abbrev PassageStepSigma
    (depth : ℕ) (initial : CAPWindowClass) :=
  Σ edge : IncomingNonF0 initial,
    CAPF0FirstPassageWord (depth + 1)
      (edgeSource edge.1)

def passageStepCodeEquivSigma
    (depth : ℕ) (initial : CAPWindowClass) :
    PassageStepCode depth initial ≃
      PassageStepSigma depth initial where
  toFun code := by
    rcases code with
      ⟨edge, next, target, source, ne, tail⟩
    cases source
    exact ⟨⟨edge, target, ne⟩, tail⟩
  invFun code :=
    ⟨code.1.1, edgeSource code.1.1,
      code.1.2.1, rfl, code.1.2.2, code.2⟩
  left_inv := by
    intro code
    rcases code with
      ⟨edge, next, target, source, ne, tail⟩
    cases source
    rfl
  right_inv := by
    intro code
    rcases code with ⟨⟨edge, target, ne⟩, tail⟩
    rfl

def passageZeroEquiv
    (initial : CAPWindowClass) :
    CAPF0FirstPassageWord 0 initial ≃ Empty where
  toFun word := by cases word
  invFun impossible := nomatch impossible
  left_inv word := by cases word
  right_inv impossible := nomatch impossible

def passageOneEncode
    {initial : CAPWindowClass} :
    CAPF0FirstPassageWord 1 initial →
      PassageOneCode initial
  | .finish edge target source =>
      ⟨edge, target, source⟩
  | .step edge target source ne tail => by
      cases tail

def passageOneDecode
    {initial : CAPWindowClass} :
    PassageOneCode initial →
      CAPF0FirstPassageWord 1 initial
  | ⟨edge, target, source⟩ =>
      .finish edge target source

def passageOneEquiv
    (initial : CAPWindowClass) :
    CAPF0FirstPassageWord 1 initial ≃
      PassageOneCode initial where
  toFun := passageOneEncode
  invFun := passageOneDecode
  left_inv := by
    intro word
    cases word with
    | finish =>
        simp [passageOneDecode, passageOneEncode]
    | step edge target source ne tail => cases tail
  right_inv := by
    intro code
    rcases code with ⟨edge, target, source⟩
    rfl

def passageOneCodeEquivSubtype
    (initial : CAPWindowClass) :
    PassageOneCode initial ≃
      { edge : CAPWindowEdge //
        edgeTarget edge = initial ∧
        edgeSource edge = f0WindowClass } where
  toFun code :=
    ⟨code.edge, code.target_eq, code.source_eq⟩
  invFun edge :=
    ⟨edge.1, edge.2.1, edge.2.2⟩
  left_inv := by intro code; cases code; rfl
  right_inv := by intro edge; cases edge; rfl

noncomputable instance
    (initial : CAPWindowClass) :
    Fintype (PassageOneCode initial) :=
  Fintype.ofEquiv
    { edge : CAPWindowEdge //
      edgeTarget edge = initial ∧
      edgeSource edge = f0WindowClass }
    (passageOneCodeEquivSubtype initial).symm

def passageStepEncode
    {depth : ℕ} {initial : CAPWindowClass} :
    CAPF0FirstPassageWord (depth + 2) initial →
      PassageStepCode depth initial
  | .step edge target source ne tail =>
      ⟨edge, _, target, source, ne, tail⟩

def passageStepDecode
    {depth : ℕ} {initial : CAPWindowClass} :
    PassageStepCode depth initial →
      CAPF0FirstPassageWord (depth + 2) initial
  | ⟨edge, _next, target, source, ne, tail⟩ =>
      .step edge target source ne tail

def passageStepEquiv
    (depth : ℕ) (initial : CAPWindowClass) :
    CAPF0FirstPassageWord (depth + 2) initial ≃
      PassageStepCode depth initial where
  toFun := passageStepEncode
  invFun := passageStepDecode
  left_inv := by
    intro word
    cases word
    rfl
  right_inv := by
    intro code
    cases code
    rfl

@[instance_reducible] noncomputable def passageFintype :
    (depth : ℕ) → (initial : CAPWindowClass) →
      Fintype (CAPF0FirstPassageWord depth initial)
  | 0, initial =>
      Fintype.ofEquiv Empty
        (passageZeroEquiv initial).symm
  | 1, initial =>
      by
        classical
        exact Fintype.ofEquiv (PassageOneCode initial)
          (passageOneEquiv initial).symm
  | depth + 2, initial => by
      letI (next : CAPWindowClass) :
          Fintype
            (CAPF0FirstPassageWord (depth + 1) next) :=
        passageFintype (depth + 1) next
      classical
      letI : Fintype (PassageStepCode depth initial) := by
        exact Fintype.ofEquiv
          (PassageStepSigma depth initial)
          (passageStepCodeEquivSigma depth initial).symm
      exact Fintype.ofEquiv
        (PassageStepCode depth initial)
        (passageStepEquiv depth initial).symm

noncomputable instance
    (depth : ℕ) (initial : CAPWindowClass) :
    Fintype (CAPF0FirstPassageWord depth initial) :=
  passageFintype depth initial

noncomputable def passageCardInt
    (depth : ℕ) (initial : CAPWindowClass) : ℤ :=
  Fintype.card
    (CAPF0FirstPassageWord depth initial)

theorem passageCardInt_zero
    (initial : CAPWindowClass) :
    passageCardInt 0 initial = 0 := by
  change
    (Fintype.card
      (CAPF0FirstPassageWord 0 initial) : ℤ) = 0
  rw [Fintype.card_congr (passageZeroEquiv initial)]
  simp

theorem passageCardInt_one
    (initial : CAPWindowClass) :
    passageCardInt 1 initial =
      CAPFWindowRenewalCounts.renewalTerminalVector initial := by
  classical
  unfold passageCardInt
  rw [Fintype.card_congr (passageOneEquiv initial)]
  rw [Fintype.card_congr
    (passageOneCodeEquivSubtype initial)]
  rw [Fintype.card_subtype]
  simp [CAPFWindowRenewalCounts.renewalTerminalVector]

theorem passageCardInt_succ_succ
    (depth : ℕ)
    (initial : CAPWindowClass) :
    passageCardInt (depth + 2) initial =
      CAPFWindowRenewalCounts.renewalTransition
        (fun state =>
          passageCardInt (depth + 1) state)
        initial := by
  classical
  letI : Fintype (PassageStepCode depth initial) :=
    Fintype.ofEquiv
      (PassageStepSigma depth initial)
      (passageStepCodeEquivSigma depth initial).symm
  unfold passageCardInt
  rw [Fintype.card_congr
    (passageStepEquiv depth initial)]
  rw [Fintype.card_congr
    (passageStepCodeEquivSigma depth initial)]
  rw [Fintype.card_sigma]
  unfold CAPFWindowRenewalCounts.renewalTransition
  simp only [Nat.cast_sum]
  rw [← Finset.sum_subtype
    (Finset.univ.filter fun edge : CAPWindowEdge =>
      edgeTarget edge = initial ∧
      edgeSource edge ≠ f0WindowClass)
    (by simp)
    (fun edge : CAPWindowEdge =>
      (Fintype.card
        (CAPF0FirstPassageWord (depth + 1)
          (edgeSource edge)) : ℤ))]
  simp only [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro edge _
  by_cases htarget : edgeTarget edge = initial <;>
    by_cases hsource :
      edgeSource edge = f0WindowClass <;>
    simp [htarget, hsource]

theorem renewalPassageVector_succ_local
    (depth : ℕ) :
    CAPFWindowRenewalCounts.renewalPassageVector
        (depth + 1) =
      CAPFWindowRenewalCounts.renewalTransitionHom
        (CAPFWindowRenewalCounts.renewalPassageVector
          depth) := by
  unfold CAPFWindowRenewalCounts.renewalPassageVector
  rw [pow_succ']
  rfl

theorem passageCardInt_eq_renewalPassageVector
    (depth : ℕ)
    (initial : CAPWindowClass) :
    passageCardInt (depth + 1) initial =
      CAPFWindowRenewalCounts.renewalPassageVector
        depth initial := by
  induction depth generalizing initial with
  | zero =>
      simpa [CAPFWindowRenewalCounts.renewalPassageVector]
        using passageCardInt_one initial
  | succ depth inductionHypothesis =>
      rw [show depth + 1 + 1 = depth + 2 by omega,
        passageCardInt_succ_succ]
      have vectorEquality :
          (fun state =>
            passageCardInt (depth + 1) state) =
            CAPFWindowRenewalCounts.renewalPassageVector
              depth :=
        funext inductionHypothesis
      rw [vectorEquality]
      rw [renewalPassageVector_succ_local]
      rfl

theorem passageCardInt_f0_eq_firstReturnCountAtDepth
    (depth : ℕ) :
    passageCardInt depth f0WindowClass =
      CAPFWindowRenewalCounts.firstReturnCountAtDepth
        depth := by
  cases depth with
  | zero =>
      rw [passageCardInt_zero]
      rfl
  | succ depth =>
      simpa [CAPFWindowRenewalCounts.firstReturnCountAtDepth,
        CAPFWindowRenewalCounts.firstReturnCount]
        using
          passageCardInt_eq_renewalPassageVector
            depth f0WindowClass

end CAPFWindowFirstReturnCounting
end HatHull
end EEPRH
