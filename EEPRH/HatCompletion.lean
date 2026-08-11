import EEPRH.HatChirality

/-!
# Completed local-to-global Einstein arithmetic

This file identifies the concrete p-adic Hat coefficient tower with the
generic scale-indexed EEP and branch interfaces.  It also formalizes the
precise local/global observation relation:

* equality at one outer precision forces equality at every inner precision;
* equality at every finite precision is equality of completed states; and
* Fold, conjugation, inflation, and deflation preserve finite observational
  agreement.

No analytic or cryptographic assumptions occur here.
-/

namespace EEPRH
namespace Hat

/-- Regard a concrete p-adic Hat value as a generic inverse-limit value. -/
def padicStateToSemanticState
    (p : ℕ)
    (x : PadicState p) :
    (padicScaleArithmetic p).SemanticState where
  value := x.residue
  projective := x.compatible

/-- Recover the concrete p-adic value from the generic inverse-limit value. -/
def semanticStateToPadicState
    (p : ℕ)
    (x : (padicScaleArithmetic p).SemanticState) :
    PadicState p where
  residue := x.value
  compatible := x.projective

/-- The concrete and generic inverse-limit formulations are equivalent. -/
def padicStateEquivSemanticState
    (p : ℕ) :
    PadicState p ≃ (padicScaleArithmetic p).SemanticState where
  toFun := padicStateToSemanticState p
  invFun := semanticStateToPadicState p
  left_inv x := by
    apply PadicState.ext
    rfl
  right_inv x := by
    apply ScaleIndexedEEPArithmetic.SemanticState.ext
    rfl

/-- The semantic state read from the corresponding branch is the same state. -/
theorem branchState_padicStateEquivBranch
    (p : ℕ)
    (x : PadicState p) :
    (padicScaleArithmetic p).branchState
        (padicStateEquivBranch p x) =
      padicStateToSemanticState p x := by
  apply ScaleIndexedEEPArithmetic.SemanticState.ext
  rfl

/-- Pointwise p-adic multiplication is generic inverse-limit composition. -/
theorem semanticState_mul
    (p : ℕ)
    (x y : PadicState p) :
    padicStateToSemanticState p (PadicState.mul x y) =
      (padicScaleArithmetic p).opState
        (padicStateToSemanticState p x)
        (padicStateToSemanticState p y) := by
  apply ScaleIndexedEEPArithmetic.SemanticState.ext
  rfl

/-- Branch Fold realizes multiplication of complete p-adic Hat states. -/
theorem branchState_fold_padic
    (p : ℕ)
    (x y : PadicState p) :
    (padicScaleArithmetic p).branchState
        ((padicScaleArithmetic p).foldBranch
          (padicStateEquivBranch p x)
          (padicStateEquivBranch p y)) =
      padicStateToSemanticState p (PadicState.mul x y) := by
  rw [ScaleIndexedEEPArithmetic.branchState_foldBranch]
  exact (semanticState_mul p x y).symm

/--
Two completed p-adic Hat values are indistinguishable through a declared
finite precision.
-/
def SameThrough
    (cutoff : ℕ)
    {p : ℕ}
    (x y : PadicState p) :
    Prop :=
  ∀ depth : ℕ, depth ≤ cutoff →
    x.residue depth = y.residue depth

/-- Equality at the outer precision determines all inner observations. -/
theorem sameThrough_of_residue_eq
    {p cutoff : ℕ}
    {x y : PadicState p}
    (h : x.residue cutoff = y.residue cutoff) :
    SameThrough cutoff x y := by
  intro depth hdepth
  calc
    x.residue depth =
        reduce p hdepth (x.residue cutoff) := by
      exact (x.compatible hdepth).symm
    _ = reduce p hdepth (y.residue cutoff) := by rw [h]
    _ = y.residue depth :=
      y.compatible hdepth

/-- Local agreement is monotone when the observation radius shrinks. -/
theorem SameThrough.mono
    {p inner outer : ℕ}
    {x y : PadicState p}
    (h : SameThrough outer x y)
    (hio : inner ≤ outer) :
    SameThrough inner x y := by
  intro depth hdepth
  exact h depth (hdepth.trans hio)

/-- Agreement at every finite precision is equality of global states. -/
theorem eq_of_sameThrough_all
    {p : ℕ}
    {x y : PadicState p}
    (h : ∀ cutoff : ℕ, SameThrough cutoff x y) :
    x = y := by
  apply PadicState.ext
  funext depth
  exact h depth depth (le_refl depth)

/-- Fold preserves local observational agreement. -/
theorem SameThrough.mul
    {p cutoff : ℕ}
    {x x' y y' : PadicState p}
    (hx : SameThrough cutoff x x')
    (hy : SameThrough cutoff y y') :
    SameThrough cutoff
      (PadicState.mul x y)
      (PadicState.mul x' y') := by
  intro depth hdepth
  change
    x.residue depth * y.residue depth =
      x'.residue depth * y'.residue depth
  rw [hx depth hdepth, hy depth hdepth]

/-- Addition preserves local observational agreement. -/
theorem SameThrough.add
    {p cutoff : ℕ}
    {x x' y y' : PadicState p}
    (hx : SameThrough cutoff x x')
    (hy : SameThrough cutoff y y') :
    SameThrough cutoff
      (PadicState.add x y)
      (PadicState.add x' y') := by
  intro depth hdepth
  change
    x.residue depth + y.residue depth =
      x'.residue depth + y'.residue depth
  rw [hx depth hdepth, hy depth hdepth]

/-- Conjugation preserves local observational agreement. -/
theorem SameThrough.conjugate
    {p cutoff : ℕ}
    {x y : PadicState p}
    (h : SameThrough cutoff x y) :
    SameThrough cutoff
      (PadicState.conjugate x)
      (PadicState.conjugate y) := by
  intro depth hdepth
  change conj (x.residue depth) = conj (y.residue depth)
  rw [h depth hdepth]

/-- Inflation preserves local observational agreement. -/
theorem SameThrough.inflate
    {p cutoff : ℕ}
    {x y : PadicState p}
    (h : SameThrough cutoff x y) :
    SameThrough cutoff
      (PadicState.inflate x)
      (PadicState.inflate y) := by
  exact (SameThrough.mul (x := PadicState.etaState p)
    (x' := PadicState.etaState p) (y := x) (y' := y)
    (fun _ _ => rfl) h)

/-- Deflation preserves local observational agreement. -/
theorem SameThrough.deflate
    {p cutoff : ℕ}
    {x y : PadicState p}
    (h : SameThrough cutoff x y) :
    SameThrough cutoff
      (PadicState.deflate x)
      (PadicState.deflate y) := by
  intro depth hdepth
  change
    etaInv * x.residue depth =
      etaInv * y.residue depth
  rw [h depth hdepth]

end Hat
end EEPRH
