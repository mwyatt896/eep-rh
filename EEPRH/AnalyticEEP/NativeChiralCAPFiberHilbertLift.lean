import EEPRH.AnalyticEEP.NativeChiralCAPPositiveMetric

/-!
# Fibrewise Hilbert lift of the positive chiral CAP sector

`NativeChiralCAPPositiveMetric` constructs the positive rank-four CAP carrier
over scalar coefficients.  A theta/Mellin realization, however, carries one
scale function in each CAP channel.  This file proves that the construction is
not restricted to scalars: it lifts functorially over every complex inner
product space.

For a coefficient Hilbert space `H`, the two companion channels are
`Fin 2 → H`.  Chirality embeds them into the four positive channels by

`(x,y) ↦ (x+y,x+y,x,y)`.

The CAP companion substitution remains

`(x,y) ↦ (-y,x+3y)`.

The resulting generalized operator pair is symmetric in the ordinary positive
Hilbert inner product on `Fin 4 → H`.  Thus the local CAP-to-Hilbert repair
survives any later `L²`, direct-limit, or theta-gauge completion.  What this
does not by itself supply is the global theta boundary section: that section
must still intertwine its differential scale generator with this fibrewise
CAP action.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeChiralCAPFiberHilbertLift

open scoped BigOperators ComplexConjugate

noncomputable section

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Two CAP channels carrying arbitrary Hilbert-space coefficients. -/
abbrev CAPFiberDomain := PiLp 2 (fun _ : Fin 2 => H)

/-- Four positive chiral CAP channels carrying the same coefficients. -/
abbrev CAPFiberCarrier := PiLp 2 (fun _ : Fin 4 => H)

/-- Fibrewise chiral positive embedding `(x,y) ↦ (x+y,x+y,x,y)`. -/
def capFiberPositiveEmbedding :
    CAPFiberDomain H →ₗ[ℂ] CAPFiberCarrier H where
  toFun := fun state =>
    WithLp.toLp 2 ![
      WithLp.ofLp state 0 + WithLp.ofLp state 1,
      WithLp.ofLp state 0 + WithLp.ofLp state 1,
      WithLp.ofLp state 0,
      WithLp.ofLp state 1
    ]
  map_add' := by
    intro left right
    apply PiLp.ext
    intro index
    fin_cases index <;> simp <;> module
  map_smul' := by
    intro scalar state
    apply PiLp.ext
    intro index
    fin_cases index <;> simp [smul_add]

/-- Fibrewise CAP companion substitution `(x,y) ↦ (-y,x+3y)`. -/
def capFiberCompanionSubstitution :
    CAPFiberDomain H →ₗ[ℂ] CAPFiberDomain H where
  toFun := fun state =>
    WithLp.toLp 2 ![
      -WithLp.ofLp state 1,
      WithLp.ofLp state 0 + (3 : ℂ) • WithLp.ofLp state 1
    ]
  map_add' := by
    intro left right
    apply PiLp.ext
    intro index
    fin_cases index <;> simp <;> module
  map_smul' := by
    intro scalar state
    apply PiLp.ext
    intro index
    fin_cases index <;> simp [smul_add] <;> module

/-- CAP substitution followed by the fibrewise positive embedding. -/
def capFiberGaugedGenerator :
    CAPFiberDomain H →ₗ[ℂ] CAPFiberCarrier H :=
  (capFiberPositiveEmbedding H).comp
    (capFiberCompanionSubstitution H)

/--
The CAP companion substitution is symmetric after the positive chiral lift,
for coefficients in *any* complex inner-product space.
-/
theorem capFiberSubstitution_symmetric
    (left right : CAPFiberDomain H) :
    inner ℂ
        (capFiberGaugedGenerator H left)
        (capFiberPositiveEmbedding H right) =
      inner ℂ
        (capFiberPositiveEmbedding H left)
        (capFiberGaugedGenerator H right) := by
  have hstarThree :
      starRingEnd ℂ (3 : ℂ) = 3 := by
    apply Complex.ext <;> norm_num
  simp [capFiberGaugedGenerator,
    capFiberPositiveEmbedding,
    capFiberCompanionSubstitution,
    PiLp.inner_apply, Fin.sum_univ_four,
    inner_add_left, inner_add_right,
    inner_smul_left, inner_smul_right,
    hstarThree]
  ring_nf

/-- The generic fibrewise chiral CAP pencil is a symmetric positive pencil. -/
theorem capFiberPencil_symmetric :
    NativeCenteredThetaGaugePencil.IsSymmetricCenteredPencil
      (capFiberPositiveEmbedding H)
      (capFiberGaugedGenerator H) := by
  intro left right
  exact capFiberSubstitution_symmetric H left right

/-- The fibrewise chiral positive embedding is injective. -/
theorem capFiberPositiveEmbedding_injective :
    Function.Injective (capFiberPositiveEmbedding H) := by
  intro left right heq
  apply PiLp.ext
  intro index
  fin_cases index
  · have hcoordinate := congrArg (fun state => (WithLp.ofLp state) 2) heq
    simpa [capFiberPositiveEmbedding] using hcoordinate
  · have hcoordinate := congrArg (fun state => (WithLp.ofLp state) 3) heq
    simpa [capFiberPositiveEmbedding] using hcoordinate

end

end NativeChiralCAPFiberHilbertLift
end AnalyticEEP
end HatHull
end EEPRH
