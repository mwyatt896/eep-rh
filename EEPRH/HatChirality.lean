import EEPRH.HatPadic

/-!
# Chirality and the hybrid Einstein carrier

The Hat hull has two handed sectors.  Chirality is therefore not represented
as another scalar coordinate that Fold may silently erase.  It is a
superselection index on the carrier type:

* ordinary arithmetic and Fold are defined within one sector;
* reflection changes the sector and conjugates the EEP coefficient; and
* reflection exchanges inflation with deflation.

The dependent `HybridCarrier` packages the robust classical handedness
together with the arithmetic payload.  The type system prevents an
unjustified cross-sector Fold.
-/

namespace EEPRH
namespace Hat

/-- The two Hat handedness sectors. -/
inductive Chirality where
  | left
  | right
  deriving DecidableEq, Repr

instance : Fintype Chirality where
  elems := {.left, .right}
  complete := by
    intro χ
    cases χ <;> simp

namespace Chirality

/-- Mirror reflection exchanges the two sectors. -/
def flip : Chirality → Chirality
  | .left => .right
  | .right => .left

@[simp]
theorem flip_left :
    flip .left = .right :=
  rfl

@[simp]
theorem flip_right :
    flip .right = .left :=
  rfl

@[simp]
theorem flip_flip (χ : Chirality) :
    flip (flip χ) = χ := by
  cases χ <;> rfl

/-- Chirality reversal has no fixed sector. -/
theorem flip_ne (χ : Chirality) :
    flip χ ≠ χ := by
  cases χ <;> decide

/-- Encode the robust classical sector as one bit. -/
def bit : Chirality → ZMod 2
  | .left => 0
  | .right => 1

/-- Reflection toggles the classical chirality bit. -/
theorem bit_flip (χ : Chirality) :
    bit (flip χ) = bit χ + 1 := by
  cases χ <;> decide

/-- The bit observable distinguishes the two sectors exactly. -/
theorem bit_injective :
    Function.Injective bit := by
  intro χ ψ h
  cases χ <;> cases ψ <;> simp [bit] at h ⊢

end Chirality

/--
An EEP arithmetic value in one fixed handedness sector.

The sector is a type index rather than a mutable field.
-/
structure SectorCarrier
    (R : Type*)
    [CommRing R]
    (χ : Chirality) where
  coeff : Coeff R

namespace SectorCarrier

variable
  {R : Type*}
  [CommRing R]
  {χ : Chirality}

/-- Constant in a declared handedness sector. -/
def constant
    (χ : Chirality)
    (a : Coeff R) :
    SectorCarrier R χ :=
  ⟨a⟩

/-- Same-sector addition. -/
def add
    (x y : SectorCarrier R χ) :
    SectorCarrier R χ :=
  ⟨x.coeff + y.coeff⟩

/-- Same-sector additive inverse. -/
def neg
    (x : SectorCarrier R χ) :
    SectorCarrier R χ :=
  ⟨-x.coeff⟩

/-- Same-sector fixed-carrier Fold. -/
def fold
    (x y : SectorCarrier R χ) :
    SectorCarrier R χ :=
  ⟨x.coeff * y.coeff⟩

/-- Inflation preserves handedness. -/
def inflate
    (x : SectorCarrier R χ) :
    SectorCarrier R χ :=
  ⟨eta * x.coeff⟩

/-- Deflation preserves handedness. -/
def deflate
    (x : SectorCarrier R χ) :
    SectorCarrier R χ :=
  ⟨etaInv * x.coeff⟩

/-- Reflection flips handedness and applies quadratic conjugation. -/
def reflect
    (x : SectorCarrier R χ) :
    SectorCarrier R (Chirality.flip χ) :=
  ⟨conj x.coeff⟩

@[simp]
theorem add_coeff
    (x y : SectorCarrier R χ) :
    (add x y).coeff = x.coeff + y.coeff :=
  rfl

@[simp]
theorem fold_coeff
    (x y : SectorCarrier R χ) :
    (fold x y).coeff = x.coeff * y.coeff :=
  rfl

@[simp]
theorem inflate_coeff
    (x : SectorCarrier R χ) :
    (inflate x).coeff = eta * x.coeff :=
  rfl

@[simp]
theorem deflate_coeff
    (x : SectorCarrier R χ) :
    (deflate x).coeff = etaInv * x.coeff :=
  rfl

@[simp]
theorem reflect_coeff
    (x : SectorCarrier R χ) :
    (reflect x).coeff = conj x.coeff :=
  rfl

/-- Two reflections recover the original arithmetic payload. -/
theorem reflect_reflect_coeff
    (x : SectorCarrier R χ) :
    (reflect (reflect x)).coeff = x.coeff := by
  exact conj_conj x.coeff

/-- Reflection is additive. -/
theorem reflect_add
    (x y : SectorCarrier R χ) :
    reflect (add x y) =
      add (reflect x) (reflect y) := by
  apply congrArg
    (fun c => SectorCarrier.mk (χ := Chirality.flip χ) c)
  exact conj_add x.coeff y.coeff

/-- Reflection preserves Fold while changing the sector. -/
theorem reflect_fold
    (x y : SectorCarrier R χ) :
    reflect (fold x y) =
      fold (reflect x) (reflect y) := by
  apply congrArg
    (fun c => SectorCarrier.mk (χ := Chirality.flip χ) c)
  exact conj_mul x.coeff y.coeff

/--
Mirror reversal exchanges the two scale directions: reflected inflation is
deflation in the opposite handed sector.
-/
theorem reflect_inflate
    (x : SectorCarrier R χ) :
    reflect (inflate x) =
      deflate (reflect x) := by
  apply congrArg
    (fun c => SectorCarrier.mk (χ := Chirality.flip χ) c)
  change conj (eta * x.coeff) = etaInv * conj x.coeff
  rw [conj_mul, conj_eta]
  rfl

/-- Reflected deflation is inflation in the opposite handed sector. -/
theorem reflect_deflate
    (x : SectorCarrier R χ) :
    reflect (deflate x) =
      inflate (reflect x) := by
  apply congrArg
    (fun c => SectorCarrier.mk (χ := Chirality.flip χ) c)
  change conj (etaInv * x.coeff) = eta * conj x.coeff
  rw [conj_mul, conj_etaInv]

/-- Deflation is the inverse of inflation within each sector. -/
theorem deflate_inflate
    (x : SectorCarrier R χ) :
    deflate (inflate x) = x := by
  cases x with
  | mk a =>
      apply congrArg
        (fun c => SectorCarrier.mk (χ := χ) c)
      change etaInv * (eta * a) = a
      rw [← mul_assoc, etaInv_mul_eta, one_mul]

/-- Inflation is the inverse of deflation within each sector. -/
theorem inflate_deflate
    (x : SectorCarrier R χ) :
    inflate (deflate x) = x := by
  cases x with
  | mk a =>
      apply congrArg
        (fun c => SectorCarrier.mk (χ := χ) c)
      change eta * (etaInv * a) = a
      rw [← mul_assoc, eta_mul_etaInv, one_mul]

end SectorCarrier

/--
Hybrid classical/arithmetic memory: the first component is the robust
classical chirality bit and the second is the EEP payload in that sector.
-/
abbrev HybridCarrier
    (R : Type*)
    [CommRing R] :=
  (χ : Chirality) × SectorCarrier R χ

namespace HybridCarrier

variable
  {R : Type*}
  [CommRing R]

/-- Read the classical handedness sector. -/
def sector (x : HybridCarrier R) : Chirality :=
  x.1

/-- Read the arithmetic payload without erasing the sector type internally. -/
def coeff (x : HybridCarrier R) : Coeff R :=
  x.2.coeff

/-- Pack a fixed-sector value into hybrid memory. -/
def pack
    {χ : Chirality}
    (x : SectorCarrier R χ) :
    HybridCarrier R :=
  ⟨χ, x⟩

/-- Reflect a hybrid state. -/
def reflect (x : HybridCarrier R) : HybridCarrier R :=
  ⟨Chirality.flip x.1, SectorCarrier.reflect x.2⟩

@[simp]
theorem sector_pack
    {χ : Chirality}
    (x : SectorCarrier R χ) :
    sector (pack x) = χ :=
  rfl

@[simp]
theorem sector_reflect (x : HybridCarrier R) :
    sector (reflect x) = Chirality.flip (sector x) :=
  rfl

/-- The two superselection sectors are disjoint in the hybrid carrier. -/
theorem left_ne_right
    (x : SectorCarrier R .left)
    (y : SectorCarrier R .right) :
    pack x ≠ pack y := by
  intro h
  have hs := congrArg sector h
  simp at hs

/-- Hybrid reflection is an involution. -/
theorem reflect_reflect (x : HybridCarrier R) :
    reflect (reflect x) = x := by
  rcases x with ⟨χ, x⟩
  cases χ <;> cases x <;>
    simp [reflect, SectorCarrier.reflect, conj_conj]

end HybridCarrier

/-- A coherent p-adic EEP state in one handed sector. -/
structure ChiralPadicState
    (p : ℕ)
    (χ : Chirality) where
  state : PadicState p

namespace ChiralPadicState

/-- Same-sector p-adic Fold. -/
def fold
    {p : ℕ}
    {χ : Chirality}
    (x y : ChiralPadicState p χ) :
    ChiralPadicState p χ :=
  ⟨PadicState.mul x.state y.state⟩

/-- Reflection flips the sector and conjugates every modular refinement. -/
def reflect
    {p : ℕ}
    {χ : Chirality}
    (x : ChiralPadicState p χ) :
    ChiralPadicState p (Chirality.flip χ) :=
  ⟨PadicState.conjugate x.state⟩

/-- Two p-adic reflections recover the original coherent state. -/
theorem reflect_reflect_state
    {p : ℕ}
    {χ : Chirality}
    (x : ChiralPadicState p χ) :
    (reflect (reflect x)).state = x.state := by
  apply PadicState.ext
  funext depth
  exact conj_conj (x.state.residue depth)

end ChiralPadicState

end Hat
end EEPRH
