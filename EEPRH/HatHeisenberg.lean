import EEPRH.HatCohomology

/-!
# The non-split Hat--Heisenberg extension

This file formalizes the coupled central extension from the EEP paper.  A
point consists of one Hat quadratic central coordinate and one rank-four Hat
cohomology coordinate.  Composition is twisted by one half of the Hat cup
pairing.

The main results prove associativity, inverses, the commutator formula,
physical `K/J` multiplication, noncommutativity, and covariance under Hat
inflation.
-/

namespace EEPRH
namespace Hat
namespace Heisenberg

open scoped QuadraticAlgebra

/-- One transparent point of the Hat--Heisenberg extension. -/
@[ext]
structure Point (K : Type*) [Field K] where
  central : Coeff K
  geometric : H1 K

namespace Point

variable {K : Type*} [Field K]

/-- The scalar `1/2` embedded in the Hat coefficient algebra. -/
def half : Coeff K :=
  QuadraticAlgebra.C ((2 : K)⁻¹)

/-- Twisted Hat--Heisenberg composition. -/
def compose (p q : Point K) : Point K where
  central :=
    p.central + q.central + half * beta p.geometric q.geometric
  geometric :=
    p.geometric + q.geometric

/-- Identity of the transparent extension. -/
def identity : Point K where
  central := 0
  geometric := 0

/-- Inverse; alternation removes any quadratic correction. -/
def inverse (p : Point K) : Point K where
  central := -p.central
  geometric := -p.geometric

@[simp]
theorem beta_zero_left (x : H1 K) :
    beta 0 x = 0 := by
  ext <;> simp [beta, j0, j1]

@[simp]
theorem beta_zero_right (x : H1 K) :
    beta x 0 = 0 := by
  ext <;> simp [beta, j0, j1]

@[simp]
theorem beta_neg_left (x y : H1 K) :
    beta (-x) y = -beta x y := by
  ext <;> simp [beta, j0, j1] <;> ring

@[simp]
theorem beta_neg_right (x y : H1 K) :
    beta x (-y) = -beta x y := by
  ext <;> simp [beta, j0, j1] <;> ring

/-- Composition is associative by the bilinear cocycle identity. -/
theorem compose_assoc (p q r : Point K) :
    compose (compose p q) r = compose p (compose q r) := by
  apply Point.ext
  · simp [compose, beta_add_left, beta_add_right]
    ring
  · funext i
    simp [compose]
    abel

@[simp]
theorem identity_compose (p : Point K) :
    compose identity p = p := by
  apply Point.ext
  · simp [compose, identity]
  · funext i
    simp [compose, identity]

@[simp]
theorem compose_identity (p : Point K) :
    compose p identity = p := by
  apply Point.ext
  · simp [compose, identity]
  · funext i
    simp [compose, identity]

@[simp]
theorem compose_inverse (p : Point K) :
    compose p (inverse p) = identity := by
  apply Point.ext
  · simp [compose, inverse, identity]
  · funext i
    simp [compose, inverse, identity]

@[simp]
theorem inverse_compose (p : Point K) :
    compose (inverse p) p = identity := by
  apply Point.ext
  · simp [compose, inverse, identity]
  · funext i
    simp [compose, inverse, identity]

/-- The group commutator in the transparent extension. -/
def commutator (p q : Point K) : Point K :=
  compose (compose (compose p q) (inverse p)) (inverse q)

/-- The scalar half really is a half outside characteristic two. -/
theorem two_mul_half
    (h2 : (2 : K) ≠ 0) :
    (2 : Coeff K) * half = 1 := by
  apply QuadraticAlgebra.ext
  · simp only [half, QuadraticAlgebra.re_mul,
      QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat,
      QuadraticAlgebra.re_C, QuadraticAlgebra.im_C,
      QuadraticAlgebra.re_one, mul_zero, zero_mul, add_zero]
    exact mul_inv_cancel₀ h2
  · simp [half]

/-- Exact commutator formula: the cup pairing lands in the center. -/
theorem commutator_eq
    (h2 : (2 : K) ≠ 0)
    (p q : Point K) :
    commutator p q =
      { central := beta p.geometric q.geometric
        geometric := 0 } := by
  apply Point.ext
  · simp [commutator, compose, inverse, beta_add_left,
      beta_add_right]
    have hh : half + half = (1 : Coeff K) := by
      calc
        half + half = (2 : Coeff K) * half := by ring
        _ = 1 := two_mul_half h2
    rw [beta_swap q.geometric p.geometric]
    calc
      p.central + q.central +
              half * beta p.geometric q.geometric +
            -p.central +
          -(half * -beta p.geometric q.geometric) +
        -q.central =
          (half + half) * beta p.geometric q.geometric := by
            ring
      _ = beta p.geometric q.geometric := by
        rw [hh, one_mul]
  · funext i
    simp [commutator, compose, inverse]

/-- Embed a central value. -/
def center (z : Coeff K) : Point K where
  central := z
  geometric := 0

/-- Embed a physical `K(a)=av` point. -/
def kPoint (a : Coeff K) : Point K where
  central := 0
  geometric := encode a

/-- Embed a physical `J(b)=bd` point. -/
def jPoint (b : Coeff K) : Point K where
  central := 0
  geometric := jEmbed b

/-- A point is central when it commutes with every extension point. -/
def IsCentral (p : Point K) : Prop :=
  ∀ q : Point K, compose p q = compose q p

/-- Every central point commutes with every extension point. -/
theorem center_commutes
    (z : Coeff K)
    (p : Point K) :
    compose (center z) p = compose p (center z) := by
  apply Point.ext
  · simp [compose, center]
    ring
  · funext i
    simp [compose, center]

/--
The center is exactly `A_p × {0}`.  This uses the concrete nondegeneracy of
the Hat cup pairing, rather than postulating the center description.
-/
theorem isCentral_iff_geometric_zero
    (h2 : (2 : K) ≠ 0)
    (p : Point K) :
    IsCentral p ↔ p.geometric = 0 := by
  constructor
  · intro hp
    apply beta_nondegenerate_left p.geometric
    intro y
    let q : Point K :=
      { central := 0
        geometric := y }
    have hc : commutator p q = identity := by
      simp only [commutator]
      rw [hp q]
      rw [compose_assoc q p (inverse p)]
      rw [compose_inverse, compose_identity, compose_inverse]
    have hformula := commutator_eq h2 p q
    have hcentral :
        beta p.geometric y = 0 := by
      have :=
        congrArg Point.central (hformula.symm.trans hc)
      simpa [q, identity] using this
    exact hcentral
  · intro hgeom q
    apply Point.ext
    · simp [compose, hgeom, beta_zero_left, beta_zero_right]
      ring
    · funext i
      simp [compose]
      rw [hgeom]
      simp

/-- Physical `K/J` commutation computes the exact product `δab`. -/
theorem physical_commutator
    (h2 : (2 : K) ≠ 0)
    (a b : Coeff K) :
    commutator (kPoint a) (jPoint b) =
      center (a * b * delta) := by
  rw [commutator_eq h2]
  apply Point.ext
  · simp [kPoint, jPoint, center, beta_physical]
  · funext i
    simp [center]

/--
The extension is noncommutative whenever the physical cross-unit survives.
Consequently it cannot be the direct product of the two additive carriers.
-/
theorem not_commutative
    (h2 : (2 : K) ≠ 0)
    (h20 : (20 : K) ≠ 0) :
    ¬ ∀ p q : Point K, compose p q = compose q p := by
  intro hcomm
  let p := kPoint (1 : Coeff K)
  let q := jPoint (1 : Coeff K)
  have hc : commutator p q = identity := by
    simp only [commutator]
    rw [hcomm p q]
    rw [compose_assoc q p (inverse p)]
    rw [compose_inverse, compose_identity, compose_inverse]
  have hp := physical_commutator h2 (1 : Coeff K) (1 : Coeff K)
  have hz : center (delta : Coeff K) = identity := by
    simpa [p, q] using hp.symm.trans hc
  have : (delta : Coeff K) = 0 := congrArg Point.central hz
  exact delta_ne_zero h20 this

/-- Lift one Hat inflation step to the central extension. -/
def inflate (p : Point K) : Point K where
  central := (eta : Coeff K) ^ 2 * p.central
  geometric := subst p.geometric

/-- Inflation is an exact homomorphism of the coupled extension. -/
theorem inflate_compose
    (p q : Point K) :
    inflate (compose p q) = compose (inflate p) (inflate q) := by
  apply Point.ext
  · simp [inflate, compose, beta_subst_both]
    ring
  · funext i
    fin_cases i <;> simp [inflate, compose, subst] <;> ring

end Point

end Heisenberg
end Hat
end EEPRH
