import EEPRH.IntrinsicEEP

/-!
# Presentation-invariant cohomology separation

Deterministic collaring and mutually local recoding do not change the tiling
hull.  In particular, they preserve Čech-cohomology ranks and the number of
local-indistinguishability components.  This file records those invariants at
the exact interface needed by the Penrose comparison.

The reproduced finite models have first-cohomology ranks

* Penrose: `5`, with one local-indistinguishability class;
* Hat: `4`, with two local-indistinguishability classes.

Consequently, the native Penrose hull cannot be converted into the existing
Hat/EEP hull by a deterministic local recoding.  This does not exclude an
extension that adds genuinely new global degrees of freedom; such an object
is not a recoding of Penrose alone.
-/

namespace EEPRH

/-- The low-degree cohomology ranks used by the separation argument. -/
structure CohomologyProfile where
  h0 : ℕ
  h1 : ℕ
  h2 : ℕ
deriving DecidableEq, Repr

/-- Exact profile reproduced for the published Penrose quotient complex. -/
def penroseCohomologyProfile : CohomologyProfile where
  h0 := 1
  h1 := 5
  h2 := 8

/-- Exact profile reproduced for the published Hat AP complex. -/
def hatCohomologyProfile : CohomologyProfile where
  h0 := 1
  h1 := 4
  h2 := 10

/-- The Penrose and Hat profiles are different already in degree one. -/
theorem penrose_hat_h1_rank_ne :
    penroseCohomologyProfile.h1 ≠ hatCohomologyProfile.h1 := by
  decide

/-- The complete reproduced low-degree profiles are unequal. -/
theorem penrose_hat_profile_ne :
    penroseCohomologyProfile ≠ hatCohomologyProfile := by
  decide

/--
One Euler patch system together with a presentation-invariant cohomology
profile of its inverse-limit hull.
-/
structure CohomologicalEulerSystem where
  system : EulerPatchSystem
  profile : CohomologyProfile
  liClasses : ℕ

/--
A deterministic native recoding: projective local equivalence plus the
cohomology equality induced by the corresponding hull homeomorphism.
-/
structure NativeRecoding
    (X Y : CohomologicalEulerSystem) where
  localEquiv : EulerPatchEquiv X.system Y.system
  profile_eq : X.profile = Y.profile
  liClasses_eq : X.liClasses = Y.liClasses

namespace NativeRecoding

variable {X Y Z : CohomologicalEulerSystem}

/-- Identity native recoding. -/
def refl (X : CohomologicalEulerSystem) :
    NativeRecoding X X where
  localEquiv := EulerPatchEquiv.refl X.system
  profile_eq := rfl
  liClasses_eq := rfl

/-- Reverse a native recoding. -/
def symm (recoding : NativeRecoding X Y) :
    NativeRecoding Y X where
  localEquiv := recoding.localEquiv.symm
  profile_eq := recoding.profile_eq.symm
  liClasses_eq := recoding.liClasses_eq.symm

/-- Compose native recodings. -/
def trans
    (left : NativeRecoding X Y)
    (right : NativeRecoding Y Z) :
    NativeRecoding X Z where
  localEquiv := left.localEquiv.trans right.localEquiv
  profile_eq := left.profile_eq.trans right.profile_eq
  liClasses_eq := left.liClasses_eq.trans right.liClasses_eq

/-- Intrinsic EEP arithmetic transports through every native recoding. -/
def transportArithmetic
    (recoding : NativeRecoding X Y)
    (E : IntrinsicEEPArithmetic X.system) :
    IntrinsicEEPArithmetic Y.system :=
  E.transport recoding.localEquiv

/--
Deterministic local recoding cannot create or destroy the existence of an
intrinsic EEP arithmetic.  Any arithmetic on the recoded presentation
transports back to the original hull.
-/
theorem arithmetic_nonempty_iff
    (recoding : NativeRecoding X Y) :
    Nonempty (IntrinsicEEPArithmetic X.system) ↔
      Nonempty (IntrinsicEEPArithmetic Y.system) := by
  constructor
  · rintro ⟨E⟩
    exact ⟨recoding.transportArithmetic E⟩
  · rintro ⟨E⟩
    exact ⟨recoding.symm.transportArithmetic E⟩

end NativeRecoding

/--
Different cohomology profiles rule out deterministic local recoding before
any arithmetic or cryptographic question is considered.
-/
theorem no_native_recoding_of_profile_ne
    {X Y : CohomologicalEulerSystem}
    (hne : X.profile ≠ Y.profile) :
    ¬ Nonempty (NativeRecoding X Y) := by
  rintro ⟨recoding⟩
  exact hne recoding.profile_eq

/--
Different numbers of local-indistinguishability components independently rule
out deterministic local recoding.
-/
theorem no_native_recoding_of_liClasses_ne
    {X Y : CohomologicalEulerSystem}
    (hne : X.liClasses ≠ Y.liClasses) :
    ¬ Nonempty (NativeRecoding X Y) := by
  rintro ⟨recoding⟩
  exact hne recoding.liClasses_eq

/--
The concrete Penrose-versus-Hat separation at the profile level.  The systems
remain abstract here; only their already-computed profile values are used.
-/
theorem no_penrose_to_hat_native_recoding
    (P H : EulerPatchSystem) :
    ¬ Nonempty
      (NativeRecoding
        ⟨P, penroseCohomologyProfile, 1⟩
        ⟨H, hatCohomologyProfile, 2⟩) :=
  no_native_recoding_of_profile_ne penrose_hat_profile_ne

/--
The same Penrose-versus-Hat conclusion follows independently from their
different numbers of local-indistinguishability classes.
-/
theorem no_penrose_to_hat_native_recoding_by_liClasses
    (P H : EulerPatchSystem) :
    ¬ Nonempty
      (NativeRecoding
        ⟨P, penroseCohomologyProfile, 1⟩
        ⟨H, hatCohomologyProfile, 2⟩) := by
  apply no_native_recoding_of_liClasses_ne
  simp

/--
Any locally recoded Penrose presentation keeps the Penrose profile and hence
still cannot be a native recoding of the Hat/EEP carrier.
-/
theorem no_recoded_penrose_to_hat
    (P P' H : EulerPatchSystem)
    (recoding :
      NativeRecoding
        ⟨P, penroseCohomologyProfile, 1⟩
        ⟨P', penroseCohomologyProfile, 1⟩) :
    ¬ Nonempty
      (NativeRecoding
        ⟨P', penroseCohomologyProfile, 1⟩
        ⟨H, hatCohomologyProfile, 2⟩) := by
  intro htarget
  obtain ⟨target⟩ := htarget
  have combined := recoding.trans target
  exact
    (no_penrose_to_hat_native_recoding P H)
      ⟨combined⟩

end EEPRH
