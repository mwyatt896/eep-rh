import EEPRH.CohomologySeparation
import EEPRH.EulerCaseStudies

/-!
# Native Penrose recodings versus genuine extensions

A "native recoding" is deterministic finite-radius information: collars,
recognizable local types, or another mutually local presentation.  Such a
recoding is projectively equivalent to the original inverse system and
preserves its hull cohomology.

This file proves two scoped rigidity statements:

1. no native Penrose recoding is the existing Hat/EEP hull, because their
   reproduced cohomology profiles differ;
2. a deterministic recoding cannot create intrinsic EEP arithmetic.  If a
   recoded presentation has it, transporting through the inverse local map
   gives the same arithmetic on the original Penrose system.

Therefore, any successful Penrose-based construction outside the already
failed native cup/HSS carrier must add a genuinely new global extension.  It
cannot be described as Penrose geometry alone or as mere collaring.
-/

namespace EEPRH

/-- The Penrose hull equipped with its reproduced cohomology profile. -/
def penroseSystem (P : EulerPatchSystem) :
    CohomologicalEulerSystem :=
  ⟨P, penroseCohomologyProfile, 1⟩

/-- The Hat/EEP hull equipped with its reproduced cohomology profile. -/
def hatEEPSystem (H : EulerPatchSystem) :
    CohomologicalEulerSystem :=
  ⟨H, hatCohomologyProfile, 2⟩

/--
A normal form specifically in the existing Hat/EEP hull class.  This is
stronger and more concrete than merely having some abstract
`EinsteinNormalForm`: it requires a mutually local recoding to a carrier with
the Hat cohomology profile and its two LI components.
-/
structure HatEEPHullNormalForm (X : CohomologicalEulerSystem) where
  carrier : EulerPatchSystem
  recoding :
    NativeRecoding X (hatEEPSystem carrier)

/--
A deterministic native Penrose presentation.  All added collar/type data is
recoverable in both directions by projective local maps.
-/
structure NativePenrosePresentation (P : EulerPatchSystem) where
  system : EulerPatchSystem
  recoding :
    NativeRecoding
      (penroseSystem P)
      (penroseSystem system)

namespace NativePenrosePresentation

variable {P : EulerPatchSystem}

/-- Native Penrose presentations retain the Penrose cohomology profile. -/
theorem profile_eq
    (N : NativePenrosePresentation P) :
    (penroseSystem N.system).profile =
      penroseCohomologyProfile :=
  rfl

/-- Native Penrose presentations retain their single LI component. -/
theorem liClasses_eq
    (N : NativePenrosePresentation P) :
    (penroseSystem N.system).liClasses = 1 :=
  rfl

/-- No native Penrose presentation is a local recoding of the Hat/EEP hull. -/
theorem noHatEEPRecoding
    (N : NativePenrosePresentation P)
    (H : EulerPatchSystem) :
    ¬ Nonempty
      (NativeRecoding
        (penroseSystem N.system)
        (hatEEPSystem H)) :=
  no_recoded_penrose_to_hat P N.system H N.recoding

/--
No deterministic native Penrose presentation has a normal form in the
existing Hat/EEP hull class.
-/
theorem noHatEEPHullNormalForm
    (N : NativePenrosePresentation P) :
    ¬ Nonempty
      (HatEEPHullNormalForm (penroseSystem N.system)) := by
  rintro ⟨normal⟩
  exact N.noHatEEPRecoding normal.carrier ⟨normal.recoding⟩

/--
Intrinsic arithmetic on a native Penrose presentation exists exactly when it
already exists on the original Penrose inverse system.
-/
theorem arithmetic_nonempty_iff
    (N : NativePenrosePresentation P) :
    Nonempty (IntrinsicEEPArithmetic P) ↔
      Nonempty (IntrinsicEEPArithmetic N.system) :=
  N.recoding.arithmetic_nonempty_iff

/--
If the original Penrose system has a proved no-arithmetic theorem, every
deterministic native presentation inherits it.
-/
theorem noArithmetic
    (N : NativePenrosePresentation P)
    (hbase : ¬ Nonempty (IntrinsicEEPArithmetic P)) :
    ¬ Nonempty (IntrinsicEEPArithmetic N.system) := by
  intro htarget
  exact hbase (N.arithmetic_nonempty_iff.mpr htarget)

end NativePenrosePresentation

/--
Any system locally equivalent to the Hat/EEP carrier cannot simultaneously be
a deterministic native Penrose recoding.  A proposed Penrose--EEP hybrid must
therefore disclose which new global extension it adds.
-/
theorem hatEEP_extension_is_not_native_penrose
    (P H : EulerPatchSystem)
    (X : CohomologicalEulerSystem)
    (hPenrose :
      NativeRecoding (penroseSystem P) X)
    (hHat :
      NativeRecoding (hatEEPSystem H) X) :
    False := by
  have penroseToHat :
      NativeRecoding
        (penroseSystem P)
        (hatEEPSystem H) :=
    hPenrose.trans hHat.symm
  exact
    (no_penrose_to_hat_native_recoding P H)
      ⟨penroseToHat⟩

/--
The original Penrose hull itself has no normal form in the existing Hat/EEP
hull class.  This is the classification-level form of the two independent
invariant obstructions.
-/
theorem penrose_no_HatEEP_hull_normal_form
    (P : EulerPatchSystem) :
    ¬ Nonempty
      (HatEEPHullNormalForm (penroseSystem P)) := by
  rintro ⟨normal⟩
  exact
    (no_penrose_to_hat_native_recoding P normal.carrier)
      ⟨normal.recoding⟩

end EEPRH
