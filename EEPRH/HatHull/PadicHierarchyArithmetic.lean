import EEPRH.HatCompletion
import EEPRH.HatHull.Hierarchy
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Digits.Lemmas

/-!
# Quadratic 3-adic arithmetic on legal Hat hierarchy addresses

The published `H` substitution has three `H` children in slots `0,1,2`.
Consequently, two successive all-`H` descent steps give nine canonical
`H → H → H` addresses.  One such two-step block stores one pair of ternary
digits, exactly matching one digit of the two-coordinate quadratic Hat ring.

At arithmetic precision `n`, the modulus is `3^(n+1)`, so a quadratic
coefficient has `9^(n+1)` possible residues.  We represent it by `n+1`
two-step blocks, hence by a legal Hat hierarchy prefix of length
`2*(n+1)`.

This module constructs the encoding and decoding equivalence, proves that
hierarchy restriction is exactly modular reduction, and transports the
quadratic 3-adic Fold, conjugation, and inflation operations to the same
fixed hierarchy carrier.

The result is source-visible hierarchy legality.  It does not identify these
addresses with the full collared planar Hat hull.
-/

namespace EEPRH
namespace HatHull

open MetaTile

/-- One ternary digit. -/
abbrev Trit := Fin 3

/-- Encode a trit by one of the first three `H` children of `H`. -/
def hatTritStep (digit : Trit) : HierarchyStep :=
  ⟨H,
    ⟨digit.1, by
      change digit.1 < 10
      omega⟩⟩

@[simp]
theorem hatTritStep_parent (digit : Trit) :
    (hatTritStep digit).parent = H :=
  rfl

@[simp]
theorem hatTritStep_child (digit : Trit) :
    (hatTritStep digit).child = H := by
  have hdigit : digit.1 < 3 := digit.2
  interval_cases h : digit.1 <;>
    simp [hatTritStep, HierarchyStep.child, childType,
      substitutionWord, h]

/-- Read a trit from an arbitrary hierarchy step by reducing its slot mod 3. -/
def hierarchyStepTrit (step : HierarchyStep) : Trit :=
  ⟨step.2.1 % 3, Nat.mod_lt _ (by decide)⟩

@[simp]
theorem hierarchyStepTrit_hatTritStep (digit : Trit) :
    hierarchyStepTrit (hatTritStep digit) = digit := by
  apply Fin.ext
  simp [hierarchyStepTrit, hatTritStep,
    Nat.mod_eq_of_lt digit.2]

/-- Canonical prefixes use only the three declared `H → H` trit steps. -/
def CanonicalTritPrefix
    {depth : ℕ}
    (path : HierarchyPrefix depth) :
    Prop :=
  ∀ index, ∃ digit : Trit, path index = hatTritStep digit

/-- Every canonical trit prefix is a legal published Hat hierarchy prefix. -/
theorem canonicalTritPrefix_legal
    {depth : ℕ}
    {path : HierarchyPrefix depth}
    (hcanonical : CanonicalTritPrefix path) :
    PrefixLegal path := by
  intro index hasNext
  obtain ⟨leftDigit, hleft⟩ := hcanonical index
  obtain ⟨rightDigit, hright⟩ :=
    hcanonical ⟨index.1 + 1, hasNext⟩
  rw [hleft, hright]
  simp

/-- Raw Hat hierarchy depth used for quadratic precision `n`. -/
def padicHierarchyDepth (n : ℕ) : ℕ :=
  (n + 1) * 2

theorem padicHierarchyDepth_mono
    {inner outer : ℕ}
    (hio : inner ≤ outer) :
    padicHierarchyDepth inner ≤ padicHierarchyDepth outer := by
  exact Nat.mul_le_mul_right 2 (Nat.add_le_add_right hio 1)

/--
The cofinal subsystem of canonical all-`H` hierarchy prefixes.  One system
level is one pair of ternary digits.
-/
def padicHierarchySystem : EulerPatchSystem where
  Patch depth := HierarchyPrefix (padicHierarchyDepth depth)
  Legal := CanonicalTritPrefix
  project hio := restrictPrefix (padicHierarchyDepth_mono hio)
  project_refl path := restrictPrefix_refl path
  project_trans him hmo path := restrictPrefix_trans
    (padicHierarchyDepth_mono him)
    (padicHierarchyDepth_mono hmo)
    path
  project_legal hio path hcanonical := by
    intro index
    exact
      hcanonical
        ⟨index.1,
          lt_of_lt_of_le index.2
            (padicHierarchyDepth_mono hio)⟩

/-- Forget canonicality and regard a p-adic patch as an actual legal Hat prefix. -/
def forgetPadicHierarchyPatch
    (depth : ℕ)
    (patch : padicHierarchySystem.LegalPatch depth) :
    hierarchySystem.LegalPatch (padicHierarchyDepth depth) :=
  ⟨patch.1, canonicalTritPrefix_legal patch.2⟩

/-- Fixed-length little-endian ternary digits of one scalar residue. -/
instance modulusThreeNeZero (depth : ℕ) :
    NeZero (Hat.modulus 3 depth) :=
  ⟨by simp [Hat.modulus]⟩

/-- Fixed-length little-endian ternary digits of one scalar residue. -/
def scalarDigits
    (depth : ℕ)
    (value : ZMod (Hat.modulus 3 depth)) :
    List ℕ :=
  Nat.digitsAppend 3 (depth + 1) value.val

theorem scalarDigits_length
    (depth : ℕ)
    (value : ZMod (Hat.modulus 3 depth)) :
    (scalarDigits depth value).length = depth + 1 := by
  apply Nat.length_digitsAppend (by decide)
  simpa [scalarDigits, Hat.modulus] using value.val_lt

theorem scalarDigits_lt
    (depth : ℕ)
    (value : ZMod (Hat.modulus 3 depth))
    {digit : ℕ}
    (hdigit : digit ∈ scalarDigits depth value) :
    digit < 3 := by
  exact Nat.lt_of_mem_digitsAppend
    (n := value.val) (by decide) (depth + 1) digit hdigit

theorem ofDigits_scalarDigits
    (depth : ℕ)
    (value : ZMod (Hat.modulus 3 depth)) :
    Nat.ofDigits 3 (scalarDigits depth value) = value.val := by
  simp [scalarDigits, Nat.digitsAppend,
    Nat.ofDigits_append_replicate_zero,
    Nat.ofDigits_digits]

/-- The `index`-th ternary digit of a scalar residue. -/
def scalarDigit
    (depth : ℕ)
    (value : ZMod (Hat.modulus 3 depth))
    (index : Fin (depth + 1)) :
    Trit := by
  exact
    ⟨(scalarDigits depth value).getD index.1 0,
      by
        have hindex :
            index.1 < (scalarDigits depth value).length := by
          simpa [scalarDigits_length depth value] using index.2
        rw [List.getD_eq_getElem
          (scalarDigits depth value) 0 hindex]
        exact
          scalarDigits_lt depth value
            (List.getElem_mem hindex)⟩

/-- Select the real (`0`) or Hat (`1`) coordinate of a quadratic residue. -/
def precisionCoordinate
    {depth : ℕ}
    (value : Hat.Precision 3 depth)
    (side : Fin 2) :
    ZMod (Hat.modulus 3 depth) :=
  if side = 0 then value.re else value.im

@[simp]
theorem precisionCoordinate_zero
    {depth : ℕ}
    (value : Hat.Precision 3 depth) :
    precisionCoordinate value 0 = value.re := by
  simp [precisionCoordinate]

@[simp]
theorem precisionCoordinate_one
    {depth : ℕ}
    (value : Hat.Precision 3 depth) :
    precisionCoordinate value 1 = value.im := by
  simp [precisionCoordinate]

/-- Canonical Hat hierarchy path carrying one quadratic 3-adic residue. -/
def encodePrecisionPath
    {depth : ℕ}
    (value : Hat.Precision 3 depth) :
    HierarchyPrefix (padicHierarchyDepth depth) :=
  fun rawIndex =>
    let address :
        Fin (depth + 1) × Fin 2 :=
      finProdFinEquiv.symm rawIndex
    hatTritStep
      (scalarDigit depth
        (precisionCoordinate value address.2)
        address.1)

theorem encodePrecisionPath_canonical
    {depth : ℕ}
    (value : Hat.Precision 3 depth) :
    CanonicalTritPrefix (encodePrecisionPath value) := by
  intro index
  exact
    ⟨scalarDigit depth
      (precisionCoordinate value
        (finProdFinEquiv.symm index).2)
      (finProdFinEquiv.symm index).1,
      rfl⟩

/-- Encode a quadratic residue as a canonical legal Hat hierarchy prefix. -/
def encodePrecision
    {depth : ℕ}
    (value : Hat.Precision 3 depth) :
    padicHierarchySystem.LegalPatch depth :=
  ⟨encodePrecisionPath value,
    encodePrecisionPath_canonical value⟩

/-- Deinterleave the digits for one coordinate from a hierarchy prefix. -/
def decodedCoordinateDigits
    {depth : ℕ}
    (patch : padicHierarchySystem.LegalPatch depth)
    (side : Fin 2) :
    List ℕ :=
  List.ofFn fun digitIndex : Fin (depth + 1) =>
    (hierarchyStepTrit
      (patch.1
        (finProdFinEquiv (digitIndex, side)))).1

theorem decodedCoordinateDigits_length
    {depth : ℕ}
    (patch : padicHierarchySystem.LegalPatch depth)
    (side : Fin 2) :
    (decodedCoordinateDigits patch side).length = depth + 1 := by
  simp [decodedCoordinateDigits]

theorem decodedCoordinateDigits_lt
    {depth : ℕ}
    (patch : padicHierarchySystem.LegalPatch depth)
    (side : Fin 2)
    {digit : ℕ}
    (hdigit : digit ∈ decodedCoordinateDigits patch side) :
    digit < 3 := by
  change
    digit ∈
      List.ofFn (fun digitIndex : Fin (depth + 1) =>
        (hierarchyStepTrit
          (patch.1
            (finProdFinEquiv (digitIndex, side)))).1)
    at hdigit
  rw [List.mem_ofFn] at hdigit
  obtain ⟨index, rfl⟩ := hdigit
  exact (hierarchyStepTrit _).2

/-- Decode one scalar coordinate from its fixed-length ternary digit list. -/
def decodeCoordinate
    {depth : ℕ}
    (patch : padicHierarchySystem.LegalPatch depth)
    (side : Fin 2) :
    ZMod (Hat.modulus 3 depth) :=
  (Nat.ofDigits (3 : ℕ)
    (decodedCoordinateDigits patch side) : ℕ)

/-- Decode the quadratic 3-adic residue carried by a canonical Hat prefix. -/
def decodePrecision
    {depth : ℕ}
    (patch : padicHierarchySystem.LegalPatch depth) :
    Hat.Precision 3 depth :=
  Hat.mk (decodeCoordinate patch 0) (decodeCoordinate patch 1)

/-- Encoding and then deinterleaving recovers each fixed scalar digit list. -/
theorem decodedCoordinateDigits_encodePrecision
    {depth : ℕ}
    (value : Hat.Precision 3 depth)
    (side : Fin 2) :
    decodedCoordinateDigits (encodePrecision value) side =
      scalarDigits depth (precisionCoordinate value side) := by
  apply List.ext_get
  · rw [decodedCoordinateDigits_length, scalarDigits_length]
  · intro index hleft hright
    change
      (List.ofFn fun digitIndex : Fin (depth + 1) =>
        (hierarchyStepTrit
          ((encodePrecision value).1
            (finProdFinEquiv
              (digitIndex, side)))).1).get
          ⟨index, hleft⟩ =
        (scalarDigits depth
          (precisionCoordinate value side)).get
          ⟨index, hright⟩
    rw [List.get_ofFn]
    simp only [encodePrecision, encodePrecisionPath,
      Equiv.symm_apply_apply,
      hierarchyStepTrit_hatTritStep]
    change
      (scalarDigits depth
        (precisionCoordinate value side)).getD index 0 =
      (scalarDigits depth
        (precisionCoordinate value side)).get
        ⟨index, hright⟩
    exact
      List.getD_eq_get
        (scalarDigits depth
          (precisionCoordinate value side))
        0 ⟨index, hright⟩

/-- Decoding is a left inverse of the canonical hierarchy encoding. -/
@[simp]
theorem decode_encodePrecision
    {depth : ℕ}
    (value : Hat.Precision 3 depth) :
    decodePrecision (encodePrecision value) = value := by
  apply QuadraticAlgebra.ext
  · change
      decodeCoordinate (encodePrecision value) 0 =
        value.re
    rw [decodeCoordinate,
      decodedCoordinateDigits_encodePrecision]
    change
      ((Nat.ofDigits (3 : ℕ)
        (scalarDigits depth value.re) : ℕ) :
          ZMod (Hat.modulus 3 depth)) =
        value.re
    rw [ofDigits_scalarDigits]
    exact ZMod.natCast_zmod_val value.re
  · change
      decodeCoordinate (encodePrecision value) 1 =
        value.im
    rw [decodeCoordinate,
      decodedCoordinateDigits_encodePrecision]
    change
      ((Nat.ofDigits (3 : ℕ)
        (scalarDigits depth value.im) : ℕ) :
          ZMod (Hat.modulus 3 depth)) =
        value.im
    rw [ofDigits_scalarDigits]
    exact ZMod.natCast_zmod_val value.im

/-- The canonical encoding is injective at every precision. -/
theorem encodePrecision_injective
    {depth : ℕ} :
    Function.Injective
      (encodePrecision :
        Hat.Precision 3 depth →
          padicHierarchySystem.LegalPatch depth) := by
  intro left right heq
  have :=
    congrArg decodePrecision heq
  simpa using this

/-- The fixed digit list of a decoded scalar is the list read from the patch. -/
theorem scalarDigits_decodeCoordinate
    {depth : ℕ}
    (patch : padicHierarchySystem.LegalPatch depth)
    (side : Fin 2) :
    scalarDigits depth (decodeCoordinate patch side) =
      decodedCoordinateDigits patch side := by
  let digits := decodedCoordinateDigits patch side
  have hdigits :
      digits.length = depth + 1 ∧
        ∀ digit ∈ digits, digit < 3 :=
    ⟨decodedCoordinateDigits_length patch side,
      fun _ hdigit =>
        decodedCoordinateDigits_lt patch side hdigit⟩
  have hvalue :
      Nat.ofDigits 3 digits < 3 ^ (depth + 1) :=
    Nat.mapsTo_ofDigits (by decide) (depth + 1) hdigits
  have hval :
      (decodeCoordinate patch side).val =
        Nat.ofDigits 3 digits := by
    change
      ((Nat.ofDigits (3 : ℕ) digits : ℕ) :
        ZMod (Hat.modulus 3 depth)).val =
          Nat.ofDigits 3 digits
    apply ZMod.val_cast_of_lt
    simpa [Hat.modulus] using hvalue
  change
    Nat.digitsAppend 3 (depth + 1)
        (decodeCoordinate patch side).val =
      digits
  rw [hval]
  exact
    (Nat.setInvOn_digitsAppend_ofDigits
      (b := 3) (by decide) (depth + 1)).1 hdigits

/-- Reading one digit after decoding returns the trit at that hierarchy slot. -/
theorem scalarDigit_decodeCoordinate
    {depth : ℕ}
    (patch : padicHierarchySystem.LegalPatch depth)
    (side : Fin 2)
    (index : Fin (depth + 1)) :
    scalarDigit depth (decodeCoordinate patch side) index =
      hierarchyStepTrit
        (patch.1 (finProdFinEquiv (index, side))) := by
  apply Fin.ext
  change
    (scalarDigits depth
      (decodeCoordinate patch side)).getD index.1 0 =
      (hierarchyStepTrit
        (patch.1
          (finProdFinEquiv (index, side)))).1
  rw [scalarDigits_decodeCoordinate]
  have hindex :
      index.1 <
        (decodedCoordinateDigits patch side).length := by
    simpa [decodedCoordinateDigits_length] using index.2
  let f : Fin (depth + 1) → ℕ :=
    fun digitIndex =>
      (hierarchyStepTrit
        (patch.1
          (finProdFinEquiv
            (digitIndex, side)))).1
  change
    (List.ofFn f).getD index.1 0 = f index
  rw [List.getD_eq_get
    (List.ofFn f) 0
    ⟨index.1, by simpa using index.2⟩]
  rw [List.get_ofFn]
  rfl

/-- The two decoded coordinates are selected by the corresponding side bit. -/
@[simp]
theorem precisionCoordinate_decodePrecision
    {depth : ℕ}
    (patch : padicHierarchySystem.LegalPatch depth)
    (side : Fin 2) :
    precisionCoordinate (decodePrecision patch) side =
      decodeCoordinate patch side := by
  fin_cases side <;>
    simp [decodePrecision]

/-- On a canonical step, reducing its slot and re-encoding changes nothing. -/
theorem hatTritStep_hierarchyStepTrit_of_canonical
    (step : HierarchyStep)
    (hcanonical :
      ∃ digit : Trit, step = hatTritStep digit) :
    hatTritStep (hierarchyStepTrit step) = step := by
  obtain ⟨digit, rfl⟩ := hcanonical
  simp

/-- Every canonical hierarchy prefix is recovered exactly by decode/encode. -/
@[simp]
theorem encode_decodePrecision
    {depth : ℕ}
    (patch : padicHierarchySystem.LegalPatch depth) :
    encodePrecision (decodePrecision patch) = patch := by
  apply Subtype.ext
  funext rawIndex
  change
    hatTritStep
      (scalarDigit depth
        (precisionCoordinate
          (decodePrecision patch)
          (finProdFinEquiv.symm rawIndex).2)
        (finProdFinEquiv.symm rawIndex).1) =
      patch.1 rawIndex
  rw [precisionCoordinate_decodePrecision]
  rw [scalarDigit_decodeCoordinate]
  have hpair :
      ((finProdFinEquiv.symm rawIndex).1,
        (finProdFinEquiv.symm rawIndex).2) =
        finProdFinEquiv.symm rawIndex :=
    Prod.eta _
  rw [hpair]
  have hraw :
      finProdFinEquiv (finProdFinEquiv.symm rawIndex) =
        rawIndex :=
    Equiv.apply_symm_apply _ _
  rw [hraw]
  exact
    hatTritStep_hierarchyStepTrit_of_canonical
      (patch.1 rawIndex) (patch.2 rawIndex)

/-- Quadratic residues and canonical legal Hat hierarchy prefixes are equivalent. -/
def precisionEquivPadicHierarchyPatch
    (depth : ℕ) :
    Hat.Precision 3 depth ≃
      padicHierarchySystem.LegalPatch depth where
  toFun := encodePrecision
  invFun := decodePrecision
  left_inv := decode_encodePrecision
  right_inv := encode_decodePrecision

/-- The natural representative of a decoded scalar is its deinterleaved digit value. -/
theorem decodeCoordinate_val
    {depth : ℕ}
    (patch : padicHierarchySystem.LegalPatch depth)
    (side : Fin 2) :
    (decodeCoordinate patch side).val =
      Nat.ofDigits 3 (decodedCoordinateDigits patch side) := by
  let digits := decodedCoordinateDigits patch side
  have hdigits :
      digits.length = depth + 1 ∧
        ∀ digit ∈ digits, digit < 3 :=
    ⟨decodedCoordinateDigits_length patch side,
      fun _ hdigit =>
        decodedCoordinateDigits_lt patch side hdigit⟩
  have hvalue :
      Nat.ofDigits 3 digits < 3 ^ (depth + 1) :=
    Nat.mapsTo_ofDigits (by decide) (depth + 1) hdigits
  change
    ((Nat.ofDigits (3 : ℕ) digits : ℕ) :
      ZMod (Hat.modulus 3 depth)).val =
        Nat.ofDigits 3 digits
  apply ZMod.val_cast_of_lt
  simpa [Hat.modulus] using hvalue

/--
Restricting a canonical hierarchy prefix takes the corresponding prefix of
each interleaved ternary coordinate.
-/
theorem decodedCoordinateDigits_project
    {inner outer : ℕ}
    (hio : inner ≤ outer)
    (patch : padicHierarchySystem.LegalPatch outer)
    (side : Fin 2) :
    decodedCoordinateDigits
        (padicHierarchySystem.legalProject hio patch)
        side =
      (decodedCoordinateDigits patch side).take (inner + 1) := by
  apply List.ext_getElem
  · rw [decodedCoordinateDigits_length, List.length_take,
      decodedCoordinateDigits_length]
    simp [Nat.add_le_add_right hio 1]
  · intro index hleft hright
    rw [List.getElem_take]
    let innerIndex : Fin (inner + 1) :=
      ⟨index, by
        simpa [decodedCoordinateDigits_length] using hleft⟩
    let outerIndex : Fin (outer + 1) :=
      ⟨index,
        lt_of_lt_of_le innerIndex.2
          (Nat.add_le_add_right hio 1)⟩
    change
      (decodedCoordinateDigits
        (padicHierarchySystem.legalProject hio patch)
        side)[innerIndex.1]'(by
          simpa [decodedCoordinateDigits_length] using
            innerIndex.2) =
      (decodedCoordinateDigits patch side)[outerIndex.1]'(by
        simpa [decodedCoordinateDigits_length] using
          outerIndex.2)
    rw [show
      (decodedCoordinateDigits
        (padicHierarchySystem.legalProject hio patch)
        side)[innerIndex.1]'(by
          simpa [decodedCoordinateDigits_length] using
            innerIndex.2) =
        (hierarchyStepTrit
          ((padicHierarchySystem.legalProject hio patch).1
            (finProdFinEquiv
              (innerIndex, side)))).1 by
        apply List.getElem_ofFn]
    rw [show
      (decodedCoordinateDigits patch side)[outerIndex.1]'(by
        simpa [decodedCoordinateDigits_length] using
          outerIndex.2) =
        (hierarchyStepTrit
          (patch.1
            (finProdFinEquiv
              (outerIndex, side)))).1 by
        apply List.getElem_ofFn]
    change
      (hierarchyStepTrit
        (patch.1
          ⟨(finProdFinEquiv
            (innerIndex, side)).1,
            lt_of_lt_of_le
              (finProdFinEquiv
                (innerIndex, side)).2
              (padicHierarchyDepth_mono hio)⟩)).1 =
      (hierarchyStepTrit
        (patch.1
          (finProdFinEquiv
            (outerIndex, side)))).1
    congr 3

/-- Hierarchy restriction decodes to scalar modular reduction. -/
theorem decodeCoordinate_project
    {inner outer : ℕ}
    (hio : inner ≤ outer)
    (patch : padicHierarchySystem.LegalPatch outer)
    (side : Fin 2) :
    decodeCoordinate
        (padicHierarchySystem.legalProject hio patch)
        side =
      Hat.scalarReduce 3 hio
        (decodeCoordinate patch side) := by
  let digits := decodedCoordinateDigits patch side
  have hdigits :
      ∀ digit ∈ digits, digit < 3 :=
    fun _ hdigit =>
      decodedCoordinateDigits_lt patch side hdigit
  change
    ((Nat.ofDigits (3 : ℕ)
      (decodedCoordinateDigits
        (padicHierarchySystem.legalProject hio patch)
        side) : ℕ) :
      ZMod (Hat.modulus 3 inner)) =
      Hat.scalarReduce 3 hio
        (decodeCoordinate patch side)
  rw [decodedCoordinateDigits_project]
  unfold Hat.scalarReduce
  rw [ZMod.castHom_apply, ZMod.cast_eq_val]
  rw [decodeCoordinate_val]
  have htruncate :
      Nat.ofDigits 3 digits % 3 ^ (inner + 1) =
        Nat.ofDigits 3 (digits.take (inner + 1)) :=
    Nat.ofDigits_mod_pow_eq_ofDigits_take
      (inner + 1) (by decide) digits hdigits
  rw [← htruncate]
  change
    ((Nat.ofDigits 3 digits % 3 ^ (inner + 1) : ℕ) :
      ZMod (3 ^ (inner + 1))) =
    ((Nat.ofDigits 3 digits : ℕ) :
      ZMod (3 ^ (inner + 1)))
  exact
    ZMod.natCast_mod
      (Nat.ofDigits 3 digits)
      (3 ^ (inner + 1))

/-- Hierarchy restriction decodes to quadratic modular reduction. -/
theorem decodePrecision_project
    {inner outer : ℕ}
    (hio : inner ≤ outer)
    (patch : padicHierarchySystem.LegalPatch outer) :
    decodePrecision
        (padicHierarchySystem.legalProject hio patch) =
      Hat.reduce 3 hio (decodePrecision patch) := by
  apply QuadraticAlgebra.ext
  · exact decodeCoordinate_project hio patch 0
  · exact decodeCoordinate_project hio patch 1

/-- Encoding is natural from modular reduction to hierarchy restriction. -/
theorem encodePrecision_project
    {inner outer : ℕ}
    (hio : inner ≤ outer)
    (value : Hat.Precision 3 outer) :
    padicHierarchySystem.legalProject hio
        (encodePrecision value) =
      encodePrecision (Hat.reduce 3 hio value) := by
  apply
    (precisionEquivPadicHierarchyPatch inner).symm.injective
  change
    decodePrecision
        (padicHierarchySystem.legalProject hio
          (encodePrecision value)) =
      decodePrecision
        (encodePrecision (Hat.reduce 3 hio value))
  rw [decodePrecision_project, decode_encodePrecision,
    decode_encodePrecision]

/-- One pair of trits is the canonical nine-way two-step `H → H → H` address. -/
abbrev HPairAddress :=
  Trit × Trit

theorem hPairAddress_card :
    Fintype.card HPairAddress = 9 := by
  decide

/-- The published one-step `H` word itself has exactly three `H` children. -/
theorem direct_h_child_count :
    incidence H H = 3 := by
  decide

/-- Finite presentation inherited from the two scalar coordinates. -/
noncomputable instance precisionThreeFintype
    (depth : ℕ) :
    Fintype (Hat.Precision 3 depth) :=
  Fintype.ofEquiv
    (ZMod (Hat.modulus 3 depth) ×
      ZMod (Hat.modulus 3 depth))
    (QuadraticAlgebra.equivProd
      (-1 : ZMod (Hat.modulus 3 depth))
      (3 : ZMod (Hat.modulus 3 depth))).symm

/-- A quadratic precision-`n` residue has exactly `9^(n+1)` values. -/
theorem precisionThree_card
    (depth : ℕ) :
    Fintype.card (Hat.Precision 3 depth) =
      9 ^ (depth + 1) := by
  let scalar := ZMod (Hat.modulus 3 depth)
  calc
    Fintype.card (Hat.Precision 3 depth) =
        Fintype.card (scalar × scalar) :=
      Fintype.card_congr
        (QuadraticAlgebra.equivProd
          (-1 : scalar) (3 : scalar))
    _ = (3 ^ (depth + 1)) *
        (3 ^ (depth + 1)) := by
      rw [Fintype.card_prod, ZMod.card]
      rfl
    _ = 9 ^ (depth + 1) := by
      rw [← mul_pow]
      norm_num

/-- Native quadratic multiplication on canonical Hat hierarchy prefixes. -/
def hierarchyPadicFold
    (depth : ℕ)
    (left right : padicHierarchySystem.LegalPatch depth) :
    padicHierarchySystem.LegalPatch depth :=
  encodePrecision
    (decodePrecision left * decodePrecision right)

@[simp]
theorem decode_hierarchyPadicFold
    (depth : ℕ)
    (left right : padicHierarchySystem.LegalPatch depth) :
    decodePrecision (hierarchyPadicFold depth left right) =
      decodePrecision left * decodePrecision right := by
  exact decode_encodePrecision _

/-- Quadratic Fold commutes with every hierarchy restriction. -/
theorem hierarchyPadicFold_project
    {inner outer : ℕ}
    (hio : inner ≤ outer)
    (left right : padicHierarchySystem.LegalPatch outer) :
    padicHierarchySystem.legalProject hio
        (hierarchyPadicFold outer left right) =
      hierarchyPadicFold inner
        (padicHierarchySystem.legalProject hio left)
        (padicHierarchySystem.legalProject hio right) := by
  unfold hierarchyPadicFold
  rw [encodePrecision_project, map_mul,
    decodePrecision_project, decodePrecision_project]

/--
Scale-indexed quadratic 3-adic arithmetic on actual legal Hat hierarchy
addresses.
-/
def hierarchyPadicArithmetic :
    ScaleIndexedEEPArithmetic padicHierarchySystem where
  Value depth := Hat.Precision 3 depth
  op := fun _ left right => left * right
  semanticProject hio := Hat.reduce 3 hio
  semanticProject_refl value :=
    Hat.reduce_refl 3 _ value
  semanticProject_trans him hmo value :=
    Hat.reduce_trans 3 him hmo value
  op_project hio left right :=
    map_mul (Hat.reduce 3 hio) left right
  value := fun _ patch => decodePrecision patch
  value_project hio patch :=
    decodePrecision_project hio patch
  fold := hierarchyPadicFold
  fold_project hio left right :=
    hierarchyPadicFold_project hio left right
  value_fold depth left right :=
    decode_hierarchyPadicFold depth left right
  represents _ value :=
    ⟨encodePrecision value, decode_encodePrecision value⟩

/-- Conjugation transported to the same canonical Hat hierarchy carrier. -/
def hierarchyPadicConjugate
    {depth : ℕ}
    (patch : padicHierarchySystem.LegalPatch depth) :
    padicHierarchySystem.LegalPatch depth :=
  encodePrecision (Hat.conj (decodePrecision patch))

@[simp]
theorem decode_hierarchyPadicConjugate
    {depth : ℕ}
    (patch : padicHierarchySystem.LegalPatch depth) :
    decodePrecision (hierarchyPadicConjugate patch) =
      Hat.conj (decodePrecision patch) := by
  exact decode_encodePrecision _

/-- Conjugation commutes with hierarchy restriction. -/
theorem hierarchyPadicConjugate_project
    {inner outer : ℕ}
    (hio : inner ≤ outer)
    (patch : padicHierarchySystem.LegalPatch outer) :
    padicHierarchySystem.legalProject hio
        (hierarchyPadicConjugate patch) =
      hierarchyPadicConjugate
        (padicHierarchySystem.legalProject hio patch) := by
  unfold hierarchyPadicConjugate
  rw [encodePrecision_project, Hat.reduce_conj,
    decodePrecision_project]

/-- Inflation transported to the same canonical Hat hierarchy carrier. -/
def hierarchyPadicInflate
    {depth : ℕ}
    (patch : padicHierarchySystem.LegalPatch depth) :
    padicHierarchySystem.LegalPatch depth :=
  encodePrecision
    ((Hat.eta : Hat.Precision 3 depth) *
      decodePrecision patch)

@[simp]
theorem decode_hierarchyPadicInflate
    {depth : ℕ}
    (patch : padicHierarchySystem.LegalPatch depth) :
    decodePrecision (hierarchyPadicInflate patch) =
      (Hat.eta : Hat.Precision 3 depth) *
        decodePrecision patch := by
  exact decode_encodePrecision _

/-- Inflation commutes with hierarchy restriction. -/
theorem hierarchyPadicInflate_project
    {inner outer : ℕ}
    (hio : inner ≤ outer)
    (patch : padicHierarchySystem.LegalPatch outer) :
    padicHierarchySystem.legalProject hio
        (hierarchyPadicInflate patch) =
      hierarchyPadicInflate
        (padicHierarchySystem.legalProject hio patch) := by
  unfold hierarchyPadicInflate
  rw [encodePrecision_project, Hat.reduce_eta_mul,
    decodePrecision_project]

/-- Deflation transported to the same canonical Hat hierarchy carrier. -/
def hierarchyPadicDeflate
    {depth : ℕ}
    (patch : padicHierarchySystem.LegalPatch depth) :
    padicHierarchySystem.LegalPatch depth :=
  encodePrecision
    ((Hat.etaInv : Hat.Precision 3 depth) *
      decodePrecision patch)

@[simp]
theorem decode_hierarchyPadicDeflate
    {depth : ℕ}
    (patch : padicHierarchySystem.LegalPatch depth) :
    decodePrecision (hierarchyPadicDeflate patch) =
      (Hat.etaInv : Hat.Precision 3 depth) *
        decodePrecision patch := by
  exact decode_encodePrecision _

/-- Deflation commutes with hierarchy restriction. -/
theorem hierarchyPadicDeflate_project
    {inner outer : ℕ}
    (hio : inner ≤ outer)
    (patch : padicHierarchySystem.LegalPatch outer) :
    padicHierarchySystem.legalProject hio
        (hierarchyPadicDeflate patch) =
      hierarchyPadicDeflate
        (padicHierarchySystem.legalProject hio patch) := by
  unfold hierarchyPadicDeflate
  rw [encodePrecision_project, Hat.reduce_etaInv_mul,
    decodePrecision_project]

/-- Encode a complete quadratic 3-adic state as a legal Hat hierarchy branch. -/
def padicStateToHierarchyBranch
    (state : Hat.PadicState 3) :
    padicHierarchySystem.Branch where
  patch depth :=
    encodePrecision (state.residue depth)
  projective hio := by
    rw [encodePrecision_project, state.compatible hio]

/-- Decode a legal canonical Hat hierarchy branch as a quadratic 3-adic state. -/
def hierarchyBranchToPadicState
    (branch : padicHierarchySystem.Branch) :
    Hat.PadicState 3 where
  residue depth :=
    decodePrecision (branch.patch depth)
  compatible hio := by
    rw [← decodePrecision_project hio (branch.patch _)]
    rw [branch.projective hio]

theorem padicHierarchyBranch_ext
    {left right : padicHierarchySystem.Branch}
    (hpatch : left.patch = right.patch) :
    left = right := by
  cases left
  cases right
  cases hpatch
  rfl

/--
The inverse limit of canonical legal Hat hierarchy addresses is exactly the
quadratic 3-adic Einstein coefficient tower.
-/
def padicStateEquivHierarchyBranch :
    Hat.PadicState 3 ≃
      padicHierarchySystem.Branch where
  toFun := padicStateToHierarchyBranch
  invFun := hierarchyBranchToPadicState
  left_inv state := by
    apply Hat.PadicState.ext
    funext depth
    exact decode_encodePrecision _
  right_inv branch := by
    apply padicHierarchyBranch_ext
    funext depth
    exact encode_decodePrecision _

/-- Conjugation of every finite hierarchy residue defines a global branch. -/
def conjugateHierarchyBranch
    (branch : padicHierarchySystem.Branch) :
    padicHierarchySystem.Branch where
  patch depth :=
    hierarchyPadicConjugate (branch.patch depth)
  projective hio := by
    rw [hierarchyPadicConjugate_project,
      branch.projective hio]

/-- Inflation of every finite hierarchy residue defines a global branch. -/
def inflateHierarchyBranch
    (branch : padicHierarchySystem.Branch) :
    padicHierarchySystem.Branch where
  patch depth :=
    hierarchyPadicInflate (branch.patch depth)
  projective hio := by
    rw [hierarchyPadicInflate_project,
      branch.projective hio]

/-- The inverse-limit equivalence transports p-adic multiplication to Fold. -/
theorem padicStateToHierarchyBranch_mul
    (left right : Hat.PadicState 3) :
    padicStateToHierarchyBranch
        (Hat.PadicState.mul left right) =
      hierarchyPadicArithmetic.foldBranch
        (padicStateToHierarchyBranch left)
        (padicStateToHierarchyBranch right) := by
  apply padicHierarchyBranch_ext
  funext depth
  apply
    (precisionEquivPadicHierarchyPatch depth).symm.injective
  change
    decodePrecision
        (encodePrecision
          (left.residue depth *
            right.residue depth)) =
      decodePrecision
        (hierarchyPadicFold depth
          (encodePrecision (left.residue depth))
          (encodePrecision (right.residue depth)))
  rw [decode_encodePrecision,
    decode_hierarchyPadicFold,
    decode_encodePrecision,
    decode_encodePrecision]

/-- The inverse-limit equivalence transports p-adic conjugation exactly. -/
theorem padicStateToHierarchyBranch_conjugate
    (state : Hat.PadicState 3) :
    padicStateToHierarchyBranch
        (Hat.PadicState.conjugate state) =
      conjugateHierarchyBranch
        (padicStateToHierarchyBranch state) := by
  apply padicHierarchyBranch_ext
  funext depth
  apply
    (precisionEquivPadicHierarchyPatch depth).symm.injective
  change
    decodePrecision
        (encodePrecision
          (Hat.conj (state.residue depth))) =
      decodePrecision
        (hierarchyPadicConjugate
          (encodePrecision (state.residue depth)))
  rw [decode_encodePrecision,
    decode_hierarchyPadicConjugate,
    decode_encodePrecision]

/-- The inverse-limit equivalence transports p-adic inflation exactly. -/
theorem padicStateToHierarchyBranch_inflate
    (state : Hat.PadicState 3) :
    padicStateToHierarchyBranch
        (Hat.PadicState.inflate state) =
      inflateHierarchyBranch
        (padicStateToHierarchyBranch state) := by
  apply padicHierarchyBranch_ext
  funext depth
  apply
    (precisionEquivPadicHierarchyPatch depth).symm.injective
  change
    decodePrecision
        (encodePrecision
          ((Hat.eta : Hat.Precision 3 depth) *
            state.residue depth)) =
      decodePrecision
        (hierarchyPadicInflate
          (encodePrecision (state.residue depth)))
  rw [decode_encodePrecision,
    decode_hierarchyPadicInflate,
    decode_encodePrecision]

end HatHull
end EEPRH
