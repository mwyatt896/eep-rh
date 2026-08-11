import EEPRH.HatHull.APBridge
import EEPRH.ScaleIndexedEEP
import Mathlib.Data.ZMod.Basic

/-!
# A constructed scale arithmetic on Hat hierarchy addresses

This file removes another abstract placeholder.  Every typed Hat hierarchy
step has a finite child-slot number.  Reducing that slot modulo two gives one
coefficient of a formal series over `F₂`.  Restricting the observed hierarchy
forgets high coefficients.

Multiplication is truncated Cauchy convolution.  It is projectively natural:
the coefficient below a cutoff depends only on coefficients below that
cutoff.  The encoder uses the first two `H`-inside-`H` child slots, so every
finite coefficient vector has a legal Hat hierarchy representative.

The resulting Fold:

1. reads the two finite hierarchy residues;
2. multiplies them by exact truncated convolution; and
3. emits a legal `H` hierarchy prefix on the same carrier.

This is an exact fixed-carrier arithmetic on the source-visible Hat hierarchy.
It is not yet the full two-dimensional opaque Hat serialization; that
requires the affine/border-forcing hull layer.
-/

namespace EEPRH
namespace HatHull

open MetaTile

/-- Finite coefficient prefix of an `F₂[[t]]` hierarchy value. -/
abbrev SeriesValue (depth : ℕ) :=
  Fin depth → ZMod 2

/-- Forget coefficients at and above a smaller hierarchy depth. -/
def restrictSeries
    {inner outer : ℕ}
    (hio : inner ≤ outer)
    (value : SeriesValue outer) :
    SeriesValue inner :=
  fun index => value ⟨index.1, lt_of_lt_of_le index.2 hio⟩

theorem restrictSeries_refl
    {depth : ℕ}
    (value : SeriesValue depth) :
    restrictSeries (le_refl depth) value = value := by
  funext index
  rfl

theorem restrictSeries_trans
    {inner middle outer : ℕ}
    (him : inner ≤ middle)
    (hmo : middle ≤ outer)
    (value : SeriesValue outer) :
    restrictSeries him (restrictSeries hmo value) =
      restrictSeries (him.trans hmo) value := by
  funext index
  rfl

/-- Truncated Cauchy product over `F₂`. -/
def seriesMul
    {depth : ℕ}
    (left right : SeriesValue depth) :
    SeriesValue depth :=
  fun degree =>
    ∑ index : Fin (degree.1 + 1),
      left
          ⟨index.1,
            lt_of_le_of_lt
              (Nat.le_of_lt_succ index.2)
              degree.2⟩ *
        right
          ⟨degree.1 - index.1,
            lt_of_le_of_lt
              (Nat.sub_le degree.1 index.1)
              degree.2⟩

/-- Low coefficients of a product do not depend on discarded high inputs. -/
theorem seriesMul_restrict
    {inner outer : ℕ}
    (hio : inner ≤ outer)
    (left right : SeriesValue outer) :
    restrictSeries hio (seriesMul left right) =
      seriesMul
        (restrictSeries hio left)
        (restrictSeries hio right) := by
  funext degree
  rfl

/-- Reduce an arbitrary source-visible child slot to one binary coefficient. -/
def stepCoefficient (step : HierarchyStep) : ZMod 2 :=
  step.2.1

/-- Read the finite series represented by a legal hierarchy prefix. -/
def decodePrefix
    (depth : ℕ)
    (path : hierarchySystem.LegalPatch depth) :
    SeriesValue depth :=
  fun index => stepCoefficient (path.1 index)

/-- Decoding commutes with hierarchy restriction. -/
theorem decodePrefix_restrict
    {inner outer : ℕ}
    (hio : inner ≤ outer)
    (path : hierarchySystem.LegalPatch outer) :
    decodePrefix inner (hierarchySystem.legalProject hio path) =
      restrictSeries hio (decodePrefix outer path) := by
  rfl

/--
Encode one binary coefficient using one of the first two `H` child slots.
Both slots contain an `H`, so these steps concatenate indefinitely.
-/
def encodedStep (coefficient : ZMod 2) : HierarchyStep :=
  ⟨H,
    ⟨coefficient.val,
      by
        have hval : coefficient.val < 2 := ZMod.val_lt coefficient
        change coefficient.val < 10
        omega⟩⟩

@[simp]
theorem encodedStep_parent (coefficient : ZMod 2) :
    (encodedStep coefficient).parent = H :=
  rfl

@[simp]
theorem encodedStep_child (coefficient : ZMod 2) :
    (encodedStep coefficient).child = H := by
  have hval : coefficient.val < 2 := ZMod.val_lt coefficient
  interval_cases h : coefficient.val <;>
    simp [HierarchyStep.child, childType, encodedStep,
      substitutionWord, h]

@[simp]
theorem encodedStep_coefficient (coefficient : ZMod 2) :
    stepCoefficient (encodedStep coefficient) = coefficient := by
  simp [stepCoefficient, encodedStep, ZMod.natCast_zmod_val]

/-- Canonical legal Hat hierarchy representative of a finite series. -/
def encodeSeries
    {depth : ℕ}
    (value : SeriesValue depth) :
    hierarchySystem.LegalPatch depth :=
  ⟨fun index => encodedStep (value index),
    by
      intro index hasNext
      simp⟩

/-- Encoding is a section of the hierarchy residue map. -/
@[simp]
theorem decode_encode
    {depth : ℕ}
    (value : SeriesValue depth) :
    decodePrefix depth (encodeSeries value) = value := by
  funext index
  exact encodedStep_coefficient (value index)

/-- Canonical encoding commutes with hierarchy restriction. -/
theorem encode_restrict
    {inner outer : ℕ}
    (hio : inner ≤ outer)
    (value : SeriesValue outer) :
    hierarchySystem.legalProject hio (encodeSeries value) =
      encodeSeries (restrictSeries hio value) := by
  apply Subtype.ext
  funext index
  rfl

/-- Public fixed-carrier Fold on source-visible Hat hierarchy prefixes. -/
def hierarchyFold
    (depth : ℕ)
    (left right : hierarchySystem.LegalPatch depth) :
    hierarchySystem.LegalPatch depth :=
  encodeSeries
    (seriesMul (decodePrefix depth left) (decodePrefix depth right))

/-- Fold commutes with every hierarchy restriction. -/
theorem hierarchyFold_restrict
    {inner outer : ℕ}
    (hio : inner ≤ outer)
    (left right : hierarchySystem.LegalPatch outer) :
    hierarchySystem.legalProject hio
        (hierarchyFold outer left right) =
      hierarchyFold inner
        (hierarchySystem.legalProject hio left)
        (hierarchySystem.legalProject hio right) := by
  change
    hierarchySystem.legalProject hio
        (encodeSeries
          (seriesMul (decodePrefix outer left)
            (decodePrefix outer right))) =
      encodeSeries
        (seriesMul
          (decodePrefix inner
            (hierarchySystem.legalProject hio left))
          (decodePrefix inner
            (hierarchySystem.legalProject hio right)))
  rw [encode_restrict, seriesMul_restrict]
  rw [decodePrefix_restrict hio left, decodePrefix_restrict hio right]

/-- Fold computes exact truncated series multiplication. -/
theorem decode_hierarchyFold
    (depth : ℕ)
    (left right : hierarchySystem.LegalPatch depth) :
    decodePrefix depth (hierarchyFold depth left right) =
      seriesMul (decodePrefix depth left) (decodePrefix depth right) := by
  exact decode_encode _

/--
Zero-argument construction of scale-indexed multiplication on the concrete
Hat hierarchy system.
-/
def hierarchySeriesArithmetic :
    ScaleIndexedEEPArithmetic hierarchySystem where
  Value := SeriesValue
  op := fun _ => seriesMul
  semanticProject := restrictSeries
  semanticProject_refl := restrictSeries_refl
  semanticProject_trans := restrictSeries_trans
  op_project := seriesMul_restrict
  value := decodePrefix
  value_project := decodePrefix_restrict
  fold := hierarchyFold
  fold_project := hierarchyFold_restrict
  value_fold := decode_hierarchyFold
  represents := by
    intro depth value
    exact ⟨encodeSeries value, decode_encode value⟩

end HatHull
end EEPRH
