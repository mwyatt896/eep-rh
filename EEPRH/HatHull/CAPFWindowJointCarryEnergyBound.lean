import EEPRH.HatHull.CAPFWindowCollisionCarryBounds
import EEPRH.HatHull.CAPFWindowFirstPassageCarryCertificate

/-!
# Sharp all-depth energy bound for stopped zero-return carries

This file joins the two exact halves of a stopped code collision:

* forward first-passage reachability contracts the expanding embedding; and
* backward zero-coreachability contracts the conjugate embedding.

The authenticated 132-edge table supplies the sharp one-digit estimates
`|d₊| < 21` and `|d₋| < 2`.  The two geometric recurrences then give the
uniform all-depth bounds `|c₊| < 28` and `|c₋| < 7` independently in both
CAP frequency channels.  Hence each integral Minkowski form is at most
`28²+7²=833`.

No word-depth cutoff, sampled window, or floating-point calculation occurs.
-/

namespace EEPRH.HatHull.CAPFWindowJointCarryEnergyBound

open CAPReturnFourierModule
open CAPMinkowskiTorus
open CAPInternalWindowIFS
open CAPWindowContactScaffold
open CAPFWindowFirstReturn
open CAPFWindowFirstPassageTerminalPacking
open CAPFWindowFirstPassageCarryCertificate
open CAPFWindowCollisionCarryBounds
open AnalyticEEP.NativeHatFrequencyModule

noncomputable section

/-! ## Coordinate recurrences -/

theorem capRealFrequency_inflate
    (coefficient : CAPCoeff) :
    capRealFrequency (capInflate coefficient) =
      inflateFrequency (capRealFrequency coefficient) := by
  rcases coefficient with ⟨⟨a, b⟩, ⟨c, d⟩⟩
  ext <;> simp [capRealFrequency, capInflate, capEta,
    inflateFrequency, Hat.eta]

theorem capXiFrequency_inflate
    (coefficient : CAPCoeff) :
    capXiFrequency (capInflate coefficient) =
      inflateFrequency (capXiFrequency coefficient) := by
  rcases coefficient with ⟨⟨a, b⟩, ⟨c, d⟩⟩
  ext <;> simp [capXiFrequency, capInflate, capEta,
    inflateFrequency, Hat.eta]

theorem capRealFrequency_deflate
    (coefficient : CAPCoeff) :
    capRealFrequency (capDeflate coefficient) =
      deflateFrequency (capRealFrequency coefficient) := by
  have inflated := congrArg capRealFrequency
    (capInflate_capDeflate coefficient)
  rw [capRealFrequency_inflate] at inflated
  rw [← inflated, deflateFrequency_inflateFrequency]

theorem capXiFrequency_deflate
    (coefficient : CAPCoeff) :
    capXiFrequency (capDeflate coefficient) =
      deflateFrequency (capXiFrequency coefficient) := by
  have inflated := congrArg capXiFrequency
    (capInflate_capDeflate coefficient)
  rw [capXiFrequency_inflate] at inflated
  rw [← inflated, deflateFrequency_inflateFrequency]

/-- The two independent quadratic-frequency channels of a CAP coefficient. -/
inductive CAPFrequencyChannel
  | real
  | xi
  deriving DecidableEq

/-- Select one of the two `Z[η]` channels. -/
def channelFrequency
    (channel : CAPFrequencyChannel)
    (coefficient : CAPCoeff) : HatFrequency :=
  match channel with
  | .real => capRealFrequency coefficient
  | .xi => capXiFrequency coefficient

@[simp] theorem channelFrequency_zero
    (channel : CAPFrequencyChannel) :
    channelFrequency channel 0 = 0 := by
  cases channel <;> rfl

@[simp] theorem channelFrequency_add
    (channel : CAPFrequencyChannel)
    (left right : CAPCoeff) :
    channelFrequency channel (left + right) =
      channelFrequency channel left +
        channelFrequency channel right := by
  cases channel <;>
    rcases left with ⟨⟨a, b⟩, ⟨c, d⟩⟩ <;>
    rcases right with ⟨⟨e, f⟩, ⟨g, h⟩⟩ <;>
    rfl

@[simp] theorem channelFrequency_sub
    (channel : CAPFrequencyChannel)
    (left right : CAPCoeff) :
    channelFrequency channel (left - right) =
      channelFrequency channel left -
        channelFrequency channel right := by
  cases channel <;>
    rcases left with ⟨⟨a, b⟩, ⟨c, d⟩⟩ <;>
    rcases right with ⟨⟨e, f⟩, ⟨g, h⟩⟩ <;>
    rfl

@[simp] theorem channelFrequency_inflate
    (channel : CAPFrequencyChannel)
    (coefficient : CAPCoeff) :
    channelFrequency channel (capInflate coefficient) =
      inflateFrequency (channelFrequency channel coefficient) := by
  cases channel
  · exact capRealFrequency_inflate coefficient
  · exact capXiFrequency_inflate coefficient

@[simp] theorem channelFrequency_deflate
    (channel : CAPFrequencyChannel)
    (coefficient : CAPCoeff) :
    channelFrequency channel (capDeflate coefficient) =
      deflateFrequency (channelFrequency channel coefficient) := by
  cases channel
  · exact capRealFrequency_deflate coefficient
  · exact capXiFrequency_deflate coefficient

/-- Deflation contracts the expanding embedding by the conjugate root. -/
theorem expandingCoordinate_deflate
    (frequency : HatFrequency) :
    expandingCoordinate (deflateFrequency frequency) =
      etaConjReal * expandingCoordinate frequency := by
  have inflated :=
    expandingCoordinate_inflate (deflateFrequency frequency)
  rw [inflateFrequency_deflateFrequency] at inflated
  calc
    expandingCoordinate (deflateFrequency frequency) =
        (etaConjReal * AnalyticEEP.etaReal) *
          expandingCoordinate (deflateFrequency frequency) := by
      rw [mul_comm etaConjReal AnalyticEEP.etaReal,
        etaReal_mul_etaConjReal, one_mul]
    _ = etaConjReal *
          (AnalyticEEP.etaReal *
            expandingCoordinate (deflateFrequency frequency)) := by
      ring
    _ = etaConjReal * expandingCoordinate frequency := by
      rw [← inflated]

@[simp] theorem expandingCoordinate_channel_add
    (channel : CAPFrequencyChannel)
    (left right : CAPCoeff) :
    expandingCoordinate (channelFrequency channel (left + right)) =
      expandingCoordinate (channelFrequency channel left) +
        expandingCoordinate (channelFrequency channel right) := by
  rw [channelFrequency_add]
  rcases channelFrequency channel left with ⟨a, b⟩
  rcases channelFrequency channel right with ⟨c, d⟩
  simp [expandingCoordinate]
  ring

@[simp] theorem expandingCoordinate_channel_sub
    (channel : CAPFrequencyChannel)
    (left right : CAPCoeff) :
    expandingCoordinate (channelFrequency channel (left - right)) =
      expandingCoordinate (channelFrequency channel left) -
        expandingCoordinate (channelFrequency channel right) := by
  rw [channelFrequency_sub]
  rcases channelFrequency channel left with ⟨a, b⟩
  rcases channelFrequency channel right with ⟨c, d⟩
  simp [expandingCoordinate]
  ring

@[simp] theorem contractingCoordinate_channel_add
    (channel : CAPFrequencyChannel)
    (left right : CAPCoeff) :
    contractingCoordinate (channelFrequency channel (left + right)) =
      contractingCoordinate (channelFrequency channel left) +
        contractingCoordinate (channelFrequency channel right) := by
  rw [channelFrequency_add]
  rcases channelFrequency channel left with ⟨a, b⟩
  rcases channelFrequency channel right with ⟨c, d⟩
  simp [contractingCoordinate]
  ring

@[simp] theorem contractingCoordinate_channel_sub
    (channel : CAPFrequencyChannel)
    (left right : CAPCoeff) :
    contractingCoordinate (channelFrequency channel (left - right)) =
      contractingCoordinate (channelFrequency channel left) -
        contractingCoordinate (channelFrequency channel right) := by
  rw [channelFrequency_sub]
  rcases channelFrequency channel left with ⟨a, b⟩
  rcases channelFrequency channel right with ⟨c, d⟩
  simp [contractingCoordinate]
  ring

/-- Channelwise expanding-coordinate form of one forward descent. -/
theorem expandingCoordinate_descendShift
    (channel : CAPFrequencyChannel)
    (shift : CAPCoeff)
    (leftEdge rightEdge : CAPWindowEdge) :
    expandingCoordinate
        (channelFrequency channel
          (descendShift shift leftEdge rightEdge)) =
      etaConjReal *
        (expandingCoordinate (channelFrequency channel shift) +
          expandingCoordinate
            (channelFrequency channel
              (edgeCoefficientTranslation rightEdge)) -
          expandingCoordinate
            (channelFrequency channel
              (edgeCoefficientTranslation leftEdge))) := by
  rw [descendShift, channelFrequency_deflate,
    expandingCoordinate_deflate,
    expandingCoordinate_channel_sub,
    expandingCoordinate_channel_add]

/-- Channelwise contracting-coordinate form of one reverse ascent. -/
theorem contractingCoordinate_ascendShift
    (channel : CAPFrequencyChannel)
    (child : CAPCoeff)
    (leftEdge rightEdge : CAPWindowEdge) :
    contractingCoordinate
        (channelFrequency channel
          (ascendShift child leftEdge rightEdge)) =
      etaConjReal *
          contractingCoordinate (channelFrequency channel child) -
        contractingCoordinate
          (channelFrequency channel
            (edgeCoefficientTranslation rightEdge)) +
        contractingCoordinate
          (channelFrequency channel
            (edgeCoefficientTranslation leftEdge)) := by
  rw [ascendShift, contractingCoordinate_channel_add,
    contractingCoordinate_channel_sub,
    channelFrequency_inflate, contractingCoordinate_inflate]

/-! ## Sharp one-step invariant estimates -/

theorem abs_expandingCoordinate_edge_channel_lt
    (channel : CAPFrequencyChannel)
    (edge : CAPWindowEdge) :
    |expandingCoordinate
      (channelFrequency channel
        (edgeCoefficientTranslation edge))| < 21 := by
  cases channel
  · exact abs_expandingCoordinate_edge_real_lt edge
  · exact abs_expandingCoordinate_edge_xi_lt edge

theorem abs_contractingCoordinate_edge_channel_lt
    (channel : CAPFrequencyChannel)
    (edge : CAPWindowEdge) :
    |contractingCoordinate
      (channelFrequency channel
        (edgeCoefficientTranslation edge))| < 2 := by
  cases channel
  · exact abs_contractingCoordinate_edge_real_lt edge
  · exact abs_contractingCoordinate_edge_xi_lt edge

/-- The open expanding-coordinate ball of radius `28` is invariant under
every forward paired descent. -/
theorem abs_expandingCoordinate_descendShift_lt_28
    (channel : CAPFrequencyChannel)
    (shift : CAPCoeff)
    (leftEdge rightEdge : CAPWindowEdge)
    (shift_bound :
      |expandingCoordinate (channelFrequency channel shift)| < 28) :
    |expandingCoordinate
      (channelFrequency channel
        (descendShift shift leftEdge rightEdge))| < 28 := by
  rw [expandingCoordinate_descendShift, abs_mul,
    abs_of_pos etaConjReal_pos]
  have triangle :
      |expandingCoordinate (channelFrequency channel shift) +
          expandingCoordinate
            (channelFrequency channel
              (edgeCoefficientTranslation rightEdge)) -
          expandingCoordinate
            (channelFrequency channel
              (edgeCoefficientTranslation leftEdge))| ≤
        |expandingCoordinate (channelFrequency channel shift)| +
          |expandingCoordinate
            (channelFrequency channel
              (edgeCoefficientTranslation rightEdge))| +
          |expandingCoordinate
            (channelFrequency channel
              (edgeCoefficientTranslation leftEdge))| := by
    calc
      |expandingCoordinate (channelFrequency channel shift) +
          expandingCoordinate
            (channelFrequency channel
              (edgeCoefficientTranslation rightEdge)) -
          expandingCoordinate
            (channelFrequency channel
              (edgeCoefficientTranslation leftEdge))| ≤
          |expandingCoordinate (channelFrequency channel shift) +
            expandingCoordinate
              (channelFrequency channel
                (edgeCoefficientTranslation rightEdge))| +
          |expandingCoordinate
            (channelFrequency channel
              (edgeCoefficientTranslation leftEdge))| :=
        abs_sub _ _
      _ ≤
          (|expandingCoordinate (channelFrequency channel shift)| +
            |expandingCoordinate
              (channelFrequency channel
                (edgeCoefficientTranslation rightEdge))|) +
          |expandingCoordinate
            (channelFrequency channel
              (edgeCoefficientTranslation leftEdge))| :=
        by
          have h :=
            abs_add_le
              (expandingCoordinate
                (channelFrequency channel shift))
              (expandingCoordinate
                (channelFrequency channel
                  (edgeCoefficientTranslation rightEdge)))
          linarith
  have inside_lt :
      |expandingCoordinate (channelFrequency channel shift) +
          expandingCoordinate
            (channelFrequency channel
              (edgeCoefficientTranslation rightEdge)) -
          expandingCoordinate
            (channelFrequency channel
              (edgeCoefficientTranslation leftEdge))| < 70 := by
    have right_bound :=
      abs_expandingCoordinate_edge_channel_lt channel rightEdge
    have left_bound :=
      abs_expandingCoordinate_edge_channel_lt channel leftEdge
    linarith
  calc
    etaConjReal *
        |expandingCoordinate (channelFrequency channel shift) +
          expandingCoordinate
            (channelFrequency channel
              (edgeCoefficientTranslation rightEdge)) -
          expandingCoordinate
            (channelFrequency channel
              (edgeCoefficientTranslation leftEdge))| <
        etaConjReal * 70 :=
      mul_lt_mul_of_pos_left inside_lt etaConjReal_pos
    _ < ((2 : ℝ) / 5) * 70 :=
      mul_lt_mul_of_pos_right etaConjReal_lt_two_fifths
        (by norm_num)
    _ = 28 := by norm_num

/-- The open contracting-coordinate ball of radius `7` is invariant under
every reverse paired ascent. -/
theorem abs_contractingCoordinate_ascendShift_lt_7
    (channel : CAPFrequencyChannel)
    (child : CAPCoeff)
    (leftEdge rightEdge : CAPWindowEdge)
    (child_bound :
      |contractingCoordinate (channelFrequency channel child)| < 7) :
    |contractingCoordinate
      (channelFrequency channel
        (ascendShift child leftEdge rightEdge))| < 7 := by
  rw [contractingCoordinate_ascendShift]
  have triangle :
      |etaConjReal *
            contractingCoordinate (channelFrequency channel child) -
          contractingCoordinate
            (channelFrequency channel
              (edgeCoefficientTranslation rightEdge)) +
          contractingCoordinate
            (channelFrequency channel
              (edgeCoefficientTranslation leftEdge))| ≤
        etaConjReal *
            |contractingCoordinate (channelFrequency channel child)| +
          |contractingCoordinate
            (channelFrequency channel
              (edgeCoefficientTranslation rightEdge))| +
          |contractingCoordinate
            (channelFrequency channel
              (edgeCoefficientTranslation leftEdge))| := by
    calc
      |etaConjReal *
            contractingCoordinate (channelFrequency channel child) -
          contractingCoordinate
            (channelFrequency channel
              (edgeCoefficientTranslation rightEdge)) +
          contractingCoordinate
            (channelFrequency channel
              (edgeCoefficientTranslation leftEdge))| ≤
          |etaConjReal *
              contractingCoordinate (channelFrequency channel child) -
            contractingCoordinate
              (channelFrequency channel
                (edgeCoefficientTranslation rightEdge))| +
          |contractingCoordinate
            (channelFrequency channel
              (edgeCoefficientTranslation leftEdge))| :=
        abs_add_le _ _
      _ ≤
          (|etaConjReal *
              contractingCoordinate (channelFrequency channel child)| +
            |contractingCoordinate
              (channelFrequency channel
                (edgeCoefficientTranslation rightEdge))|) +
          |contractingCoordinate
            (channelFrequency channel
              (edgeCoefficientTranslation leftEdge))| :=
        by
          have h :=
            abs_sub
              (etaConjReal *
                contractingCoordinate
                  (channelFrequency channel child))
              (contractingCoordinate
                (channelFrequency channel
                  (edgeCoefficientTranslation rightEdge)))
          linarith
      _ =
          etaConjReal *
              |contractingCoordinate (channelFrequency channel child)| +
            |contractingCoordinate
              (channelFrequency channel
                (edgeCoefficientTranslation rightEdge))| +
            |contractingCoordinate
              (channelFrequency channel
                (edgeCoefficientTranslation leftEdge))| := by
        rw [abs_mul, abs_of_pos etaConjReal_pos]
  have scaled_lt :
      etaConjReal *
          |contractingCoordinate (channelFrequency channel child)| <
        (14 : ℝ) / 5 := by
    calc
      etaConjReal *
          |contractingCoordinate (channelFrequency channel child)| <
          etaConjReal * 7 :=
        mul_lt_mul_of_pos_left child_bound etaConjReal_pos
      _ < ((2 : ℝ) / 5) * 7 :=
        mul_lt_mul_of_pos_right etaConjReal_lt_two_fifths
          (by norm_num)
      _ = (14 : ℝ) / 5 := by norm_num
  have right_bound :=
    abs_contractingCoordinate_edge_channel_lt channel rightEdge
  have left_bound :=
    abs_contractingCoordinate_edge_channel_lt channel leftEdge
  linarith

/-! ## All-depth reachability bounds -/

/-- Every exact first-passage carry remains in the expanding radius `28`,
at every depth and independently in both frequency channels. -/
theorem abs_expandingCoordinate_lt_28_of_firstPassage
    {shift : CAPCoeff}
    {left right : CAPWindowClass}
    (reachable : FirstPassageDivergentReachable shift left right)
    (channel : CAPFrequencyChannel) :
    |expandingCoordinate (channelFrequency channel shift)| < 28 := by
  induction reachable with
  | first leftEdge rightEdge sameTarget different =>
      apply abs_expandingCoordinate_descendShift_lt_28
      cases channel <;>
        norm_num [channelFrequency, capRealFrequency,
          capXiFrequency, expandingCoordinate]
  | @step parentShift parentLeft parentRight parentReachable
      parent_left_ne parent_right_ne leftEdge rightEdge ih =>
      exact abs_expandingCoordinate_descendShift_lt_28
        channel parentShift leftEdge.1 rightEdge.1 ih

/-- Every carry admitting a continuation to the zero terminal remains in
the conjugate radius `7`, at every reverse depth and in both channels. -/
theorem abs_contractingCoordinate_lt_7_of_zeroCoreachable
    {shift : CAPCoeff}
    {left right : CAPWindowClass}
    (coreachable : ZeroCoreachable shift left right)
    (channel : CAPFrequencyChannel) :
    |contractingCoordinate (channelFrequency channel shift)| < 7 := by
  induction coreachable with
  | zero =>
      cases channel <;>
        norm_num [channelFrequency, capRealFrequency,
          capXiFrequency, contractingCoordinate]
  | @step childShift parentLeft parentRight leftEdge rightEdge
      parent_left_ne parent_right_ne tail ih =>
      exact abs_contractingCoordinate_ascendShift_lt_7
        channel childShift leftEdge.1 rightEdge.1 ih

/-- Simultaneous forward reachability and zero-coreachability place either
frequency channel in the sharp integral Minkowski-energy carrier. -/
theorem integralMinkowskiForm_channel_le_833_of_joint
    {shift : CAPCoeff}
    {left right : CAPWindowClass}
    (reachable : FirstPassageDivergentReachable shift left right)
    (coreachable : ZeroCoreachable shift left right)
    (channel : CAPFrequencyChannel) :
    integralMinkowskiForm (channelFrequency channel shift) ≤ 833 := by
  have expanding_bound :=
    abs_expandingCoordinate_lt_28_of_firstPassage reachable channel
  have contracting_bound :=
    abs_contractingCoordinate_lt_7_of_zeroCoreachable coreachable channel
  rw [abs_lt] at expanding_bound contracting_bound
  have energy_lt :
      minkowskiEnergy (channelFrequency channel shift) < 833 := by
    unfold minkowskiEnergy
    nlinarith
  rw [minkowskiEnergy_eq_integralMinkowskiForm] at energy_lt
  have integral_lt :
      integralMinkowskiForm (channelFrequency channel shift) < 833 := by
    exact_mod_cast energy_lt
  omega

/-- Raw sharp carrier theorem, stated without importing the executable table
module.  It is the exact analytic hypothesis consumed by that table. -/
theorem jointReachableCoreachableInsideCarryEnergy_raw
    (shift : CAPCoeff)
    (left right : CAPWindowClass)
    (reachable : FirstPassageDivergentReachable shift left right)
    (coreachable : ZeroCoreachable shift left right) :
    integralMinkowskiForm (capRealFrequency shift) ≤ 833 ∧
      integralMinkowskiForm (capXiFrequency shift) ≤ 833 := by
  constructor
  · exact integralMinkowskiForm_channel_le_833_of_joint
      reachable coreachable .real
  · exact integralMinkowskiForm_channel_le_833_of_joint
      reachable coreachable .xi

end

end EEPRH.HatHull.CAPFWindowJointCarryEnergyBound
