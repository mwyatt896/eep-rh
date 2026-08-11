import EEPRH.HatHull.CAPModelSetInclusion
import EEPRH.HatHull.CAPInfiniteOccurrenceTower

/-!
# An explicit unbounded sequence in the total-window CAP model set

The source-authenticated `H⁰` substitution has two useful children:

* the fixed child has zero displacement and preserves the reference root;
* the alternative child has nonzero displacement and the same orientation.

Taking the alternative child once and then following fixed children scales
that nonzero displacement by successive powers of the expanding CAP unit.
This file identifies the resulting occurrence exactly and proves that its
physical projections form an unbounded sequence inside the total-window
model set.

No plane-coverage, relative-density, recognizability, or hull-identification
claim is used.
-/

namespace EEPRH
namespace HatHull
namespace CAPModelSetUnbounded

open Set
open MetaTile
open CAPReturnFourierModule
open CAPCutAndProjectDensity
open CAPSourceDisplacementTable
open CAPPointedPatchTower
open CAPInfinitePointPatch
open CAPInfiniteOccurrenceTower
open CAPModelSetInclusion
open AnalyticEEP
open AnalyticEEP.NativeHatFrequencyModule
open Filter

noncomputable section

/-- The exact nonzero coefficient digit of the alternative `H⁰` child. -/
def alternativeHDisplacement : CAPCoeff :=
  sourceChildDisplacementCoefficient H alternativeHChildSlot

theorem alternativeHDisplacement_eq :
    alternativeHDisplacement = capMk (-1) 0 2 (-3) := by
  rfl

theorem alternativeHDisplacement_ne_zero :
    alternativeHDisplacement ≠ 0 := by
  rw [alternativeHDisplacement_eq]
  decide

/--
An occurrence together with exact evidence that its terminal metatile is
`H`.  Keeping this evidence in the occurrence object makes terminal
fixed-child extension fully typed.
-/
structure HEndingOccurrence (depth : ℕ) where
  path : CAPChildPath H depth
  terminal_eq : terminalChildType path = H

/-- Transport the authenticated fixed child to any terminal kind proved `H`. -/
def fixedSlotOfTerminalH
    {kind : MetaTile}
    (kind_eq : kind = H) :
    ChildSlot kind :=
  kind_eq.symm ▸ fixedHChildSlot

theorem childType_fixedSlotOfTerminalH
    {kind : MetaTile}
    (kind_eq : kind = H) :
    childType kind (fixedSlotOfTerminalH kind_eq) = H := by
  subst kind
  exact fixedHChildSlot_type

theorem coefficient_fixedSlotOfTerminalH
    {kind : MetaTile}
    (kind_eq : kind = H) :
    sourceChildDisplacementCoefficient
        kind (fixedSlotOfTerminalH kind_eq) = 0 := by
  subst kind
  exact fixedHChildSlot_coefficient

theorem childSlot_transport_val
    {left right : MetaTile}
    (agreement : left = right)
    (slot : ChildSlot right) :
    ((agreement.symm ▸ slot) : ChildSlot left).val =
      slot.val := by
  subst right
  rfl

theorem fixedSlotOfTerminalH_val
    {kind : MetaTile}
    (kind_eq : kind = H) :
    (fixedSlotOfTerminalH kind_eq).val =
      fixedHChildSlot.val := by
  subst kind
  rfl

/--
Append the source-authenticated fixed `H⁰` child at the terminal end of an
occurrence that ends in `H`.
-/
def HEndingOccurrence.appendFixed
    {depth : ℕ}
    (occurrence : HEndingOccurrence depth) :
    HEndingOccurrence (depth + 1) := by
  let slot :=
    fixedSlotOfTerminalH occurrence.terminal_eq
  refine
    ⟨appendTerminalChild occurrence.path slot, ?_⟩
  rw [terminalChildType_appendTerminalChild]
  exact
    childType_fixedSlotOfTerminalH
      occurrence.terminal_eq

/--
The explicit alternative-first/fixed-tail occurrence.  At depth one it
takes the alternative `H⁰` child; every subsequent terminal extension takes
the authenticated fixed `H⁰` child.
-/
def alternativeFixedTailOccurrence :
    (depth : ℕ) → HEndingOccurrence (depth + 1)
  | 0 =>
      ⟨alternativeHPath 0, by rfl⟩
  | depth + 1 =>
      (alternativeFixedTailOccurrence depth).appendFixed

/--
Appending one fixed child inflates the existing control point exactly once:
the fixed child has zero displacement, independently of the accumulated
orientation.
-/
theorem appendFixed_controlPoint
    {depth : ℕ}
    (occurrence : HEndingOccurrence depth) :
    (descendantTile
      (referencePointedTile H)
      (depth + 1)
      occurrence.appendFixed.path).controlPoint =
      capInflate
        (descendantTile
          (referencePointedTile H)
          depth occurrence.path).controlPoint := by
  let slot :=
    fixedSlotOfTerminalH occurrence.terminal_eq
  simp only [HEndingOccurrence.appendFixed]
  change
    (descendantTile
      (referencePointedTile H)
      (depth + 1)
      (appendTerminalChild occurrence.path slot)).controlPoint =
      capInflate
        (descendantTile
          (referencePointedTile H)
          depth occurrence.path).controlPoint
  let tile :=
    descendantTile
      (referencePointedTile H)
      depth occurrence.path
  have hkindTerminal :
      tile.kind =
        terminalChildType occurrence.path :=
    descendantTile_kind
      (referencePointedTile H)
      depth occurrence.path
  let slotAtTile : ChildSlot tile.kind :=
    hkindTerminal.symm ▸ slot
  have hplacement :
      descendantTile
          (referencePointedTile H)
          (depth + 1)
          (appendTerminalChild occurrence.path slot) =
        tile.refine slotAtTile := by
    calc
      _ =
          (descendantTile
            (referencePointedTile H)
            depth occurrence.path).refine
              (by
                rw [hkindTerminal]
                exact slot) :=
        descendantTile_appendTerminalChild
          (referencePointedTile H)
          depth occurrence.path slot
      _ = tile.refine slotAtTile := by
        congr 2
        exact
          childSlot_rewrite_eq_transport
            hkindTerminal slot
  rw [hplacement]
  rw [refine_controlPoint]
  have hkindH : tile.kind = H :=
    hkindTerminal.trans occurrence.terminal_eq
  have hslotAtTile :
      slotAtTile =
        fixedSlotOfTerminalH hkindH := by
    apply Fin.ext
    calc
      slotAtTile.val = slot.val :=
        childSlot_transport_val
          hkindTerminal slot
      _ = fixedHChildSlot.val :=
        fixedSlotOfTerminalH_val
          occurrence.terminal_eq
      _ =
          (fixedSlotOfTerminalH hkindH).val :=
        (fixedSlotOfTerminalH_val hkindH).symm
  rw [hslotAtTile,
    coefficient_fixedSlotOfTerminalH hkindH,
    mul_zero, add_zero]

/--
The alternative-first occurrence at level `depth+1` has coefficient obtained
by applying CAP inflation `depth` times to the alternative displacement.
-/
theorem alternativeFixedTailOccurrence_controlPoint
    (depth : ℕ) :
    (pointedPatch
      (referencePointedTile H)
      (depth + 1)
      (alternativeFixedTailOccurrence depth).path).controlPoint =
      (capInflate^[depth]) alternativeHDisplacement := by
  induction depth with
  | zero =>
      rfl
  | succ depth inductionHypothesis =>
      rw [show
          alternativeFixedTailOccurrence (depth + 1) =
            (alternativeFixedTailOccurrence depth).appendFixed by
          rfl]
      have hstep :=
        appendFixed_controlPoint
          (alternativeFixedTailOccurrence depth)
      calc
        (pointedPatch
            (referencePointedTile H)
            (depth + 1 + 1)
            (alternativeFixedTailOccurrence depth).appendFixed.path).controlPoint =
            capInflate
              (pointedPatch
                (referencePointedTile H)
                (depth + 1)
                (alternativeFixedTailOccurrence depth).path).controlPoint := by
          simpa only [pointedPatch] using hstep
        _ =
            capInflate
              ((capInflate^[depth])
                alternativeHDisplacement) := by
          rw [inductionHypothesis]
        _ =
            (capInflate^[depth + 1])
              alternativeHDisplacement := by
          rw [Function.iterate_succ_apply']

/-- The real-pair physical projection is the pair of complex embedding coordinates. -/
theorem capPhysicalProjection_eq_complexParts
    (coefficient : CAPCoeff) :
    capPhysicalProjection coefficient =
      ((physicalCAPCoeff coefficient).re,
        (physicalCAPCoeff coefficient).im) := by
  rcases coefficient with ⟨⟨a, b⟩, ⟨c, d⟩⟩
  apply Prod.ext <;>
    simp [capPhysicalProjection_apply,
      CAPMinkowskiTorus.physicalRealEmbedding,
      CAPMinkowskiTorus.physicalImagEmbedding,
      CAPMinkowskiTorus.capRealFrequency,
      CAPMinkowskiTorus.capXiFrequency,
      physicalCAPCoeff, physicalHatCoeff,
      physicalXi, expandingCoordinate] <;>
    ring

/-- Physical projection intertwines one CAP inflation with scalar `η₊`. -/
theorem capPhysicalProjection_inflate
    (coefficient : CAPCoeff) :
    capPhysicalProjection (capInflate coefficient) =
      etaReal • capPhysicalProjection coefficient := by
  rw [capPhysicalProjection_eq_complexParts,
    capPhysicalProjection_eq_complexParts,
    physicalCAPCoeff_inflate]
  apply Prod.ext
  · simp
  · simp

/-- Physical projection of iterated CAP inflation. -/
theorem capPhysicalProjection_iterate_inflate
    (depth : ℕ)
    (coefficient : CAPCoeff) :
    capPhysicalProjection
        ((capInflate^[depth]) coefficient) =
      etaReal ^ depth •
        capPhysicalProjection coefficient := by
  induction depth with
  | zero =>
      simp
  | succ depth inductionHypothesis =>
      rw [Function.iterate_succ_apply',
        capPhysicalProjection_inflate,
        inductionHypothesis, smul_smul, pow_succ]
      congr 1
      ring

/-- The alternative source digit has a nonzero physical projection. -/
theorem capPhysicalProjection_alternativeHDisplacement_ne_zero :
    capPhysicalProjection alternativeHDisplacement ≠ 0 := by
  intro hzero
  have himag :=
    congrArg Prod.snd hzero
  rw [alternativeHDisplacement_eq,
    capPhysicalProjection_apply] at himag
  simp [CAPMinkowskiTorus.physicalImagEmbedding,
    CAPMinkowskiTorus.capXiFrequency,
    expandingCoordinate, capMk] at himag
  have hsqrt : Real.sqrt 3 ≠ 0 := by positivity
  have heta : etaReal = (2 : ℤ) / (3 : ℤ) := by
    norm_num
    linarith
  exact (etaReal_irrational.ne_rational 2 3) heta

/-- Norm of the explicit physical sequence scales exactly by `η₊^depth`. -/
def alternativeFixedTailPhysicalPoint
    (depth : ℕ) :
    CAPProjectionPlane :=
  capPhysicalProjection
    ((pointedPatch
      (referencePointedTile H)
      (depth + 1)
      (alternativeFixedTailOccurrence depth).path).controlPoint)

theorem norm_alternativeFixedTail_physicalProjection
    (depth : ℕ) :
    ‖alternativeFixedTailPhysicalPoint depth‖ =
      etaReal ^ depth *
        ‖capPhysicalProjection alternativeHDisplacement‖ := by
  rw [alternativeFixedTailPhysicalPoint]
  rw [alternativeFixedTailOccurrence_controlPoint,
    capPhysicalProjection_iterate_inflate,
    norm_smul]
  rw [Real.norm_eq_abs, abs_of_pos (pow_pos etaReal_pos depth)]

/-- Every explicit alternative-first point belongs to the total-window model set. -/
theorem alternativeFixedTail_physicalProjection_mem_modelSet
    (depth : ℕ) :
    alternativeFixedTailPhysicalPoint depth ∈
      capTotalWindowModelSet := by
  rw [alternativeFixedTailPhysicalPoint]
  apply infiniteFixedHProjectedSupport_subset_modelSet
  refine
    ⟨pointedPatch
        (referencePointedTile H)
        (depth + 1)
        (alternativeFixedTailOccurrence depth).path, ?_, rfl⟩
  exact
    ⟨depth + 1,
      (mem_patchSupport_iff
        (referencePointedTile H)
        (depth + 1) _).2
        ⟨(alternativeFixedTailOccurrence depth).path,
          rfl⟩⟩

/-- Norms of the explicit model-set sequence tend to infinity. -/
theorem tendsto_norm_alternativeFixedTailPhysicalPoint :
    Tendsto
      (fun depth : ℕ =>
        ‖alternativeFixedTailPhysicalPoint depth‖)
      atTop atTop := by
  have hbase :
      0 < ‖capPhysicalProjection alternativeHDisplacement‖ :=
    norm_pos_iff.mpr
      capPhysicalProjection_alternativeHDisplacement_ne_zero
  have heta : 1 < etaReal := by
    rw [etaReal]
    nlinarith
      [Real.sqrt_pos.2
        (by norm_num : (0 : ℝ) < 5)]
  have htend :
      Tendsto
        (fun depth : ℕ => etaReal ^ depth)
        atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt heta
  have hscaled :
      Tendsto
        (fun depth : ℕ =>
          etaReal ^ depth *
            ‖capPhysicalProjection alternativeHDisplacement‖)
        atTop atTop :=
    Tendsto.atTop_mul_const hbase htend
  simpa only
      [norm_alternativeFixedTail_physicalProjection]
    using hscaled

/-- The total-window CAP model set is unbounded. -/
theorem not_isBounded_capTotalWindowModelSet :
    ¬ Bornology.IsBounded capTotalWindowModelSet := by
  intro hbounded
  obtain ⟨radius, hsubset⟩ :=
    (Metric.isBounded_iff_subset_closedBall 0).1 hbounded
  have hbase :
      0 < ‖capPhysicalProjection alternativeHDisplacement‖ :=
    norm_pos_iff.mpr
      capPhysicalProjection_alternativeHDisplacement_ne_zero
  obtain ⟨depth, hdepth⟩ :
      ∃ depth : ℕ,
        radius <
            etaReal ^ depth *
            ‖capPhysicalProjection alternativeHDisplacement‖ := by
    have heta : 1 < etaReal := by
      rw [etaReal]
      nlinarith [Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 5)]
    have htend :
        Filter.Tendsto
          (fun depth : ℕ => etaReal ^ depth)
          Filter.atTop Filter.atTop :=
      tendsto_pow_atTop_atTop_of_one_lt heta
    have hscaled :
        Filter.Tendsto
          (fun depth : ℕ =>
            etaReal ^ depth *
              ‖capPhysicalProjection alternativeHDisplacement‖)
          Filter.atTop Filter.atTop :=
      Filter.Tendsto.atTop_mul_const hbase htend
    have heventually :
        ∀ᶠ depth : ℕ in atTop,
          radius + 1 ≤
            etaReal ^ depth *
              ‖capPhysicalProjection alternativeHDisplacement‖ :=
      tendsto_atTop.1 hscaled (radius + 1)
    obtain ⟨threshold, hthreshold⟩ :=
      eventually_atTop.1 heventually
    refine ⟨threshold, ?_⟩
    exact
      lt_of_lt_of_le
        (lt_add_one radius)
        (hthreshold threshold le_rfl)
  let point :=
    alternativeFixedTailPhysicalPoint depth
  have hpointMem :
      point ∈ capTotalWindowModelSet :=
    alternativeFixedTail_physicalProjection_mem_modelSet depth
  have hball := hsubset hpointMem
  rw [Metric.mem_closedBall, dist_zero_right,
    norm_alternativeFixedTail_physicalProjection] at hball
  exact (not_le_of_gt hdepth) hball

end
end CAPModelSetUnbounded
end HatHull
end EEPRH
