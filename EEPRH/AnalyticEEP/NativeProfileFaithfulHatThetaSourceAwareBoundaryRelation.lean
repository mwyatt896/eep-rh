import EEPRH.AnalyticEEP.NativeProfileFaithfulHatThetaSourceMemoryHilbert

/-!
# The source-aware Hat/CAP boundary relation

The normalized theta source is now a genuine positive Hilbert channel.  This
file uses the fixed profile-faithful Hat scale-memory unitary as a boundary
colligation.  Its graph is lossless and maximal for the incoming/outgoing
Green form.  The canonical source-memory inlet belongs to that graph and is
routed to visible authenticated Hat detail.

This is the conservative boundary object needed by a later logarithmic-scale
differential operator.  It contains no spectral parameter, Xi-zero premise,
graph-admission predicate, or Riemann-hypothesis statement.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeProfileFaithfulHatThetaSourceAwareBoundaryRelation

open NativeContinuousThetaCAPHilbertCarrier
open NativeProfileFaithfulHatThetaScaleMemoryUnitary
open NativeProfileFaithfulHatThetaSourceMemoryHilbert

noncomputable section

/-- Incoming and outgoing full Hat/CAP scale-memory traces. -/
structure ThetaSourceAwareBoundaryTrace (depth : ℕ) where
  incoming : ThetaProfileScaleMemoryHilbert depth
  outgoing : ThetaProfileScaleMemoryHilbert depth

/-- The fixed, parameter-independent Hat boundary rule. -/
def ThetaSourceAwareBoundaryTrace.IsLegal
    {depth : ℕ}
    (trace : ThetaSourceAwareBoundaryTrace depth) : Prop :=
  trace.outgoing = thetaProfileScaleMemoryUnitary depth trace.incoming

/-- Polarized incoming/outgoing Green form. -/
def thetaSourceAwareBoundaryGreenForm
    {depth : ℕ}
    (left right : ThetaSourceAwareBoundaryTrace depth) : ℂ :=
  inner ℂ left.outgoing right.outgoing -
    inner ℂ left.incoming right.incoming

/-- Every pair of legal boundary traces has zero Green flux. -/
theorem thetaSourceAwareBoundaryGreenForm_eq_zero
    {depth : ℕ}
    (left right : ThetaSourceAwareBoundaryTrace depth)
    (hleft : left.IsLegal) (hright : right.IsLegal) :
    thetaSourceAwareBoundaryGreenForm left right = 0 := by
  unfold thetaSourceAwareBoundaryGreenForm
  rw [hleft, hright,
    (thetaProfileScaleMemoryUnitary depth).inner_map_map]
  exact sub_self _

/-- The unitary graph is maximal: a trace whose Green form vanishes against
every legal trace must itself obey the Hat boundary rule. -/
theorem legal_of_greenForm_eq_zero_against_all
    {depth : ℕ}
    (trace : ThetaSourceAwareBoundaryTrace depth)
    (hgreen : ∀ test : ThetaProfileScaleMemoryHilbert depth,
      thetaSourceAwareBoundaryGreenForm trace
        ⟨test, thetaProfileScaleMemoryUnitary depth test⟩ = 0) :
    trace.IsLegal := by
  have hinner : ∀ test : ThetaProfileScaleMemoryHilbert depth,
      inner ℂ
          ((thetaProfileScaleMemoryUnitary depth).symm trace.outgoing)
          test =
        inner ℂ trace.incoming test := by
    intro test
    calc
      inner ℂ
          ((thetaProfileScaleMemoryUnitary depth).symm trace.outgoing)
          test =
          inner ℂ
            (thetaProfileScaleMemoryUnitary depth
              ((thetaProfileScaleMemoryUnitary depth).symm trace.outgoing))
            (thetaProfileScaleMemoryUnitary depth test) := by
              symm
              exact (thetaProfileScaleMemoryUnitary depth).inner_map_map
                ((thetaProfileScaleMemoryUnitary depth).symm trace.outgoing)
                test
      _ = inner ℂ trace.outgoing
            (thetaProfileScaleMemoryUnitary depth test) := by
          rw [(thetaProfileScaleMemoryUnitary depth).apply_symm_apply]
      _ = inner ℂ trace.incoming test := by
          have h := hgreen test
          unfold thetaSourceAwareBoundaryGreenForm at h
          exact sub_eq_zero.mp h
  have hback :
      (thetaProfileScaleMemoryUnitary depth).symm trace.outgoing =
        trace.incoming :=
    ext_inner_right ℂ hinner
  unfold ThetaSourceAwareBoundaryTrace.IsLegal
  calc
    trace.outgoing =
        thetaProfileScaleMemoryUnitary depth
          ((thetaProfileScaleMemoryUnitary depth).symm trace.outgoing) := by
      symm
      exact (thetaProfileScaleMemoryUnitary depth).apply_symm_apply
        trace.outgoing
    _ = thetaProfileScaleMemoryUnitary depth trace.incoming := by
      rw [hback]

/-- The canonical normalized theta source enters through the memory port and
leaves through visible authenticated Hat detail. -/
def canonicalThetaSourceBoundaryTrace
    (profile : ContinuousThetaCAPCoefficientHilbert) :
    ThetaSourceAwareBoundaryTrace 0 where
  incoming := normalizedThetaSourceMemoryInjection profile
  outgoing := normalizedThetaSourceVisibleInjectionLinearMap profile

/-- Primitive Hat incidence proves that the canonical source trace obeys the
fixed boundary colligation. -/
theorem canonicalThetaSourceBoundaryTrace_legal
    (profile : ContinuousThetaCAPCoefficientHilbert) :
    (canonicalThetaSourceBoundaryTrace profile).IsLegal := by
  unfold canonicalThetaSourceBoundaryTrace
    ThetaSourceAwareBoundaryTrace.IsLegal
  exact
    (thetaProfileScaleMemoryUnitary_normalizedSourceMemory profile).symm

/-- The canonical source trace carries the full positive source energy. -/
theorem norm_canonicalThetaSourceBoundaryTrace_incoming
    (profile : ContinuousThetaCAPCoefficientHilbert) :
    ‖(canonicalThetaSourceBoundaryTrace profile).incoming‖ =
      ‖profile‖ := by
  exact normalizedThetaSourceMemoryInjection.norm_map profile

/-- The canonical routed output has the same complete profile norm. -/
theorem norm_canonicalThetaSourceBoundaryTrace_outgoing
    (profile : ContinuousThetaCAPCoefficientHilbert) :
    ‖(canonicalThetaSourceBoundaryTrace profile).outgoing‖ =
      ‖profile‖ := by
  rw [canonicalThetaSourceBoundaryTrace_legal profile]
  calc
    ‖thetaProfileScaleMemoryUnitary 0
        (canonicalThetaSourceBoundaryTrace profile).incoming‖ =
        ‖(canonicalThetaSourceBoundaryTrace profile).incoming‖ :=
      (thetaProfileScaleMemoryUnitary 0).norm_map _
    _ = ‖profile‖ :=
      norm_canonicalThetaSourceBoundaryTrace_incoming profile

/-- A nonzero source profile produces a nonzero conservative boundary edge. -/
theorem canonicalThetaSourceBoundaryTrace_incoming_ne_zero
    {profile : ContinuousThetaCAPCoefficientHilbert}
    (hprofile : profile ≠ 0) :
    (canonicalThetaSourceBoundaryTrace profile).incoming ≠ 0 := by
  intro hzero
  have hnorm := norm_canonicalThetaSourceBoundaryTrace_incoming profile
  rw [hzero, norm_zero] at hnorm
  exact hprofile (norm_eq_zero.mp hnorm.symm)

/-- The canonical theta source contributes no boundary Green defect after
the authenticated Hat memory route. -/
theorem canonicalThetaSourceBoundaryTrace_green_zero
    (left right : ContinuousThetaCAPCoefficientHilbert) :
    thetaSourceAwareBoundaryGreenForm
        (canonicalThetaSourceBoundaryTrace left)
        (canonicalThetaSourceBoundaryTrace right) = 0 :=
  thetaSourceAwareBoundaryGreenForm_eq_zero _ _
    (canonicalThetaSourceBoundaryTrace_legal left)
    (canonicalThetaSourceBoundaryTrace_legal right)

end

end NativeProfileFaithfulHatThetaSourceAwareBoundaryRelation
end AnalyticEEP
end HatHull
end EEPRH
