import EEPRH.TilingExtensionPlane
import Mathlib.Topology.MetricSpace.Basic

/-!
# Spatial complement recovery and the singular-pair boundary

This file separates three statements that are easy to conflate:

1. equality of the observations outside one bounded region;
2. equality of the corresponding global factor coordinate; and
3. equality of the two complete tilings.

For a nonsingular tiling, (2) implies (3) because its factor fibre is a
singleton.  For the complete hull, spatial-complement recovery is *equivalent*
to the absence of a distinct bounded singular pair.  The latter equivalence is
purely logical and has no hidden geometric premise.

The definitions are deliberately independent of a particular metric model of
the Hat hull.  A concrete collared hull instantiates `State`, `Region`, and
`outside`; its maximal-equicontinuous/model-set factor instantiates `factor`.
-/

namespace EEPRH
namespace HatHull

/--
An abstract spatial hull together with every finite-complement observation.

`outside region state` is the complete state visible away from `region`; the
type may depend on the region (for example, a labelled exterior patch).
-/
structure SpatialComplementSystem where
  State : Type
  Region : Type
  Outside : Region → Type
  outside : (region : Region) → State → Outside region

namespace SpatialComplementSystem

variable (S : SpatialComplementSystem)

/-- Two states differ, if at all, only inside one declared bounded region. -/
def BoundedlyDifferent (left right : S.State) : Prop :=
  ∃ region : S.Region, S.outside region left = S.outside region right

/-- A nontrivial bounded retiling/singular pair. -/
def IsBoundedSingularPair (left right : S.State) : Prop :=
  left ≠ right ∧ S.BoundedlyDifferent left right

/-- Every bounded exterior observation uniquely recovers the complete state. -/
def FullComplementRecovery : Prop :=
  ∀ region : S.Region, Function.Injective (S.outside region)

/-- There is no pair of distinct states supported in a bounded region. -/
def NoBoundedSingularPair : Prop :=
  ∀ left right : S.State, ¬ S.IsBoundedSingularPair left right

/--
Full spatial-complement recovery is exactly the no-bounded-singular-pair
statement.  Thus a proof of one cannot silently avoid the other.
-/
theorem fullComplementRecovery_iff_noBoundedSingularPair :
    S.FullComplementRecovery ↔ S.NoBoundedSingularPair := by
  constructor
  · intro hrecover left right hpair
    rcases hpair with ⟨hne, region, houtside⟩
    exact hne (hrecover region houtside)
  · intro hpair region left right houtside
    by_contra hne
    exact hpair left right ⟨hne, ⟨region, houtside⟩⟩

/-- Equivalent pointwise form: every boundedly different pair is equal. -/
theorem noBoundedSingularPair_iff_boundedlyDifferent_eq :
    S.NoBoundedSingularPair ↔
      ∀ left right : S.State, S.BoundedlyDifferent left right → left = right := by
  constructor
  · intro h left right hbounded
    by_contra hne
    exact h left right ⟨hne, hbounded⟩
  · intro h left right hpair
    exact hpair.1 (h left right hpair.2)

/--
A global factor coordinate for the spatial hull.  In the Hat model-set
picture this is the torus/solenoid coordinate whose regular fibres are
singletons.
-/
structure GlobalFactor where
  Coordinate : Type
  factor : S.State → Coordinate

namespace GlobalFactor

variable {S : SpatialComplementSystem} (F : S.GlobalFactor)

/-- The factor fibre through `state` contains no other complete state. -/
def Nonsingular (state : S.State) : Prop :=
  ∀ other : S.State, F.factor other = F.factor state → other = state

/-- Bounded changes cannot alter the global factor coordinate. -/
def BoundedInvariant : Prop :=
  ∀ left right : S.State,
    S.BoundedlyDifferent left right →
      F.factor left = F.factor right

/--
Metric/asymptotic criterion used by model-set recovery proofs.

Translate a bounded defect to infinity.  The two translated tilings converge
to one another; a uniformly continuous global factor preserves that
convergence; equivariance and isometry say that their factor distance never
changed.  Therefore the original factor distance was zero.
-/
theorem boundedInvariant_of_asymptotic_isometries
    [MetricSpace S.State]
    [MetricSpace F.Coordinate]
    (shiftState : ℕ → S.State → S.State)
    (shiftCoordinate : ℕ → F.Coordinate → F.Coordinate)
    (hequivariant :
      ∀ (index : ℕ) (state : S.State),
        F.factor (shiftState index state) =
          shiftCoordinate index (F.factor state))
    (hisometry :
      ∀ (index : ℕ) (left right : F.Coordinate),
        dist (shiftCoordinate index left)
            (shiftCoordinate index right) =
          dist left right)
    (huniform : UniformContinuous F.factor)
    (hasymptotic :
      ∀ left right : S.State,
        S.BoundedlyDifferent left right →
          Filter.Tendsto
            (fun index : ℕ =>
              dist (shiftState index left) (shiftState index right))
            Filter.atTop (nhds 0)) :
    F.BoundedInvariant := by
  intro left right hbounded
  have hstatePairs :
      Filter.Tendsto
        (fun index : ℕ =>
          (shiftState index left, shiftState index right))
        Filter.atTop (uniformity S.State) := by
    rw [tendsto_uniformity_iff_dist_tendsto_zero]
    exact hasymptotic left right hbounded
  have hfactorPairs :
      Filter.Tendsto
        (fun index : ℕ =>
          (F.factor (shiftState index left),
            F.factor (shiftState index right)))
        Filter.atTop (uniformity F.Coordinate) := by
    have hmapped :=
      (show Filter.Tendsto
          (fun pair : S.State × S.State =>
            (F.factor pair.1, F.factor pair.2))
          (uniformity S.State) (uniformity F.Coordinate) from
        huniform).comp hstatePairs
    simpa [Function.comp_def, Prod.map] using hmapped
  have hfactorDistance :
      Filter.Tendsto
        (fun index : ℕ =>
          dist (F.factor (shiftState index left))
            (F.factor (shiftState index right)))
        Filter.atTop (nhds 0) := by
    exact
      (tendsto_uniformity_iff_dist_tendsto_zero.mp hfactorPairs)
  have hconstant :
      (fun index : ℕ =>
        dist (F.factor (shiftState index left))
          (F.factor (shiftState index right))) =
        (fun _ : ℕ => dist (F.factor left) (F.factor right)) := by
    funext index
    rw [hequivariant, hequivariant, hisometry]
  rw [hconstant] at hfactorDistance
  have hzero :
      dist (F.factor left) (F.factor right) = 0 :=
    tendsto_nhds_unique tendsto_const_nhds hfactorDistance
  exact dist_eq_zero.mp hzero

/--
The abstract core of spatial-complement recovery on a nonsingular Hat
tiling: exterior agreement fixes the global factor, and the singleton fibre
then fixes the complete tiling.
-/
theorem recover_of_left_nonsingular
    (hinvariant : F.BoundedInvariant)
    {left right : S.State}
    (hleft : F.Nonsingular left)
    (hbounded : S.BoundedlyDifferent left right) :
    left = right := by
  apply Eq.symm
  apply hleft right
  exact (hinvariant left right hbounded).symm

/-- The same recovery theorem when the right state is nonsingular. -/
theorem recover_of_right_nonsingular
    (hinvariant : F.BoundedInvariant)
    {left right : S.State}
    (hright : F.Nonsingular right)
    (hbounded : S.BoundedlyDifferent left right) :
    left = right := by
  apply hright left
  exact hinvariant left right hbounded

/-- States lying in singleton fibres of the global factor. -/
def NonsingularState :=
  {state : S.State // F.Nonsingular state}

/--
Every fixed exterior observation is injective after restriction to the
nonsingular hull.
-/
theorem outside_injective_on_nonsingular
    (hinvariant : F.BoundedInvariant)
    (region : S.Region) :
    Function.Injective
      (fun state : F.NonsingularState => S.outside region state.1) := by
  intro left right houtside
  apply Subtype.ext
  exact F.recover_of_left_nonsingular hinvariant left.2
    ⟨region, houtside⟩

end GlobalFactor

end SpatialComplementSystem

/--
The `CompleteEEP` complement axiom entails the exact no-singular-pair
statement for each of its declared complement views.
-/
def completeEEPComplementSystem
    {T : TilingExtensionPlane}
    (E : T.CompleteEEP)
    (depth : ℕ) :
    SpatialComplementSystem where
  State := T.system.Branch
  Region := Unit
  Outside _ := E.ComplementView depth
  outside _ := E.complementView depth

theorem completeEEP_noBoundedSingularPair
    {T : TilingExtensionPlane}
    (E : T.CompleteEEP)
    (depth : ℕ) :
    (completeEEPComplementSystem E depth).NoBoundedSingularPair := by
  rw [← SpatialComplementSystem.fullComplementRecovery_iff_noBoundedSingularPair]
  intro region
  cases region
  exact E.complement_forces depth

end HatHull
end EEPRH
