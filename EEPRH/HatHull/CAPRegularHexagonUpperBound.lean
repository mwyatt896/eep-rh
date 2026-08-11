import EEPRH.HatHull.CAPRegularHexagonCandidate
import EEPRH.HatHull.CAPInternalWindowCoding

/-!
# A componentwise polyhedral upper certificate for the CAP windows

The centered edge-`φ` regular hexagon is not invariant under every CAP edge
map when the same full hexagon is assigned to all twenty-four graph
components.  The correct invariant is graph directed: each oriented
`H,T,P,F` component has its own six support bounds.

This file records the exact discounted Bellman certificate obtained from the
twenty-two authenticated source occurrences.  It proves, without numerical
evaluation, that every edge map preserves the corresponding componentwise
six-half-plane bounds.  Address-series telescoping then places every abstract
CAP internal-window component in its certified polyhedron.  Taking the union
over all components recovers the published centered edge-`φ` regular hexagon
as an exact upper bound for the total window.

No equality with the regular hexagon is asserted here.
-/

namespace EEPRH
namespace HatHull
namespace CAPRegularHexagonUpperBound

open scoped Topology
open Set
open Filter
open MetaTile
open CAPReturnFourierModule
open CAPSourceDisplacementTable
open CAPCutAndProjectDensity
open CAPMinkowskiTorus
open CAPAncestryPhaseCocycle
open CAPInternalWindowIFS
open CAPInternalWindowCoding
open CAPInternalHierarchyPhase
open CAPTotalInternalWindow
open CAPDensityAlgebra
open CAPRegularHexagonCandidate
open AnalyticEEP.NativeHatFrequencyModule

noncomputable section

/-! ## Six support directions and the exact Bellman table -/

/--
Six equally normalized support functionals, ordered clockwise.  Their common
upper bound `√3 φ` cuts out the centered flat-topped edge-`φ` hexagon.
-/
def capHexSupport
    (direction : Fin 6)
    (point : CAPProjectionPlane) : ℝ :=
  ![2 * point.2,
    Real.sqrt 3 * point.1 + point.2,
    Real.sqrt 3 * point.1 - point.2,
    -(2 * point.2),
    -(Real.sqrt 3 * point.1 + point.2),
    -(Real.sqrt 3 * point.1 - point.2)] direction

/-- Direction seen in the reference orientation of an oriented component. -/
def referenceSupportDirection
    (orientation direction : Fin 6) : Fin 6 :=
  ⟨(direction.1 + 6 - orientation.1) % 6,
    Nat.mod_lt _ (by decide)⟩

/--
Exact reference-orientation support values solving the discounted Bellman
inequalities.  Values are stored in the real Hat coordinate `ℤ[φ]`.
-/
def capReferenceSupportValue
    (kind : MetaTile)
    (direction : Fin 6) : ℝ :=
  match kind with
  | H =>
      ![0, 0,
        -6 + 4 * capPhiReal,
        -5 + 4 * capPhiReal,
        capPhiReal,
        -3 + 2 * capPhiReal] direction
  | T =>
      ![-5 + 4 * capPhiReal,
        capPhiReal,
        -3 + 2 * capPhiReal,
        -19 + 11 * capPhiReal,
        -14 + 8 * capPhiReal,
        2 - capPhiReal] direction
  | P =>
      ![-7 + 5 * capPhiReal,
        -8 + 5 * capPhiReal,
        0, 0,
        7 - 4 * capPhiReal,
        -5 + 4 * capPhiReal] direction
  | F =>
      ![-7 + 5 * capPhiReal,
        -2 + capPhiReal,
        1 - capPhiReal,
        8 - 5 * capPhiReal,
        3 - capPhiReal,
        capPhiReal] direction

/-- Support bound for an oriented component and a global direction. -/
def capComponentSupportBound
    (component : CAPWindowClass)
    (direction : Fin 6) : ℝ :=
  Real.sqrt 3 *
    capReferenceSupportValue component.1
      (referenceSupportDirection component.2 direction)

/-- The componentwise six-half-plane upper polyhedron. -/
def capComponentUpperPolyhedron
    (component : CAPWindowClass) :
    Set CAPProjectionPlane :=
  {point |
    ∀ direction : Fin 6,
      capHexSupport direction point ≤
        capComponentSupportBound component direction}

theorem capHexSupport_zero
    (direction : Fin 6) :
    capHexSupport direction 0 = 0 := by
  fin_cases direction <;>
    simp [capHexSupport]

theorem capHexSupport_add
    (direction : Fin 6)
    (left right : CAPProjectionPlane) :
    capHexSupport direction (left + right) =
      capHexSupport direction left +
        capHexSupport direction right := by
  fin_cases direction <;>
    simp [capHexSupport] <;> ring

theorem capHexSupport_smul
    (direction : Fin 6)
    (scalar : ℝ)
    (point : CAPProjectionPlane) :
    capHexSupport direction (scalar • point) =
      scalar * capHexSupport direction point := by
  fin_cases direction <;>
    simp [capHexSupport] <;> ring

theorem continuous_capHexSupport
    (direction : Fin 6) :
    Continuous (capHexSupport direction) := by
  unfold capHexSupport
  fin_cases direction <;> fun_prop

theorem etaConjReal_eq_two_sub_capPhiReal :
    etaConjReal = 2 - capPhiReal := by
  rw [etaConjReal, capPhiReal,
    AnalyticEEP.etaReal]
  ring

theorem referenceSupportDirection_addOrientation
    (left right direction : Fin 6) :
    referenceSupportDirection
        (addOrientation left right) direction =
      referenceSupportDirection right
        (referenceSupportDirection left direction) := by
  fin_cases left <;>
    fin_cases right <;>
    fin_cases direction <;> rfl

theorem capHexSupport_internalStarRotation
    (orientation direction : Fin 6)
    (point : CAPProjectionPlane) :
    capHexSupport direction
        (internalStarRotation orientation point) =
      capHexSupport
        (referenceSupportDirection orientation direction)
        point := by
  rcases point with ⟨x, y⟩
  have hsqrt :
      Real.sqrt 3 ^ 2 = 3 := by
    norm_num
  have hsqrt3 :
      Real.sqrt 3 ^ 3 =
        3 * Real.sqrt 3 := by
    calc
      Real.sqrt 3 ^ 3 =
          Real.sqrt 3 ^ 2 * Real.sqrt 3 := by ring
      _ = 3 * Real.sqrt 3 := by rw [hsqrt]
  have hsqrt4 :
      Real.sqrt 3 ^ 4 = 9 := by
    calc
      Real.sqrt 3 ^ 4 =
          (Real.sqrt 3 ^ 2) ^ 2 := by ring
      _ = 9 := by rw [hsqrt]; norm_num
  have hsqrt5 :
      Real.sqrt 3 ^ 5 =
        9 * Real.sqrt 3 := by
    calc
      Real.sqrt 3 ^ 5 =
          Real.sqrt 3 ^ 4 * Real.sqrt 3 := by ring
      _ = 9 * Real.sqrt 3 := by rw [hsqrt4]
  have hsqrt6 :
      Real.sqrt 3 ^ 6 = 27 := by
    calc
      Real.sqrt 3 ^ 6 =
          (Real.sqrt 3 ^ 2) ^ 3 := by ring
      _ = 27 := by rw [hsqrt]; norm_num
  fin_cases orientation <;>
    fin_cases direction <;>
    simp [capHexSupport,
      referenceSupportDirection,
      internalStarRotation,
      internalStarRotateBy,
      internalStarRotate60,
      Function.iterate_succ_apply'] <;>
    ring_nf <;>
    simp only [hsqrt, hsqrt3, hsqrt4,
      hsqrt5, hsqrt6] <;>
    ring

theorem edgeInternalTranslation_eq_rotated_reference
    (kind : MetaTile)
    (orientation : Fin 6)
    (slot : ChildSlot kind) :
    edgeInternalTranslation
        ⟨(kind, orientation), slot⟩ =
      internalStarRotation orientation
        (capInternalProjection
          (sourceChildDisplacementCoefficient
            kind slot)) := by
  exact
    capInternalProjection_capXi_pow_mul
      orientation.1
      (sourceChildDisplacementCoefficient
        kind slot)

/-!
The following is the finite exact heart of the certificate.  It checks all
twenty-two reference source cases and all six support directions
symbolically.  Rotation covariance then supplies all twenty-four oriented
components.
-/
set_option maxHeartbeats 2000000 in
theorem reference_edge_support_Bellman
    (kind : MetaTile)
    (slot : ChildSlot kind)
    (direction : Fin 6) :
    capHexSupport direction
          (capInternalProjection
            (sourceChildDisplacementCoefficient
              kind slot)) +
        etaConjReal *
          (Real.sqrt 3 *
            capReferenceSupportValue kind direction) ≤
      Real.sqrt 3 *
        capReferenceSupportValue
          (childType kind slot)
          (referenceSupportDirection
            (sourceChildOrientation kind slot)
            direction) := by
  cases kind <;>
    fin_cases slot <;>
    fin_cases direction <;>
    dsimp [capHexSupport,
      capReferenceSupportValue,
      referenceSupportDirection,
      childType, substitutionWord,
      sourceChildOrientation,
      sourceChildDisplacementCoefficient,
      capQCoefficient, capMk] <;>
    norm_num [
      capInternalProjection_apply,
      internalRealEmbedding,
      internalImagEmbedding,
      capRealFrequency, capXiFrequency,
      contractingCoordinate,
      etaConjReal_eq_two_sub_capPhiReal] <;>
    ring_nf at * <;>
    (try simp only [capPhiReal_relation] at *) <;>
    (try ring_nf at *) <;>
    nlinarith [capPhiReal_relation,
      capPhiReal_pos,
      Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

theorem edge_support_Bellman
    (edge : CAPWindowEdge)
    (direction : Fin 6) :
    capHexSupport direction
          (edgeInternalTranslation edge) +
        etaConjReal *
          capComponentSupportBound
            (edgeSource edge) direction ≤
      capComponentSupportBound
        (edgeTarget edge) direction := by
  rcases edge with ⟨⟨kind, orientation⟩, slot⟩
  rw [edgeInternalTranslation_eq_rotated_reference,
    capHexSupport_internalStarRotation]
  change
    capHexSupport
          (referenceSupportDirection orientation direction)
          (capInternalProjection
            (sourceChildDisplacementCoefficient
              kind slot)) +
        etaConjReal *
          (Real.sqrt 3 *
            capReferenceSupportValue kind
              (referenceSupportDirection
                orientation direction)) ≤
      Real.sqrt 3 *
        capReferenceSupportValue
          (childType kind slot)
          (referenceSupportDirection
            (addOrientation orientation
              (sourceChildOrientation kind slot))
            direction)
  rw [referenceSupportDirection_addOrientation]
  exact
    reference_edge_support_Bellman
      kind slot
      (referenceSupportDirection orientation direction)

/-! ## Edgewise component invariance -/

theorem edgeAffine_mem_componentUpperPolyhedron
    (edge : CAPWindowEdge)
    (point : CAPProjectionPlane)
    (membership :
      point ∈
        capComponentUpperPolyhedron
          (edgeSource edge)) :
    edgeAffine edge point ∈
      capComponentUpperPolyhedron
        (edgeTarget edge) := by
  intro direction
  rw [edgeAffine, capHexSupport_add,
    capHexSupport_smul]
  calc
    etaConjReal *
          capHexSupport direction point +
        capHexSupport direction
          (edgeInternalTranslation edge) ≤
      etaConjReal *
          capComponentSupportBound
            (edgeSource edge) direction +
        capHexSupport direction
          (edgeInternalTranslation edge) := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left
          (membership direction)
          etaConjReal_pos.le)
        le_rfl
    _ =
      capHexSupport direction
          (edgeInternalTranslation edge) +
        etaConjReal *
          capComponentSupportBound
            (edgeSource edge) direction := by
      ring
    _ ≤
      capComponentSupportBound
        (edgeTarget edge) direction :=
      edge_support_Bellman edge direction

/-! ## Uniform residual control for infinite address telescoping -/

theorem capPhiReal_lt_two :
    capPhiReal < 2 := by
  nlinarith [capPhiReal_relation,
    capPhiReal_pos]

theorem capReferenceSupportValue_lower
    (kind : MetaTile)
    (direction : Fin 6) :
    (-20 : ℝ) ≤
      capReferenceSupportValue kind direction := by
  cases kind <;>
    fin_cases direction <;>
    dsimp [capReferenceSupportValue] <;>
    nlinarith [capPhiReal_pos,
      capPhiReal_lt_two]

theorem capComponentSupportBound_lower
    (component : CAPWindowClass)
    (direction : Fin 6) :
    -(20 * Real.sqrt 3) ≤
      capComponentSupportBound component direction := by
  rw [capComponentSupportBound]
  have hsqrtNonneg :
      0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hmul :=
    mul_le_mul_of_nonneg_left
      (capReferenceSupportValue_lower
        component.1
        (referenceSupportDirection
          component.2 direction))
      hsqrtNonneg
  nlinarith

/-! ## Telescoping along every legal backward address -/

/--
Finite Bellman telescoping with the exact terminal component retained.

The point coded by the first `depth` edges contributes its six directional
supports.  The only missing tail is the contracted support budget of the
component reached at depth `depth`.
-/
theorem windowAddressPartialSum_support_with_residual :
    ∀ (depth : ℕ)
      (address : CAPWindowBackwardAddress)
      (direction : Fin 6),
      capHexSupport direction
          (windowAddressPartialSum depth address) +
          etaConjReal ^ depth *
            capComponentSupportBound
              (edgeTarget (address.1 depth)) direction ≤
        capComponentSupportBound
          (edgeTarget (address.1 0)) direction := by
  intro depth
  induction depth with
  | zero =>
      intro address direction
      simp [windowAddressPartialSum,
        capHexSupport_zero]
  | succ depth inductionHypothesis =>
      intro address direction
      rw [windowAddressPartialSum_succ_front,
        capHexSupport_add,
        capHexSupport_smul]
      have shiftedBound :=
        inductionHypothesis
          (windowAddressShift address) direction
      have scaledShiftedBound :=
        mul_le_mul_of_nonneg_left
          shiftedBound etaConjReal_pos.le
      have bellman :=
        edge_support_Bellman
          (address.1 0) direction
      calc
        (capHexSupport direction
              (edgeInternalTranslation
                (address.1 0)) +
            etaConjReal *
              capHexSupport direction
                (windowAddressPartialSum depth
                  (windowAddressShift address))) +
            etaConjReal ^ (depth + 1) *
              capComponentSupportBound
                (edgeTarget
                  (address.1 (depth + 1)))
                direction =
          capHexSupport direction
              (edgeInternalTranslation
                (address.1 0)) +
            etaConjReal *
              (capHexSupport direction
                  (windowAddressPartialSum depth
                    (windowAddressShift address)) +
                etaConjReal ^ depth *
                  capComponentSupportBound
                    (edgeTarget
                      ((windowAddressShift address).1
                        depth))
                    direction) := by
              rw [windowAddressShift_apply, pow_succ']
              ring
        _ ≤
          capHexSupport direction
              (edgeInternalTranslation
                (address.1 0)) +
            etaConjReal *
              capComponentSupportBound
                (edgeTarget
                  ((windowAddressShift address).1 0))
                direction := by
              exact add_le_add le_rfl
                scaledShiftedBound
        _ =
          capHexSupport direction
              (edgeInternalTranslation
                (address.1 0)) +
            etaConjReal *
              capComponentSupportBound
                (edgeSource (address.1 0))
                direction := by
              rw [windowAddressShift_apply,
                ← address.2 0]
        _ ≤
          capComponentSupportBound
            (edgeTarget (address.1 0)) direction :=
              bellman

/--
Uniform finite-prefix bound after replacing the terminal component by the
global lower estimate `-20√3`.
-/
theorem windowAddressPartialSum_support_le
    (depth : ℕ)
    (address : CAPWindowBackwardAddress)
    (direction : Fin 6) :
    capHexSupport direction
        (windowAddressPartialSum depth address) ≤
      capComponentSupportBound
          (edgeTarget (address.1 0)) direction +
        etaConjReal ^ depth *
          (20 * Real.sqrt 3) := by
  have telescoped :=
    windowAddressPartialSum_support_with_residual
      depth address direction
  have terminalLower :=
    capComponentSupportBound_lower
      (edgeTarget (address.1 depth)) direction
  have scaledTerminalLower :=
    mul_le_mul_of_nonneg_left terminalLower
      (pow_nonneg etaConjReal_pos.le depth)
  nlinarith

/--
Every infinite legal backward address satisfies the component support
certificate of its first target.
-/
theorem windowAddressPhase_support_le
    (address : CAPWindowBackwardAddress)
    (direction : Fin 6) :
    capHexSupport direction
        (windowAddressPhase address) ≤
      capComponentSupportBound
        (edgeTarget (address.1 0)) direction := by
  have supportContinuous :
      Tendsto
        (capHexSupport direction)
        (𝓝 (windowAddressPhase address))
        (𝓝
          (capHexSupport direction
            (windowAddressPhase address))) :=
    (continuous_capHexSupport direction).continuousAt
  have supportLimit :
      Tendsto
        (capHexSupport direction ∘
          fun depth =>
            windowAddressPartialSum depth address)
        atTop
        (𝓝
          (capHexSupport direction
            (windowAddressPhase address))) := by
    have composed :=
      supportContinuous.comp
        (tendsto_windowAddressPartialSum address)
    exact composed
  have residualLimit :
      Tendsto
        (fun depth =>
          capComponentSupportBound
              (edgeTarget (address.1 0)) direction +
            etaConjReal ^ depth *
              (20 * Real.sqrt 3))
        atTop
        (𝓝
          (capComponentSupportBound
            (edgeTarget (address.1 0)) direction)) := by
    simpa using
      (tendsto_const_nhds.add
        ((tendsto_pow_atTop_nhds_zero_of_lt_one
          etaConjReal_pos.le etaConjReal_lt_one).mul_const
            (20 * Real.sqrt 3)))
  exact
    le_of_tendsto_of_tendsto'
      supportLimit residualLimit
      (fun depth => by
        simpa only [Function.comp_apply] using
          windowAddressPartialSum_support_le
            depth address direction)

/-! ## Component and total-window containment -/

/-- Every abstract CAP component lies in its exact Bellman polyhedron. -/
theorem capInternalWindows_subset_componentUpperPolyhedron
    (target : CAPWindowClass) :
    (capInternalWindows target :
        Set CAPProjectionPlane) ⊆
      capComponentUpperPolyhedron target := by
  intro point membership
  rw [capInternalWindows_eq_range_windowAddressPhase
    target] at membership
  obtain ⟨address, rfl⟩ := membership
  intro direction
  have bound :=
    windowAddressPhase_support_le
      address.1 direction
  simpa only [address.2] using bound

/-- Every reference component support is at most the global hexagon support. -/
theorem capReferenceSupportValue_upper
    (kind : MetaTile)
    (direction : Fin 6) :
    capReferenceSupportValue kind direction ≤
      capPhiReal := by
  cases kind <;>
    fin_cases direction <;>
    dsimp [capReferenceSupportValue] <;>
    nlinarith [capPhiReal_relation,
      capPhiReal_pos]

/-- Every oriented component support is at most `√3 φ`. -/
theorem capComponentSupportBound_upper
    (component : CAPWindowClass)
    (direction : Fin 6) :
    capComponentSupportBound component direction ≤
      Real.sqrt 3 * capPhiReal := by
  rw [capComponentSupportBound]
  exact
    mul_le_mul_of_nonneg_left
      (capReferenceSupportValue_upper
        component.1
        (referenceSupportDirection
          component.2 direction))
      (Real.sqrt_nonneg 3)

/--
The six normalized support inequalities are exactly strong enough for
membership in the centered edge-`φ` hexagon.
-/
theorem mem_capRegularHexagonCandidate_of_support_le
    (point : CAPProjectionPlane)
    (supportBound :
      ∀ direction : Fin 6,
        capHexSupport direction point ≤
          Real.sqrt 3 * capPhiReal) :
    point ∈ capRegularHexagonCandidate := by
  have h0 := supportBound (0 : Fin 6)
  have h1 := supportBound (1 : Fin 6)
  have h2 := supportBound (2 : Fin 6)
  have h3 := supportBound (3 : Fin 6)
  have h4 := supportBound (4 : Fin 6)
  have h5 := supportBound (5 : Fin 6)
  have h5Evaluation :
      capHexSupport (5 : Fin 6) point =
        point.2 - Real.sqrt 3 * point.1 := by
    simp [capHexSupport]
  rw [h5Evaluation] at h5
  norm_num [capHexSupport,
    Matrix.cons_val_two,
    Matrix.cons_val_three,
    Matrix.cons_val_four] at h0 h1 h2 h3 h4
  rw [mem_capRegularHexagonCandidate_iff]
  dsimp [capHexagonApothem,
    capHexagonDiagonalBound]
  constructor
  · nlinarith
  constructor
  · nlinarith
  constructor
  · nlinarith
  constructor
  · nlinarith
  constructor <;> nlinarith

/-- Every oriented CAP component lies in the common regular hexagon. -/
theorem capInternalWindows_subset_regularHexagon
    (target : CAPWindowClass) :
    (capInternalWindows target :
        Set CAPProjectionPlane) ⊆
      capRegularHexagonCandidate := by
  intro point membership
  apply
    mem_capRegularHexagonCandidate_of_support_le
  intro direction
  exact
    ((capInternalWindows_subset_componentUpperPolyhedron
      target membership) direction).trans
        (capComponentSupportBound_upper
          target direction)

/--
The complete abstract CAP internal window is contained in the published
centered regular hexagon of edge length `φ`.
-/
theorem capTotalInternalWindow_subset_regularHexagon :
    (capTotalInternalWindow :
        Set CAPProjectionPlane) ⊆
      capRegularHexagonCandidate := by
  intro point membership
  rw [mem_capTotalInternalWindow_iff] at membership
  obtain ⟨target, targetMembership⟩ := membership
  exact
    capInternalWindows_subset_regularHexagon
      target targetMembership

/-! ## Exact obstruction to polyhedral reverse inclusion -/

/--
A vertex of the reference `H` Bellman polyhedron, written in the ambient
internal `(x,y)` chart.  In normalized support coordinates it is
`(z₁,z₂) = (0,-6+4φ)`.
-/
def capHPolyhedronWitness : CAPProjectionPlane :=
  (-3 + 2 * capPhiReal,
    Real.sqrt 3 * (3 - 2 * capPhiReal))

/-- The obstruction point really belongs to the reference `H` polyhedron. -/
theorem capHPolyhedronWitness_mem :
    capHPolyhedronWitness ∈
      capComponentUpperPolyhedron (H, 0) := by
  intro direction
  fin_cases direction <;>
    norm_num [capHPolyhedronWitness,
      capComponentUpperPolyhedron,
      capComponentSupportBound,
      capReferenceSupportValue,
      referenceSupportDirection,
      capHexSupport,
      Matrix.cons_val_two,
      Matrix.cons_val_three,
      Matrix.cons_val_four] <;>
    ring_nf <;>
    nlinarith [capPhiReal_relation,
      capPhiReal_pos,
      Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

/-! The eight exact source occurrences ending in the reference `H` class. -/

def capHIncomingH0 : CAPWindowEdge :=
  ⟨(H, 0), ⟨0, by decide⟩⟩

def capHIncomingH1 : CAPWindowEdge :=
  ⟨(H, 0), ⟨1, by decide⟩⟩

def capHIncomingH2 : CAPWindowEdge :=
  ⟨(H, 2), ⟨2, by decide⟩⟩

def capHIncomingT0 : CAPWindowEdge :=
  ⟨(T, 0), ⟨0, by decide⟩⟩

def capHIncomingP1 : CAPWindowEdge :=
  ⟨(P, 1), ⟨1, by decide⟩⟩

def capHIncomingP3 : CAPWindowEdge :=
  ⟨(P, 0), ⟨3, by decide⟩⟩

def capHIncomingF1 : CAPWindowEdge :=
  ⟨(F, 1), ⟨1, by decide⟩⟩

def capHIncomingF3 : CAPWindowEdge :=
  ⟨(F, 0), ⟨3, by decide⟩⟩

/-!
Lean does not definitionally normalize dependent `Fin` vector lookups after
an edge has been recovered through the exhaustive incoming-edge
classification.  These eight reflexive facts expose the exact source digits
without any evaluator or approximation.
-/

@[simp] theorem capHSourceCoefficient_H0 :
    sourceChildDisplacementCoefficient
        H (⟨0, by decide⟩ : ChildSlot H) =
      capQCoefficient 1 3 (-3) (-3) := by
  rfl

@[simp] theorem capHSourceCoefficient_H1 :
    sourceChildDisplacementCoefficient
        H (⟨1, by decide⟩ : ChildSlot H) =
      capQCoefficient 0 0 0 0 := by
  rfl

@[simp] theorem capHSourceCoefficient_H2 :
    sourceChildDisplacementCoefficient
        H (⟨2, by decide⟩ : ChildSlot H) =
      capQCoefficient 1 1 (-3) (-9) := by
  rfl

@[simp] theorem capHSourceCoefficient_T0 :
    sourceChildDisplacementCoefficient
        T (⟨0, by decide⟩ : ChildSlot T) =
      capQCoefficient 1 4 3 6 := by
  rfl

@[simp] theorem capHSourceCoefficient_P1 :
    sourceChildDisplacementCoefficient
        P (⟨1, by decide⟩ : ChildSlot P) =
      capQCoefficient 2 5 0 (-3) := by
  rfl

@[simp] theorem capHSourceCoefficient_P3 :
    sourceChildDisplacementCoefficient
        P (⟨3, by decide⟩ : ChildSlot P) =
      capQCoefficient 4 8 0 0 := by
  rfl

@[simp] theorem capHSourceCoefficient_F1 :
    sourceChildDisplacementCoefficient
        F (⟨1, by decide⟩ : ChildSlot F) =
      capQCoefficient 2 5 0 (-3) := by
  rfl

@[simp] theorem capHSourceCoefficient_F3 :
    sourceChildDisplacementCoefficient
        F (⟨3, by decide⟩ : ChildSlot F) =
      capQCoefficient 4 8 0 0 := by
  rfl

/-- Exhaustive exact classification of the incoming reference-`H` edges. -/
theorem edgeTarget_eq_H_zero_iff
    (edge : CAPWindowEdge) :
    edgeTarget edge = (H, 0) ↔
      edge = capHIncomingH0 ∨
      edge = capHIncomingH1 ∨
      edge = capHIncomingH2 ∨
      edge = capHIncomingT0 ∨
      edge = capHIncomingP1 ∨
      edge = capHIncomingP3 ∨
      edge = capHIncomingF1 ∨
      edge = capHIncomingF3 := by
  rcases edge with ⟨⟨kind, orientation⟩, slot⟩
  cases kind <;>
    fin_cases orientation <;>
    fin_cases slot <;>
    decide

/--
For each incoming edge of the reference `H` component, one support direction
that separates the witness from that edge's polyhedral image.
-/
def capHReverseWitnessDirection
    (edge : CAPWindowEdge) : Fin 6 :=
  match edge with
  | ⟨(H, _), slot⟩ =>
      if slot.1 = 1 then 2 else 0
  | ⟨(T, _), _⟩ => 1
  | ⟨(P, _), _⟩ => 0
  | ⟨(F, _), slot⟩ =>
      if slot.1 = 3 then 1 else 0

/-
Exact separating inequality for every source occurrence ending in the
reference `H` component.
-/
set_option maxHeartbeats 2000000 in
theorem capHPolyhedronWitness_separates_incoming
    (edge : CAPWindowEdge)
    (targetEquation :
      edgeTarget edge = (H, 0)) :
    capHexSupport
          (capHReverseWitnessDirection edge)
          (edgeInternalTranslation edge) +
        etaConjReal *
          capComponentSupportBound
            (edgeSource edge)
            (capHReverseWitnessDirection edge) <
      capHexSupport
        (capHReverseWitnessDirection edge)
        capHPolyhedronWitness := by
  rcases
      (edgeTarget_eq_H_zero_iff edge).1
        targetEquation with
    edgeEquation | edgeEquation |
    edgeEquation | edgeEquation |
    edgeEquation | edgeEquation |
    edgeEquation | edgeEquation
  all_goals
    subst edge
  all_goals
    dsimp [capHIncomingH0,
      capHIncomingH1, capHIncomingH2,
      capHIncomingT0, capHIncomingP1,
      capHIncomingP3, capHIncomingF1,
      capHIncomingF3] at *
  all_goals
    rw [edgeInternalTranslation_eq_rotated_reference,
      capHexSupport_internalStarRotation]
  all_goals
    simp only [capHSourceCoefficient_H0,
      capHSourceCoefficient_H1,
      capHSourceCoefficient_H2,
      capHSourceCoefficient_T0,
      capHSourceCoefficient_P1,
      capHSourceCoefficient_P3,
      capHSourceCoefficient_F1,
      capHSourceCoefficient_F3]
  all_goals
    norm_num [capHIncomingH0,
      capHIncomingH1, capHIncomingH2,
      capHIncomingT0, capHIncomingP1,
      capHIncomingP3, capHIncomingF1,
      capHIncomingF3,
      capHReverseWitnessDirection,
      capHPolyhedronWitness,
      edgeSource,
      capComponentSupportBound,
      capReferenceSupportValue,
      referenceSupportDirection,
      capHexSupport,
      capInternalProjection_apply,
      internalRealEmbedding,
      internalImagEmbedding,
      capRealFrequency, capXiFrequency,
      contractingCoordinate,
      sourceChildDisplacementCoefficient,
      capQCoefficient, capMk,
      Matrix.cons_val_two,
      etaConjReal_eq_two_sub_capPhiReal] <;>
    ring_nf at * <;>
    (try simp only [capPhiReal_relation] at *) <;>
    (try ring_nf at *) <;>
    nlinarith [capPhiReal_relation,
      capPhiReal_pos,
      Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

/--
The witness is missed by every incoming affine image of the certified source
polyhedron.  Consequently the componentwise Bellman polyhedra are a strict
upper certificate, not an exact graph-directed fixed family.
-/
theorem capHPolyhedronWitness_not_mem_incoming_image
    (edge : CAPWindowEdge)
    (targetEquation :
      edgeTarget edge = (H, 0)) :
    capHPolyhedronWitness ∉
      edgeAffine edge ''
        capComponentUpperPolyhedron
          (edgeSource edge) := by
  rintro ⟨sourcePoint, sourceMembership,
    pointEquation⟩
  let direction :=
    capHReverseWitnessDirection edge
  have sourceBound :=
    sourceMembership direction
  have imageBound :
      capHexSupport direction
          (edgeAffine edge sourcePoint) ≤
        capHexSupport direction
            (edgeInternalTranslation edge) +
          etaConjReal *
            capComponentSupportBound
              (edgeSource edge) direction := by
    rw [edgeAffine, capHexSupport_add,
      capHexSupport_smul]
    nlinarith [mul_le_mul_of_nonneg_left
      sourceBound etaConjReal_pos.le]
  have separation :=
    capHPolyhedronWitness_separates_incoming
      edge targetEquation
  rw [← pointEquation] at separation
  exact (not_lt_of_ge imageBound) separation

/--
The strongest naive equality route fails: the reference `H` component
polyhedron is not covered by the union of incoming certified polyhedra.
-/
theorem componentUpperPolyhedron_not_subset_incoming_union :
    ¬ capComponentUpperPolyhedron (H, 0) ⊆
      ⋃ edge : IncomingEdge (H, 0),
        edgeAffine edge.1 ''
          capComponentUpperPolyhedron
            (edgeSource edge.1) := by
  intro inclusion
  have imageMembership :=
    inclusion capHPolyhedronWitness_mem
  rw [Set.mem_iUnion] at imageMembership
  obtain ⟨edge, edgeMembership⟩ :=
    imageMembership
  exact
    capHPolyhedronWitness_not_mem_incoming_image
      edge.1 edge.2 edgeMembership

end

end CAPRegularHexagonUpperBound
end HatHull
end EEPRH
