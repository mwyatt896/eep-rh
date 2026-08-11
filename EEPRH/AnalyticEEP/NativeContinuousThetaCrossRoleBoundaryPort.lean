import EEPRH.AnalyticEEP.NativeContinuousThetaNondegenerateChiralBoundaryRelation

/-!
# The concrete cross-role positive boundary port

This file carries out the finite algebraic gate proposed after the
nondegenerate chiral-boundary audit.  The two authenticated source incidences
inject the theta source into the visible and reservoir energy rows.  Their
positive Green defect is therefore exposed by the cross-role trace

`state ↦ (source, visible + reservoir)`.

The resulting port has an exact nondegenerate scattering decomposition and
balances the duplicated unit-source witness.  The final section tests the
most direct Hat-chiral closure, namely channel swap.  That closure preserves
the positive CAP metric, but on a closed theta state it forces the visible
mode to vanish.  Hence the primitive channel swap is not the missing
canonical theta boundary condition.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeContinuousThetaCrossRoleBoundaryPort

open NativeChiralCAPFiberHilbertLift
open NativeContinuousThetaCAPHilbertCarrier
open NativeContinuousThetaXiZeroSourceCarrier
open NativeContinuousThetaXiZeroCanonicalCarrier
open NativeContinuousThetaNondegenerateChiralBoundaryRelation
open NativeContinuousThetaSeamCompression
open NativeContinuousThetaBilateralSourcePort
open NativeContinuousThetaSourceCouplingLift
open NativeContinuousThetaOffDiagonalSourcePort
open NativeContinuousThetaNormalizedSourceBoundaryAudit
open NativeContinuousThetaDynamicPairReservoir
open NativeHedenmalmThetaGaugeCandidate
open NativeContinuousThetaGraphDomain
open NativeBilateralThetaCAPSeam
open NativeDivisionFreeThetaCAPPencil

noncomputable section

set_option maxHeartbeats 800000

/-! ## Primitive cross-role traces -/

/-- Two scalar CAP channels, equipped through the standard positive chiral
embedding with the metric `P = [[3,2],[2,3]]`. -/
abbrev ContinuousThetaCAPScalarFiber := CAPFiberDomain ℂ

/-- Extract the source coordinate in each chiral CAP channel. -/
def crossRoleSourceTrace :
    ContinuousThetaCAPCoefficientFiber →ₗ[ℂ]
      ContinuousThetaCAPScalarFiber where
  toFun := fun state => WithLp.toLp 2 ![
    WithLp.ofLp (WithLp.ofLp state 0) 1,
    WithLp.ofLp (WithLp.ofLp state 1) 1]
  map_add' := by
    intro left right
    apply PiLp.ext
    intro channel
    fin_cases channel <;> simp
  map_smul' := by
    intro scalar state
    apply PiLp.ext
    intro channel
    fin_cases channel <;> simp

/-- Extract the visible-plus-reservoir cross-role coordinate in each CAP
channel. -/
def crossRoleMomentumTrace :
    ContinuousThetaCAPCoefficientFiber →ₗ[ℂ]
      ContinuousThetaCAPScalarFiber where
  toFun := fun state => WithLp.toLp 2 ![
    WithLp.ofLp (WithLp.ofLp state 0) 0 +
      WithLp.ofLp (WithLp.ofLp state 0) 2,
    WithLp.ofLp (WithLp.ofLp state 1) 0 +
      WithLp.ofLp (WithLp.ofLp state 1) 2]
  map_add' := by
    intro left right
    apply PiLp.ext
    intro channel
    fin_cases channel <;> simp <;> module
  map_smul' := by
    intro scalar state
    apply PiLp.ext
    intro channel
    fin_cases channel <;> simp <;> ring

/-- The actual source-incidence injection into the two retained positive
energy roles. -/
def crossRoleSourceInjection :
    ContinuousThetaCAPCoefficientFiber →ₗ[ℂ]
      ContinuousThetaCAPCoefficientFiber where
  toFun := fun state => WithLp.toLp 2 ![
    WithLp.toLp 2 ![
      Complex.I * WithLp.ofLp (WithLp.ofLp state 0) 1,
      0,
      Complex.I * WithLp.ofLp (WithLp.ofLp state 0) 1],
    WithLp.toLp 2 ![
      Complex.I * WithLp.ofLp (WithLp.ofLp state 1) 1,
      0,
      Complex.I * WithLp.ofLp (WithLp.ofLp state 1) 1]]
  map_add' := by
    intro left right
    apply PiLp.ext
    intro channel
    fin_cases channel <;>
      apply PiLp.ext <;>
      intro role <;>
      fin_cases role <;> simp <;> ring
  map_smul' := by
    intro scalar state
    apply PiLp.ext
    intro channel
    fin_cases channel <;>
      apply PiLp.ext <;>
      intro role <;>
      fin_cases role <;> simp <;> ring

/-- Positive CAP pairing on the scalar two-channel coefficient fibre. -/
def capScalarPositivePairing
    (left right : ContinuousThetaCAPScalarFiber) : ℂ :=
  inner ℂ
    (capFiberPositiveEmbedding ℂ left)
    (capFiberPositiveEmbedding ℂ right)

/-- Coordinate formula for the positive CAP pairing, valid over every
complex Hilbert coefficient fibre.  Factoring through this lemma prevents
later finite proofs from repeatedly expanding all four chiral channels. -/
theorem capFiberPositivePairing_eq
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (left right : CAPFiberDomain H) :
    inner ℂ (capFiberPositiveEmbedding H left)
        (capFiberPositiveEmbedding H right) =
      3 * inner ℂ (WithLp.ofLp left 0) (WithLp.ofLp right 0) +
      2 * inner ℂ (WithLp.ofLp left 0) (WithLp.ofLp right 1) +
      2 * inner ℂ (WithLp.ofLp left 1) (WithLp.ofLp right 0) +
      3 * inner ℂ (WithLp.ofLp left 1) (WithLp.ofLp right 1) := by
  simp [capFiberPositiveEmbedding, PiLp.inner_apply,
    Fin.sum_univ_four, inner_add_left, inner_add_right]
  ring

/-- The cross-role Green form generated by the two source incidences. -/
def crossRoleBoundaryGreenForm
    (left right : ContinuousThetaCAPCoefficientFiber) : ℂ :=
  -Complex.I *
    (capScalarPositivePairing
        (crossRoleSourceTrace left) (crossRoleMomentumTrace right) +
      capScalarPositivePairing
        (crossRoleMomentumTrace left) (crossRoleSourceTrace right))

/-! ## Exact finite Green decomposition -/

/-- The source part of the positive bulk Green defect is exactly the
cross-role boundary form. -/
theorem sourceInjection_green_eq_crossRoleBoundaryGreenForm
    (left right : ContinuousThetaCAPCoefficientFiber) :
    inner ℂ
        (capFiberPositiveEmbedding ContinuousThetaRoleFiber
          (crossRoleSourceInjection left))
        (capFiberPositiveEmbedding ContinuousThetaRoleFiber
          (eraseThetaSourceCoefficientFiber right)) -
      inner ℂ
        (capFiberPositiveEmbedding ContinuousThetaRoleFiber
          (eraseThetaSourceCoefficientFiber left))
        (capFiberPositiveEmbedding ContinuousThetaRoleFiber
          (crossRoleSourceInjection right)) =
      crossRoleBoundaryGreenForm left right := by
  simp only [crossRoleBoundaryGreenForm, capScalarPositivePairing]
  simp_rw [capFiberPositivePairing_eq]
  simp [crossRoleSourceInjection, crossRoleSourceTrace,
    crossRoleMomentumTrace, eraseThetaSourceCoefficientFiber,
    eraseThetaSourceRoleFiber, PiLp.inner_apply, Fin.sum_univ_three,
    inner_add_left, inner_add_right, inner_smul_left, inner_smul_right]
  ring

/-- Removing the source from the state removes exactly the primitive source
injection from the source-separated generator. -/
theorem sourceSeparatedEnergyGenerator_eq_sourceFree_add_injection
    (pairDerivative : ℝ)
    (state firstDerivative : ContinuousThetaCAPCoefficientFiber) :
    sourceSeparatedEnergyGeneratorCoefficientJet pairDerivative
        state firstDerivative =
      sourceSeparatedEnergyGeneratorCoefficientJet pairDerivative
          (eraseThetaSourceCoefficientFiber state) firstDerivative +
        crossRoleSourceInjection state := by
  apply PiLp.ext
  intro channel
  fin_cases channel <;>
    apply PiLp.ext <;>
    intro role <;>
    fin_cases role <;>
    simp [sourceSeparatedEnergyGeneratorCoefficientJet,
      sourceSeparatedEnergyGeneratorRoleJet,
      sourceSeparatedVisibleGeneratorJet,
      sourceSeparatedReservoirGeneratorJet,
      dynamicThetaPairReservoirGeneratorJet,
      crossRoleSourceInjection, eraseThetaSourceCoefficientFiber,
      eraseThetaSourceRoleFiber] <;>
    ring

/-- Green defect of the same positive energy generator after the source
coordinate has been set to zero. -/
def sourceFreePositiveBulkGreenDefectJet
    (pairDerivative : ℝ)
    (leftState leftFirst rightState rightFirst :
      ContinuousThetaCAPCoefficientFiber) : ℂ :=
  inner ℂ
      (capFiberPositiveEmbedding ContinuousThetaRoleFiber
        (sourceSeparatedEnergyGeneratorCoefficientJet pairDerivative
          (eraseThetaSourceCoefficientFiber leftState) leftFirst))
      (capFiberPositiveEmbedding ContinuousThetaRoleFiber
        (eraseThetaSourceCoefficientFiber rightState)) -
    inner ℂ
      (capFiberPositiveEmbedding ContinuousThetaRoleFiber
        (eraseThetaSourceCoefficientFiber leftState))
      (capFiberPositiveEmbedding ContinuousThetaRoleFiber
        (sourceSeparatedEnergyGeneratorCoefficientJet pairDerivative
          (eraseThetaSourceCoefficientFiber rightState) rightFirst))

/-- The complete positive Green defect is the source-free defect plus the
new cross-role port form. -/
theorem positiveBulkGreenDefect_eq_sourceFree_add_crossRole
    (pairDerivative : ℝ)
    (leftState leftFirst rightState rightFirst :
      ContinuousThetaCAPCoefficientFiber) :
    sourceSeparatedPositiveBulkGreenDefectJet pairDerivative
        leftState leftFirst rightState rightFirst =
      sourceFreePositiveBulkGreenDefectJet pairDerivative
          leftState leftFirst rightState rightFirst +
        crossRoleBoundaryGreenForm leftState rightState := by
  have hleft :=
    sourceSeparatedEnergyGenerator_eq_sourceFree_add_injection
      pairDerivative leftState leftFirst
  have hright :=
    sourceSeparatedEnergyGenerator_eq_sourceFree_add_injection
      pairDerivative rightState rightFirst
  rw [sourceSeparatedPositiveBulkGreenDefectJet,
    sourceFreePositiveBulkGreenDefectJet, hleft, hright]
  simp only [map_add, inner_add_left, inner_add_right]
  rw [← sourceInjection_green_eq_crossRoleBoundaryGreenForm]
  ring

/-- On the duplicated unit-source witness the source-free bulk vanishes, so
the cross-role port carries precisely the nonzero defect missed by the old
oriented seam. -/
theorem duplicated_unit_source_balanced_by_crossRolePort :
    sourceSeparatedPositiveBulkGreenDefectJet 0
        duplicatedUnitSourceCoefficientState zeroCoefficientFirstJet
        duplicatedUnitSourceCoefficientState zeroCoefficientFirstJet =
      crossRoleBoundaryGreenForm
        duplicatedUnitSourceCoefficientState
        duplicatedUnitSourceCoefficientState ∧
    crossRoleBoundaryGreenForm
        duplicatedUnitSourceCoefficientState
        duplicatedUnitSourceCoefficientState ≠ 0 := by
  have hfree :
      sourceFreePositiveBulkGreenDefectJet 0
          duplicatedUnitSourceCoefficientState zeroCoefficientFirstJet
          duplicatedUnitSourceCoefficientState zeroCoefficientFirstJet = 0 := by
    simp [sourceFreePositiveBulkGreenDefectJet,
      sourceSeparatedEnergyGeneratorCoefficientJet,
      sourceSeparatedEnergyGeneratorRoleJet,
      sourceSeparatedVisibleGeneratorJet,
      sourceSeparatedReservoirGeneratorJet,
      dynamicThetaPairReservoirGeneratorJet,
      duplicatedUnitSourceCoefficientState, unitSourceRoleState,
      zeroCoefficientFirstJet, eraseThetaSourceCoefficientFiber,
      eraseThetaSourceRoleFiber, capFiberPositiveEmbedding,
      PiLp.inner_apply, Fin.sum_univ_four, Fin.sum_univ_three]
  have heq :
      sourceSeparatedPositiveBulkGreenDefectJet 0
          duplicatedUnitSourceCoefficientState zeroCoefficientFirstJet
          duplicatedUnitSourceCoefficientState zeroCoefficientFirstJet =
        crossRoleBoundaryGreenForm
          duplicatedUnitSourceCoefficientState
          duplicatedUnitSourceCoefficientState := by
    rw [positiveBulkGreenDefect_eq_sourceFree_add_crossRole,
      hfree, zero_add]
  constructor
  · exact heq
  · intro hzero
    have hdefect :=
      duplicated_unit_source_positiveBulk_not_closed_by_orientedFlux
    apply hdefect.1
    rw [heq, hzero]

/-! ## Scattering form of the port -/

/-- Unnormalized incoming cross-role power variable. -/
def crossRoleIncomingTrace :
    ContinuousThetaCAPCoefficientFiber →ₗ[ℂ]
      ContinuousThetaCAPScalarFiber :=
  crossRoleSourceTrace + crossRoleMomentumTrace

/-- Unnormalized outgoing cross-role power variable. -/
def crossRoleOutgoingTrace :
    ContinuousThetaCAPCoefficientFiber →ₗ[ℂ]
      ContinuousThetaCAPScalarFiber :=
  crossRoleSourceTrace - crossRoleMomentumTrace

/-- Difference of incoming and outgoing positive CAP pairings. -/
def crossRoleScatteringDifference
    (left right : ContinuousThetaCAPCoefficientFiber) : ℂ :=
  capScalarPositivePairing
      (crossRoleIncomingTrace left) (crossRoleIncomingTrace right) -
    capScalarPositivePairing
      (crossRoleOutgoingTrace left) (crossRoleOutgoingTrace right)

/-- The cross-role Green form is the skew multiple of the positive
incoming-minus-outgoing power difference. -/
theorem two_mul_crossRoleBoundaryGreenForm_eq_scattering
    (left right : ContinuousThetaCAPCoefficientFiber) :
    2 * crossRoleBoundaryGreenForm left right =
      -Complex.I * crossRoleScatteringDifference left right := by
  simp [crossRoleBoundaryGreenForm, crossRoleScatteringDifference,
    crossRoleIncomingTrace, crossRoleOutgoingTrace,
    capScalarPositivePairing, inner_add_left, inner_add_right,
    inner_sub_left, inner_sub_right]
  ring

/-! ## First authenticated chiral-scattering candidate -/

/-- Swap the lower and upper scalar CAP channels. -/
def crossRoleChiralSwap :
    ContinuousThetaCAPScalarFiber ≃ₗ[ℂ]
      ContinuousThetaCAPScalarFiber where
  toFun := fun state => WithLp.toLp 2 ![
    WithLp.ofLp state 1, WithLp.ofLp state 0]
  invFun := fun state => WithLp.toLp 2 ![
    WithLp.ofLp state 1, WithLp.ofLp state 0]
  map_add' := by
    intro left right
    apply PiLp.ext
    intro channel
    fin_cases channel <;> simp
  map_smul' := by
    intro scalar state
    apply PiLp.ext
    intro channel
    fin_cases channel <;> simp
  left_inv := by
    intro state
    apply PiLp.ext
    intro channel
    fin_cases channel <;> simp
  right_inv := by
    intro state
    apply PiLp.ext
    intro channel
    fin_cases channel <;> simp

/-- Primitive chirality preserves the scalar positive CAP pairing. -/
theorem crossRoleChiralSwap_preserves_positivePairing
    (left right : ContinuousThetaCAPScalarFiber) :
    capScalarPositivePairing (crossRoleChiralSwap left)
        (crossRoleChiralSwap right) =
      capScalarPositivePairing left right := by
  simp [capScalarPositivePairing, crossRoleChiralSwap,
    capFiberPositiveEmbedding, PiLp.inner_apply,
    Fin.sum_univ_four, inner_add_left, inner_add_right]
  ring

/-- Closed domain of the direct chiral scattering candidate. -/
def crossRoleChiralSwapDomain :
    Submodule ℂ ContinuousThetaCAPCoefficientFiber :=
  LinearMap.ker
    (crossRoleOutgoingTrace -
      crossRoleChiralSwap.toLinearMap.comp crossRoleIncomingTrace)

/-- Membership is the fixed scattering equation. -/
theorem mem_crossRoleChiralSwapDomain_iff
    (state : ContinuousThetaCAPCoefficientFiber) :
    state ∈ crossRoleChiralSwapDomain ↔
      crossRoleOutgoingTrace state =
        crossRoleChiralSwap (crossRoleIncomingTrace state) := by
  change
    (crossRoleOutgoingTrace -
      crossRoleChiralSwap.toLinearMap.comp crossRoleIncomingTrace) state = 0 ↔ _
  change crossRoleOutgoingTrace state -
      crossRoleChiralSwap (crossRoleIncomingTrace state) = 0 ↔ _
  exact sub_eq_zero

/-- The fixed chiral scattering graph is isotropic for the new cross-role
Green form.  This is the finite symmetry gate supplied by positive-metric
preservation of the authenticated channel swap. -/
theorem crossRoleBoundaryGreenForm_eq_zero_of_mem_chiralSwap
    (left right : ContinuousThetaCAPCoefficientFiber)
    (hleft : left ∈ crossRoleChiralSwapDomain)
    (hright : right ∈ crossRoleChiralSwapDomain) :
    crossRoleBoundaryGreenForm left right = 0 := by
  have houtLeft :=
    (mem_crossRoleChiralSwapDomain_iff left).mp hleft
  have houtRight :=
    (mem_crossRoleChiralSwapDomain_iff right).mp hright
  have hscattering : crossRoleScatteringDifference left right = 0 := by
    rw [crossRoleScatteringDifference, houtLeft, houtRight,
      crossRoleChiralSwap_preserves_positivePairing, sub_self]
  have htwo := two_mul_crossRoleBoundaryGreenForm_eq_scattering left right
  rw [hscattering, mul_zero] at htwo
  exact (mul_eq_zero.mp htwo).resolve_left (by norm_num)

/-- On a closed bilateral source state, the direct chiral scattering rule is
equivalent to vanishing of the common visible-plus-reservoir mode. -/
theorem closed_bilateral_mem_chiralSwap_iff_visible_zero
    (visible source : ℂ) :
    (WithLp.toLp 2 ![
        coupledThetaSourceStateRoleFiber
          (CoupledThetaSourceState.diagonal visible source),
        coupledThetaSourceStateRoleFiber
          (CoupledThetaSourceState.diagonal visible source)] :
        ContinuousThetaCAPCoefficientFiber) ∈
        crossRoleChiralSwapDomain ↔
      visible = 0 := by
  rw [mem_crossRoleChiralSwapDomain_iff]
  constructor
  · intro h
    have hcoordinate := congrArg
      (fun state : ContinuousThetaCAPScalarFiber =>
        WithLp.ofLp state (0 : Fin 2)) h
    simp [crossRoleOutgoingTrace, crossRoleIncomingTrace,
      crossRoleSourceTrace, crossRoleMomentumTrace,
      crossRoleChiralSwap, coupledThetaSourceStateRoleFiber,
      CoupledThetaSourceState.diagonal] at hcoordinate
    have hfour : (4 : ℂ) * visible = 0 := by
      linear_combination -hcoordinate
    exact (mul_eq_zero.mp hfour).resolve_left (by norm_num)
  · intro hzero
    subst visible
    apply PiLp.ext
    intro channel
    fin_cases channel <;>
      simp [crossRoleOutgoingTrace, crossRoleIncomingTrace,
        crossRoleSourceTrace, crossRoleMomentumTrace,
        crossRoleChiralSwap, coupledThetaSourceStateRoleFiber,
        CoupledThetaSourceState.diagonal]

/-! ## Canonical theta-state test -/

/-- At a centered Xi zero the bilateral theta state is closed, but at some
cut its common visible mode is nonzero.  The primitive channel-swap
scattering condition therefore rejects that canonical closed state.  This
separates the successful cross-role Green port from the still-missing
arithmetic boundary colligation. -/
theorem exists_canonicalThetaState_not_mem_chiralSwap
    (alpha : ℂ) (hzero : centeredXiEEP alpha = 0) :
    ∃ x : ℝ,
      IsClosedCAPSeamState
          (bilateralThetaSourceCoefficientState alpha x) ∧
      bilateralThetaSourceCoefficientState alpha x ∉
        crossRoleChiralSwapDomain := by
  have hmode : centeredThetaMode alpha ≠ 0 :=
    centeredThetaMode_ne_zero alpha
  have hexists : ∃ x : ℝ, centeredThetaMode alpha x ≠ 0 := by
    by_contra hnone
    push Not at hnone
    apply hmode
    funext x
    exact hnone x
  obtain ⟨x, hx⟩ := hexists
  have hclosed :
      IsClosedCAPSeamState
        (bilateralThetaSourceCoefficientState alpha x) :=
    bilateralThetaSourceCoefficientState_isClosed_of_centeredXi
      alpha x hzero
  refine ⟨x, hclosed, ?_⟩
  intro hmem
  have hglue :
      centeredThetaMode alpha x = centeredThetaUpperMode alpha x := by
    exact hclosed 0
  have hscattering :=
    (mem_crossRoleChiralSwapDomain_iff
      (bilateralThetaSourceCoefficientState alpha x)).mp hmem
  have hcoordinate := congrArg
    (fun state : ContinuousThetaCAPScalarFiber =>
      WithLp.ofLp state (0 : Fin 2)) hscattering
  simp [crossRoleOutgoingTrace, crossRoleIncomingTrace,
    crossRoleSourceTrace, crossRoleMomentumTrace,
    crossRoleChiralSwap, bilateralThetaSourceCoefficientState,
    lowerCoupledThetaSourceState, upperCoupledThetaSourceState,
    coupledThetaSourceStateRoleFiber, CoupledThetaSourceState.diagonal,
    hglue] at hcoordinate
  have hfour : (4 : ℂ) * centeredThetaUpperMode alpha x = 0 := by
    linear_combination -hcoordinate
  have hupper : centeredThetaUpperMode alpha x = 0 :=
    (mul_eq_zero.mp hfour).resolve_left (by norm_num)
  have hvisible : centeredThetaMode alpha x = 0 := hglue.trans hupper
  exact hx hvisible

end

end NativeContinuousThetaCrossRoleBoundaryPort
end AnalyticEEP
end HatHull
end EEPRH
