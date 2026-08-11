import EEPRH.AnalyticEEP.NativeEulerCAPPrimitiveBalancedGreenRouting
import EEPRH.AnalyticEEP.NativeFixedPositivePrimitiveEulerCAPCarrier

/-!
# The exact scale-collar Green factorization

The primitive Fold boundary and the parameter-weighted hierarchy transport
were previously represented by one boundary-only occurrence current.  The
closed-boundary calculation in
`NativeEulerCAPPrimitiveBalancedGreenRouting` shows why that is insufficient:
after the Fold boundary closes, the unmatched term is exactly

`(1 - m_s^2) * ‖psi‖^2`.

This file supplies the missing *signed interscale collar* without taking a
square root and without assuming a half-plane condition.  For an arbitrary
real multiplier `m` and Hilbert state `x`, set

* visible current: `m x`;
* collar detail: `(1-m) x`;
* collar Green port: value `m x`, normal flux `(1-m) x`.

Polarization then gives the exact all-plane identity

`‖x‖² - ‖m x‖² = ‖(1-m)x‖² + 2⟪m x,(1-m)x⟫`.

This is the finite signed Green factorization that remains valid on both
sides of the center line.  At a closed Euler boundary, identifying the signed
scale-collar port with the closed exterior port would force the collar to
close; on a nonzero state that is equivalent to the centered exponent.  The
latter identification is kept as an explicit theorem boundary rather than
inserted into the constructor.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeEulerCAPScaleCollarGreenFactorization

open scoped RealInnerProductSpace
open NativeCriticalStripDependency
open NativeEulerCAPAugmentedSignedGreen
open NativeEulerCAPAuthenticatedInterRoleCandidate
open NativeEulerCAPAuthenticatedOccurrenceHilbert
open NativeEulerCAPAugmentedColligationBoundary
open NativeEulerCAPInterRoleJunction
open NativeEulerCAPPrimitiveBalancedGreenRouting
open NativeEulerCAPSourceFacingColligation
open NativeFixedPositivePrimitiveEulerCAPCarrier

noncomputable section

/-! ## The universal signed collar identity -/

/-- The part of a state visible after one scalar hierarchy transfer. -/
def scalarScaleCollarVisible
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (multiplier : ℝ) (state : H) : H :=
  multiplier • state

/-- The signed interscale collar current.  It is defined on the whole real
parameter line; it is not the square root of a positive norm deficit. -/
def scalarScaleCollarDetail
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (multiplier : ℝ) (state : H) : H :=
  (1 - multiplier) • state

/-- The oriented scale-collar Green port. -/
def scalarScaleCollarPort
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (multiplier : ℝ) (state : H) : SignedBoundaryPort H where
  value := scalarScaleCollarVisible multiplier state
  normalFlux := scalarScaleCollarDetail multiplier state

/-- Exact signed flux carried by the scale collar. -/
theorem signedGreenFlux_scalarScaleCollarPort
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (multiplier : ℝ) (state : H) :
    signedGreenFlux (scalarScaleCollarPort multiplier state) =
      2 * multiplier * (1 - multiplier) * ‖state‖ ^ 2 := by
  simp [signedGreenFlux, scalarScaleCollarPort,
    scalarScaleCollarVisible, scalarScaleCollarDetail,
    real_inner_smul_left, real_inner_smul_right]
  ring

/-- The all-plane one-cell Green identity.  No sign, zero, or critical-line
premise occurs. -/
theorem scalarScaleCollarGreenIdentity
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (multiplier : ℝ) (state : H) :
    ‖state‖ ^ 2 -
        ‖scalarScaleCollarVisible multiplier state‖ ^ 2 =
      ‖scalarScaleCollarDetail multiplier state‖ ^ 2 +
        signedGreenFlux (scalarScaleCollarPort multiplier state) := by
  rw [scalarScaleCollarVisible, scalarScaleCollarDetail,
    norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    mul_pow, mul_pow, sq_abs, sq_abs,
    signedGreenFlux_scalarScaleCollarPort]
  ring

/-- The collar normal flux vanishes exactly when either the multiplier is one
or the transported state is zero. -/
theorem scalarScaleCollarDetail_eq_zero_iff
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (multiplier : ℝ) (state : H) :
    scalarScaleCollarDetail multiplier state = 0 ↔
      multiplier = 1 ∨ state = 0 := by
  rw [scalarScaleCollarDetail, smul_eq_zero]
  constructor
  · intro h
    rcases h with h | h
    · left
      linarith
    · exact Or.inr h
  · rintro (h | h)
    · left
      linarith
    · exact Or.inr h

/-- On a nonzero state, closing the interscale collar is exactly the unit
multiplier condition. -/
theorem scalarScaleCollarDetail_eq_zero_iff_multiplier_one
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (multiplier : ℝ) {state : H} (hstate : state ≠ 0) :
    scalarScaleCollarDetail multiplier state = 0 ↔ multiplier = 1 := by
  rw [scalarScaleCollarDetail_eq_zero_iff]
  simp [hstate]

/-! ## The finite authenticated Euler specialization -/

/-- The interscale collar on the authenticated five-role Euler parent. -/
def finiteEulerAuthenticatedScaleCollarDetail
    (cutoff : ℕ) (point : SpectralPoint) (depth : ℕ) :
    AuthenticatedEulerParentHilbert :=
  scalarScaleCollarDetail (hierarchyMultiplier point)
    (finiteEulerAuthenticatedParentState cutoff point depth)

/-- The associated authenticated scale-collar Green port. -/
def finiteEulerAuthenticatedScaleCollarPort
    (cutoff : ℕ) (point : SpectralPoint) (depth : ℕ) :
    SignedBoundaryPort AuthenticatedEulerParentHilbert :=
  scalarScaleCollarPort (hierarchyMultiplier point)
    (finiteEulerAuthenticatedParentState cutoff point depth)

/-- Its value is exactly the already-constructed weighted visible parent. -/
@[simp]
theorem finiteEulerAuthenticatedScaleCollarPort_value
    (cutoff : ℕ) (point : SpectralPoint) (depth : ℕ) :
    (finiteEulerAuthenticatedScaleCollarPort cutoff point depth).value =
      primitiveBalancedGreenVisible cutoff point depth := by
  rfl

/-- Exact authenticated one-cell signed Green law at every parameter. -/
theorem finiteEulerAuthenticatedScaleCollarGreenIdentity
    (cutoff : ℕ) (point : SpectralPoint) (depth : ℕ) :
    ‖finiteEulerAuthenticatedParentState cutoff point depth‖ ^ 2 -
        ‖primitiveBalancedGreenVisible cutoff point depth‖ ^ 2 =
      ‖finiteEulerAuthenticatedScaleCollarDetail
          cutoff point depth‖ ^ 2 +
        signedGreenFlux
          (finiteEulerAuthenticatedScaleCollarPort
            cutoff point depth) := by
  exact scalarScaleCollarGreenIdentity
    (hierarchyMultiplier point)
    (finiteEulerAuthenticatedParentState cutoff point depth)

/-- The exact missing coefficient from the boundary-only route is completely
accounted for by the interscale collar detail plus its signed flux. -/
theorem primitiveBalancedGreenMismatch_eq_scaleCollarLedger
    {cutoff depth : ℕ} {point : SpectralPoint}
    (hzero : junctionBoundarySource cutoff
      (spectralPointComplex point) = 0) :
    primitiveBalancedGreenMismatch cutoff point depth =
      ‖finiteEulerAuthenticatedScaleCollarDetail
          cutoff point depth‖ ^ 2 +
        signedGreenFlux
          (finiteEulerAuthenticatedScaleCollarPort
            cutoff point depth) := by
  rw [primitiveBalancedGreenMismatch_of_boundary_zero hzero]
  unfold finiteEulerAuthenticatedScaleCollarDetail
    finiteEulerAuthenticatedScaleCollarPort
    scalarScaleCollarDetail
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    signedGreenFlux_scalarScaleCollarPort]
  ring

/-- If a closed exterior Euler boundary also closes the independently
constructed scale collar, a nonzero authenticated parent is centered.  This
is the exact gluing theorem still required of an arithmetic CAP routing law. -/
theorem centered_of_closedEuler_and_closedScaleCollar
    {cutoff depth : ℕ} {point : SpectralPoint}
    (hparent : finiteEulerAuthenticatedParentState
      cutoff point depth ≠ 0)
    (_hEuler : junctionBoundarySource cutoff
      (spectralPointComplex point) = 0)
    (hcollar : finiteEulerAuthenticatedScaleCollarDetail
      cutoff point depth = 0) :
    point.1 = (1 / 2 : ℝ) := by
  have hmultiplier : hierarchyMultiplier point = 1 :=
    (scalarScaleCollarDetail_eq_zero_iff_multiplier_one
      (hierarchyMultiplier point) hparent).mp hcollar
  exact
    (NativeEulerMellinCrossCarrierFactorization.hierarchyMultiplier_eq_one_iff_centered
      point).mp hmultiplier

/-- Conversely the center line closes the scale collar for every parent. -/
theorem finiteEulerAuthenticatedScaleCollarDetail_eq_zero_of_centered
    {cutoff depth : ℕ} {point : SpectralPoint}
    (hcenter : point.1 = (1 / 2 : ℝ)) :
    finiteEulerAuthenticatedScaleCollarDetail
      cutoff point depth = 0 := by
  unfold finiteEulerAuthenticatedScaleCollarDetail
  have hmultiplier : hierarchyMultiplier point = 1 :=
    (NativeEulerMellinCrossCarrierFactorization.hierarchyMultiplier_eq_one_iff_centered
      point).2 hcenter
  rw [hmultiplier]
  simp [scalarScaleCollarDetail]

/-- For a nonzero authenticated parent, scale-collar closure is *equivalent*
to the center line.  This packages the exact logical boundary exposed by the
primitive signed Green construction. -/
theorem finiteEulerAuthenticatedScaleCollarDetail_eq_zero_iff_centered
    {cutoff depth : ℕ} {point : SpectralPoint}
    (hparent : finiteEulerAuthenticatedParentState
      cutoff point depth ≠ 0) :
    finiteEulerAuthenticatedScaleCollarDetail
        cutoff point depth = 0 ↔
      point.1 = (1 / 2 : ℝ) := by
  unfold finiteEulerAuthenticatedScaleCollarDetail
  rw [scalarScaleCollarDetail_eq_zero_iff_multiplier_one
    (hierarchyMultiplier point) hparent]
  exact
    NativeEulerMellinCrossCarrierFactorization.hierarchyMultiplier_eq_one_iff_centered
      point

/-! ## Refinement, telescoping, and completion in one fixed carrier -/

/--
The scale-collar detail of the primitive five-role Euler/CAP current after
transport into the already-constructed fixed positive carrier.

The multiplier depends on the spectral parameter, but the current itself is
the same completed current at every hierarchy depth.
-/
def fixedPrimitiveScaleCollarDetail
    (cutoff : ℕ) (point : SpectralPoint) (depth : ℕ) :
    FixedPositiveCAPHilbert :=
  scalarScaleCollarDetail (hierarchyMultiplier point)
    (fixedPrimitiveEulerCAPCurrentAt cutoff
      (spectralPointComplex point) depth)

/-- The corresponding signed scale-collar Green port. -/
def fixedPrimitiveScaleCollarPort
    (cutoff : ℕ) (point : SpectralPoint) (depth : ℕ) :
    SignedBoundaryPort FixedPositiveCAPHilbert :=
  scalarScaleCollarPort (hierarchyMultiplier point)
    (fixedPrimitiveEulerCAPCurrentAt cutoff
      (spectralPointComplex point) depth)

/-- The all-plane signed Green identity holds on every finite CAP collar. -/
theorem fixedPrimitiveScaleCollarGreenIdentity
    (cutoff : ℕ) (point : SpectralPoint) (depth : ℕ) :
    ‖fixedPrimitiveEulerCAPCurrentAt cutoff
        (spectralPointComplex point) depth‖ ^ 2 -
        ‖scalarScaleCollarVisible (hierarchyMultiplier point)
          (fixedPrimitiveEulerCAPCurrentAt cutoff
            (spectralPointComplex point) depth)‖ ^ 2 =
      ‖fixedPrimitiveScaleCollarDetail cutoff point depth‖ ^ 2 +
        signedGreenFlux
          (fixedPrimitiveScaleCollarPort cutoff point depth) := by
  exact scalarScaleCollarGreenIdentity
    (hierarchyMultiplier point)
    (fixedPrimitiveEulerCAPCurrentAt cutoff
      (spectralPointComplex point) depth)

/-- Refinement preserves the signed scale-collar detail exactly. -/
theorem fixedPrimitiveScaleCollarDetail_succ
    (cutoff : ℕ) (point : SpectralPoint) (depth : ℕ) :
    fixedPrimitiveScaleCollarDetail cutoff point (depth + 1) =
      fixedPrimitiveScaleCollarDetail cutoff point depth := by
  unfold fixedPrimitiveScaleCollarDetail
  rw [fixedPrimitiveEulerCAPCurrentAt_succ]

/-- Refinement preserves the whole signed scale-collar port exactly. -/
theorem fixedPrimitiveScaleCollarPort_succ
    (cutoff : ℕ) (point : SpectralPoint) (depth : ℕ) :
    fixedPrimitiveScaleCollarPort cutoff point (depth + 1) =
      fixedPrimitiveScaleCollarPort cutoff point depth := by
  unfold fixedPrimitiveScaleCollarPort
  rw [fixedPrimitiveEulerCAPCurrentAt_succ]

/-- The signed scale-collar flux is independent of hierarchy depth. -/
theorem fixedPrimitiveScaleCollarFlux_succ
    (cutoff : ℕ) (point : SpectralPoint) (depth : ℕ) :
    signedGreenFlux
        (fixedPrimitiveScaleCollarPort cutoff point (depth + 1)) =
      signedGreenFlux
        (fixedPrimitiveScaleCollarPort cutoff point depth) := by
  rw [fixedPrimitiveScaleCollarPort_succ]

/-- The positive scale-collar detail energy is independent of depth. -/
theorem fixedPrimitiveScaleCollarDetailEnergy_succ
    (cutoff : ℕ) (point : SpectralPoint) (depth : ℕ) :
    ‖fixedPrimitiveScaleCollarDetail cutoff point (depth + 1)‖ ^ 2 =
      ‖fixedPrimitiveScaleCollarDetail cutoff point depth‖ ^ 2 := by
  rw [fixedPrimitiveScaleCollarDetail_succ]

/-- One refinement annulus has zero *net* signed scale-collar flux. -/
def fixedPrimitiveScaleCollarCellNetFlux
    (cutoff : ℕ) (point : SpectralPoint) (depth : ℕ) : ℝ :=
  signedGreenFlux
      (fixedPrimitiveScaleCollarPort cutoff point (depth + 1)) -
    signedGreenFlux
      (fixedPrimitiveScaleCollarPort cutoff point depth)

@[simp]
theorem fixedPrimitiveScaleCollarCellNetFlux_eq_zero
    (cutoff : ℕ) (point : SpectralPoint) (depth : ℕ) :
    fixedPrimitiveScaleCollarCellNetFlux cutoff point depth = 0 := by
  unfold fixedPrimitiveScaleCollarCellNetFlux
  rw [fixedPrimitiveScaleCollarFlux_succ]
  ring

/-- Every finite hierarchy window telescopes exactly. -/
theorem fixedPrimitiveScaleCollarFiniteWindow_telescopes
    (cutoff : ℕ) (point : SpectralPoint) (window : ℕ) :
    ∑ depth ∈ Finset.range window,
      fixedPrimitiveScaleCollarCellNetFlux cutoff point depth = 0 := by
  simp

/--
The completed scale-collar theorem.  Detail, port, flux, and the one-cell
Green ledger are all represented by their depth-zero value throughout the
coherent inverse-limit hierarchy.
-/
theorem fixedPrimitiveScaleCollarCompletion_global
    (cutoff : ℕ) (point : SpectralPoint) :
    (∀ depth : ℕ,
      fixedPrimitiveScaleCollarDetail cutoff point depth =
        fixedPrimitiveScaleCollarDetail cutoff point 0) ∧
    (∀ depth : ℕ,
      fixedPrimitiveScaleCollarPort cutoff point depth =
        fixedPrimitiveScaleCollarPort cutoff point 0) ∧
    (∀ depth : ℕ,
      signedGreenFlux
          (fixedPrimitiveScaleCollarPort cutoff point depth) =
        signedGreenFlux
          (fixedPrimitiveScaleCollarPort cutoff point 0)) := by
  constructor
  · intro depth
    unfold fixedPrimitiveScaleCollarDetail
    rw [fixedPrimitiveEulerCAPCurrentAt_eq_zero]
  constructor
  · intro depth
    unfold fixedPrimitiveScaleCollarPort
    rw [fixedPrimitiveEulerCAPCurrentAt_eq_zero]
  · intro depth
    unfold fixedPrimitiveScaleCollarPort
    rw [fixedPrimitiveEulerCAPCurrentAt_eq_zero]

/-- The completed scale collar closes exactly at the center whenever the
completed five-role primitive current is nonzero. -/
theorem fixedPrimitiveScaleCollarDetail_eq_zero_iff_centered
    {cutoff depth : ℕ} {point : SpectralPoint}
    (hcurrent : fixedPrimitiveEulerCAPCurrentAt cutoff
      (spectralPointComplex point) depth ≠ 0) :
    fixedPrimitiveScaleCollarDetail cutoff point depth = 0 ↔
      point.1 = (1 / 2 : ℝ) := by
  unfold fixedPrimitiveScaleCollarDetail
  rw [scalarScaleCollarDetail_eq_zero_iff_multiplier_one
    (hierarchyMultiplier point) hcurrent]
  exact
    NativeEulerMellinCrossCarrierFactorization.hierarchyMultiplier_eq_one_iff_centered
      point

end

end NativeEulerCAPScaleCollarGreenFactorization
end AnalyticEEP
end HatHull
end EEPRH
