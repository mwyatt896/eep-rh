import EEPRH.AnalyticEEP.NativeInfinitePoissonRenormalization

/-!
# The native infinite Fourier carrier boundary

The finite cyclic native Fourier transform exchanges a delta scale kernel
with a nonzero constant scale kernel.  This rule cannot survive unchanged on
the same nonperiodic `ℓ²` carrier over the injective integral Hat hierarchy
orbit.

The reason is exact and independent of any proposed Fourier formula.  Every
state in `TwoSidedScaleHilbert` has square-summable coefficients.  Restricting
those coefficients along the injective marked orbit

`scale ↦ markedScaleHierarchy scale`

preserves summability.  Consequently the squared coefficient norms tend to
zero along the cofinite filter on `ℤ`.  In particular, no state in this
carrier can have one fixed nonzero amplitude at every marked hierarchy.

It follows that no function—hence no bounded linear or unitary operator—from
the native scale Hilbert carrier to itself can send even one delta basis state
to a nonzero constant-amplitude state along the full integral scale orbit.
Thus the infinite Fourier dual cannot be represented by the same `ℓ²(ℤ)`-type
carrier through the finite cyclic delta-to-constant rule.  A genuine infinite
Fourier bridge must instead use a different dual carrier, a distributional
completion, or a weighted transform whose output amplitudes decay.

No complex carrier, Gamma, zeta, Xi, RH statement, extra postulate, or desired
functional equation is imported or assumed.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeInfiniteFourierCarrierBoundary

open scoped Classical lp
open Filter

noncomputable section

/-! ## Square summability along the marked Hat scale orbit -/

/--
Every native scale-Hilbert state remains square-summable after restriction to
the injective integral orbit of marked legal Hat hierarchies.
-/
theorem summable_markedScale_norm_sq
    (state : TwoSidedScaleHilbert) :
    Summable
      (fun scale : ℤ =>
        ‖state (markedScaleHierarchy scale)‖ ^
          (2 : ENNReal).toReal) :=
  ((memℓp_gen_iff (p := 2) (by norm_num)).1
      state.property).comp_injective
    markedScaleHierarchy_injective

/--
Squared coefficient norms of every native `ℓ²` state vanish along the
cofinite filter on the integral marked Hat orbit.
-/
theorem tendsto_markedScale_norm_sq_cofinite_zero
    (state : TwoSidedScaleHilbert) :
    Tendsto
      (fun scale : ℤ =>
        ‖state (markedScaleHierarchy scale)‖ ^
          (2 : ENNReal).toReal)
      cofinite
      (nhds 0) :=
  (summable_markedScale_norm_sq state).tendsto_cofinite_zero

/-! ## Nonzero constant amplitudes cannot live in the same carrier -/

/--
No state in the native scale Hilbert carrier has one fixed nonzero
coefficient at every marked integral hierarchy scale.
-/
theorem no_nonzero_constant_markedScale_state
    (state : TwoSidedScaleHilbert)
    (amplitude : Hat.RealEnergySector)
    (hamplitude : amplitude ≠ 0) :
    ¬ ∀ scale : ℤ,
      state (markedScaleHierarchy scale) = amplitude := by
  intro hconstant
  have hsummable :
      Summable
        (fun _scale : ℤ =>
          ‖amplitude‖ ^ (2 : ENNReal).toReal) := by
    simpa [hconstant] using
      summable_markedScale_norm_sq state
  have hpositive :
      0 < ‖amplitude‖ ^ (2 : ENNReal).toReal :=
    Real.rpow_pos_of_pos
      (norm_pos_iff.mpr hamplitude) _
  have hfinite :
      (Set.univ : Set ℤ).Finite :=
    Set.Finite.of_summable_const
      hpositive hsummable
  exact Set.infinite_univ.not_finite hfinite

/--
The fixed native Hat coefficient used by the marked delta basis is nonzero.
-/
theorem selfDualKernelCoefficient_ne_zero :
    selfDualKernelCoefficient ≠ 0 := by
  intro hzero
  have hcoeff :=
    congrArg
      (fun state : Hat.RealEnergySector =>
        state.coeff.re)
      hzero
  norm_num [selfDualKernelCoefficient] at hcoeff

/--
There is no constant-amplitude state on the marked orbit with the same
nonzero amplitude carried by each native marked delta basis vector.
-/
theorem no_selfDualCoefficient_constant_markedScale_state :
    ¬ ∃ state : TwoSidedScaleHilbert,
      ∀ scale : ℤ,
        state (markedScaleHierarchy scale) =
          selfDualKernelCoefficient := by
  rintro ⟨state, hstate⟩
  exact
    no_nonzero_constant_markedScale_state
      state
      selfDualKernelCoefficient
      selfDualKernelCoefficient_ne_zero
      hstate

/-! ## The same-carrier infinite delta-to-constant rule is impossible -/

/--
No map from the native scale Hilbert carrier to itself can send every marked
delta basis state to a fixed nonzero constant-amplitude state on the full
integral marked orbit.

The conclusion applies a fortiori to bounded linear, isometric, or unitary
operators: the obstruction lies in the codomain carrier itself, before any
operator laws are considered.
-/
theorem no_sameCarrier_infinite_delta_to_constant
    (fourier : TwoSidedScaleHilbert → TwoSidedScaleHilbert)
    (amplitude : Hat.RealEnergySector)
    (hamplitude : amplitude ≠ 0) :
    ¬ ∀ center scale : ℤ,
      fourier (markedScaleBasis center)
          (markedScaleHierarchy scale) =
        amplitude := by
  intro hfourier
  exact
    no_nonzero_constant_markedScale_state
      (fourier (markedScaleBasis 0))
      amplitude
      hamplitude
      (hfourier 0)

/--
Specialization of the same-carrier obstruction to the canonical nonzero
coefficient used by the native marked basis.
-/
theorem no_sameCarrier_infinite_delta_to_selfDualConstant
    (fourier : TwoSidedScaleHilbert → TwoSidedScaleHilbert) :
    ¬ ∀ center scale : ℤ,
      fourier (markedScaleBasis center)
          (markedScaleHierarchy scale) =
        selfDualKernelCoefficient :=
  no_sameCarrier_infinite_delta_to_constant
    fourier
    selfDualKernelCoefficient
    selfDualKernelCoefficient_ne_zero

/--
Even the image of one marked delta cannot be a nonzero constant-amplitude
state on the full marked orbit.
-/
theorem no_sameCarrier_single_delta_to_constant
    (fourier : TwoSidedScaleHilbert → TwoSidedScaleHilbert)
    (center : ℤ)
    (amplitude : Hat.RealEnergySector)
    (hamplitude : amplitude ≠ 0) :
    ¬ ∀ scale : ℤ,
      fourier (markedScaleBasis center)
          (markedScaleHierarchy scale) =
        amplitude :=
  no_nonzero_constant_markedScale_state
    (fourier (markedScaleBasis center))
    amplitude
    hamplitude

end

end NativeInfiniteFourierCarrierBoundary
end AnalyticEEP
end HatHull
end EEPRH
