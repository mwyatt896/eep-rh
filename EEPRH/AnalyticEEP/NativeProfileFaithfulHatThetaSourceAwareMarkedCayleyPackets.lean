import EEPRH.AnalyticEEP.NativeProfileFaithfulHatThetaSourceAwareMarkedSynthesis

/-!
# Finite coherent Cayley packets on the authenticated Hat scale orbit

The source-aware local colligation is lossless, but a source placed at only
one collar is not a scale mode.  This file constructs the correct finite
replacement: a coherent current occupying a consecutive segment of the
genuine marked Hat orbit.

The coefficients are propagated by the fixed local colligation and a scalar
unit-circle phase.  The full hierarchy unitary then satisfies the desired
eigenphase equation at every interior collar.  Its residual consists of
exactly two endpoint terms.  This is a symbolic finite identity; it uses no
Xi zero, spectral-admission predicate, or RH premise.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeProfileFaithfulHatThetaSourceAwareMarkedCayleyPackets

open scoped Classical lp BigOperators

open NativeProfileFaithfulHatThetaScaleMemoryUnitary
open NativeProfileFaithfulHatThetaSourceAwareScaleUnitary
open NativeProfileFaithfulHatThetaSourceAwareMarkedSynthesis

noncomputable section

/-- Coherent local coefficient along the marked scale ray.  The next collar
is obtained by applying the primitive local Hat colligation and multiplying
by the requested transfer phase. -/
def sourceAwareCayleyCoefficient
    (phase : ℂ) (base : SourceAwareLocalCarrier) :
    ℕ → SourceAwareLocalCarrier
  | 0 => base
  | depth + 1 =>
      phase • thetaProfileScaleMemoryUnitary 0
        (sourceAwareCayleyCoefficient phase base depth)

@[simp]
theorem sourceAwareCayleyCoefficient_zero
    (phase : ℂ) (base : SourceAwareLocalCarrier) :
    sourceAwareCayleyCoefficient phase base 0 = base :=
  rfl

@[simp]
theorem sourceAwareCayleyCoefficient_succ
    (phase : ℂ) (base : SourceAwareLocalCarrier) (depth : ℕ) :
    sourceAwareCayleyCoefficient phase base (depth + 1) =
      phase • thetaProfileScaleMemoryUnitary 0
        (sourceAwareCayleyCoefficient phase base depth) :=
  rfl

/-- The recurrence is oriented so that one full hierarchy step sends the
next coefficient to `phase` times the preceding coefficient. -/
theorem thetaProfileScaleMemoryUnitary_cayleyCoefficient_succ
    (phase : ℂ) (base : SourceAwareLocalCarrier) (depth : ℕ) :
    thetaProfileScaleMemoryUnitary 0
        (sourceAwareCayleyCoefficient phase base (depth + 1)) =
      phase • sourceAwareCayleyCoefficient phase base depth := by
  rw [sourceAwareCayleyCoefficient_succ, map_smul,
    thetaProfileScaleMemoryUnitary_sq]

/-- Unit-modulus transfer phases preserve the complete local-port norm at
every marked scale. -/
theorem norm_sourceAwareCayleyCoefficient
    (phase : ℂ) (base : SourceAwareLocalCarrier)
    (hphase : ‖phase‖ = 1) (depth : ℕ) :
    ‖sourceAwareCayleyCoefficient phase base depth‖ = ‖base‖ := by
  induction depth with
  | zero => rfl
  | succ depth ih =>
      rw [sourceAwareCayleyCoefficient_succ, norm_smul,
        (thetaProfileScaleMemoryUnitary 0).norm_map, ih, hphase,
        one_mul]

/-- Finite coherent current on the first `length` authenticated marked Hat
scales.  `length = 0` is the empty current. -/
def sourceAwareMarkedCayleyPacket
    (phase : ℂ) (base : SourceAwareLocalCarrier) :
    ℕ → ThetaSourceAwareTwoSidedScaleHilbert
  | 0 => 0
  | length + 1 =>
      sourceAwareMarkedCayleyPacket phase base length +
        sourceAwareMarkedScaleInsertion (length : ℤ)
          (sourceAwareCayleyCoefficient phase base length)

@[simp]
theorem sourceAwareMarkedCayleyPacket_zero
    (phase : ℂ) (base : SourceAwareLocalCarrier) :
    sourceAwareMarkedCayleyPacket phase base 0 = 0 :=
  rfl

@[simp]
theorem sourceAwareMarkedCayleyPacket_succ
    (phase : ℂ) (base : SourceAwareLocalCarrier) (length : ℕ) :
    sourceAwareMarkedCayleyPacket phase base (length + 1) =
      sourceAwareMarkedCayleyPacket phase base length +
        sourceAwareMarkedScaleInsertion (length : ℤ)
          (sourceAwareCayleyCoefficient phase base length) :=
  rfl

set_option maxHeartbeats 800000 in
/-- Exact finite transfer identity.  Every interior Hat collar cancels.  The
only failure of the eigenphase equation is the incoming left endpoint and
the outgoing right endpoint.

This is the discrete scale analogue of integration by parts: the bulk is
lossless, and only the two boundary collars remain. -/
theorem thetaSourceAwareScaleUnitary_packet_residual
    (phase : ℂ) (base : SourceAwareLocalCarrier) (length : ℕ) :
    thetaSourceAwareScaleUnitary
        (sourceAwareMarkedCayleyPacket phase base (length + 1)) -
        phase • sourceAwareMarkedCayleyPacket phase base (length + 1) =
      sourceAwareMarkedScaleInsertion (-1)
          (thetaProfileScaleMemoryUnitary 0 base) -
        phase • sourceAwareMarkedScaleInsertion (length : ℤ)
          (sourceAwareCayleyCoefficient phase base length) := by
  induction length with
  | zero =>
      have hroute :=
        thetaSourceAwareScaleUnitary_markedScaleInsertion 0 base
      have htranslated := congrArg
        (fun state : ThetaSourceAwareTwoSidedScaleHilbert =>
          state - phase • sourceAwareMarkedScaleInsertion 0 base)
        hroute
      simpa using htranslated
  | succ length ih =>
      have hscale : ((length + 1 : ℕ) : ℤ) - 1 = (length : ℤ) := by
        omega
      calc
        thetaSourceAwareScaleUnitary
              (sourceAwareMarkedCayleyPacket phase base (length + 1) +
                sourceAwareMarkedScaleInsertion ((length + 1 : ℕ) : ℤ)
                  (sourceAwareCayleyCoefficient phase base (length + 1))) -
            phase •
              (sourceAwareMarkedCayleyPacket phase base (length + 1) +
                sourceAwareMarkedScaleInsertion ((length + 1 : ℕ) : ℤ)
                  (sourceAwareCayleyCoefficient phase base (length + 1))) =
          (thetaSourceAwareScaleUnitary
                (sourceAwareMarkedCayleyPacket phase base (length + 1)) -
              phase •
                sourceAwareMarkedCayleyPacket phase base (length + 1)) +
            (thetaSourceAwareScaleUnitary
                (sourceAwareMarkedScaleInsertion ((length + 1 : ℕ) : ℤ)
                  (sourceAwareCayleyCoefficient phase base (length + 1))) -
              phase •
                sourceAwareMarkedScaleInsertion ((length + 1 : ℕ) : ℤ)
                  (sourceAwareCayleyCoefficient phase base (length + 1))) := by
                    rw [map_add, smul_add]
                    abel
        _ =
          (sourceAwareMarkedScaleInsertion (-1)
                (thetaProfileScaleMemoryUnitary 0 base) -
              phase • sourceAwareMarkedScaleInsertion (length : ℤ)
                (sourceAwareCayleyCoefficient phase base length)) +
            (sourceAwareMarkedScaleInsertion (length : ℤ)
                (thetaProfileScaleMemoryUnitary 0
                  (sourceAwareCayleyCoefficient phase base (length + 1))) -
              phase •
                sourceAwareMarkedScaleInsertion ((length + 1 : ℕ) : ℤ)
                  (sourceAwareCayleyCoefficient phase base (length + 1))) := by
                    rw [ih,
                      thetaSourceAwareScaleUnitary_markedScaleInsertion,
                      hscale]
        _ = sourceAwareMarkedScaleInsertion (-1)
                (thetaProfileScaleMemoryUnitary 0 base) -
              phase • sourceAwareMarkedScaleInsertion ((length + 1 : ℕ) : ℤ)
                (sourceAwareCayleyCoefficient phase base (length + 1)) := by
                    rw [
                      thetaProfileScaleMemoryUnitary_cayleyCoefficient_succ,
                      map_smul]
                    abel

/-- The exact inverse-Cayley residual is likewise confined to the two
endpoint collars. -/
theorem sourceAwareCayleyEigenEquation_packet_residual
    (alpha phase : ℂ) (base : SourceAwareLocalCarrier) (length : ℕ)
    (hphase :
      (alpha + Complex.I) * phase = alpha - Complex.I) :
    (alpha + Complex.I) • thetaSourceAwareScaleUnitary
        (sourceAwareMarkedCayleyPacket phase base (length + 1)) -
        (alpha - Complex.I) •
          sourceAwareMarkedCayleyPacket phase base (length + 1) =
      (alpha + Complex.I) •
        (sourceAwareMarkedScaleInsertion (-1)
            (thetaProfileScaleMemoryUnitary 0 base) -
          phase • sourceAwareMarkedScaleInsertion (length : ℤ)
            (sourceAwareCayleyCoefficient phase base length)) := by
  have hresidual :=
    thetaSourceAwareScaleUnitary_packet_residual
      phase base length
  calc
    (alpha + Complex.I) • thetaSourceAwareScaleUnitary
          (sourceAwareMarkedCayleyPacket phase base (length + 1)) -
        (alpha - Complex.I) •
          sourceAwareMarkedCayleyPacket phase base (length + 1) =
      (alpha + Complex.I) •
        (thetaSourceAwareScaleUnitary
            (sourceAwareMarkedCayleyPacket phase base (length + 1)) -
          phase • sourceAwareMarkedCayleyPacket phase base
            (length + 1)) := by
              rw [smul_sub, smul_smul, hphase]
    _ = (alpha + Complex.I) •
        (sourceAwareMarkedScaleInsertion (-1)
            (thetaProfileScaleMemoryUnitary 0 base) -
          phase • sourceAwareMarkedScaleInsertion (length : ℤ)
            (sourceAwareCayleyCoefficient phase base length)) := by
              rw [hresidual]

/-! ## The canonical inverse-Cayley phase -/

/-- The scalar eigenphase associated with the centered spectral parameter.
It is a readout of the fixed transfer relation, not the transported state. -/
def sourceAwareCayleyPhase (alpha : ℂ) : ℂ :=
  (alpha - Complex.I) / (alpha + Complex.I)

/-- Division-free Cayley identity away from the single projective pole. -/
theorem sourceAwareCayleyPhase_identity_of_ne
    {alpha : ℂ} (halpha : alpha + Complex.I ≠ 0) :
    (alpha + Complex.I) * sourceAwareCayleyPhase alpha =
      alpha - Complex.I := by
  unfold sourceAwareCayleyPhase
  exact mul_div_cancel₀ _ halpha

/-- A real centered parameter cannot hit the pole of the inverse-Cayley
coordinate. -/
theorem alpha_add_I_ne_zero_of_im_eq_zero
    {alpha : ℂ} (halpha : alpha.im = 0) :
    alpha + Complex.I ≠ 0 := by
  intro hzero
  have him := congrArg Complex.im hzero
  simp [halpha] at him

/-- The canonical phase satisfies the division-free scalar Cayley identity. -/
theorem sourceAwareCayleyPhase_identity
    {alpha : ℂ} (halpha : alpha.im = 0) :
    (alpha + Complex.I) * sourceAwareCayleyPhase alpha =
      alpha - Complex.I := by
  exact sourceAwareCayleyPhase_identity_of_ne
    (alpha_add_I_ne_zero_of_im_eq_zero halpha)

/-- The inverse-Cayley coordinate of a real parameter lies on the unit
circle. -/
theorem norm_sourceAwareCayleyPhase
    {alpha : ℂ} (halpha : alpha.im = 0) :
    ‖sourceAwareCayleyPhase alpha‖ = 1 := by
  have hnorm : ‖alpha - Complex.I‖ = ‖alpha + Complex.I‖ := by
    apply
      (sq_eq_sq₀
        (norm_nonneg (alpha - Complex.I))
        (norm_nonneg (alpha + Complex.I))).mp
    rw [← Complex.normSq_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq]
    simp [Complex.normSq, halpha]
  rw [sourceAwareCayleyPhase, norm_div, hnorm]
  exact div_self
    (norm_ne_zero_iff.mpr
      (alpha_add_I_ne_zero_of_im_eq_zero halpha))

/-- Canonical Cayley packets preserve the complete local norm at every
collar whenever the centered parameter is real. -/
theorem norm_sourceAwareCayleyCoefficient_canonical
    {alpha : ℂ} (halpha : alpha.im = 0)
    (base : SourceAwareLocalCarrier) (depth : ℕ) :
    ‖sourceAwareCayleyCoefficient
        (sourceAwareCayleyPhase alpha) base depth‖ = ‖base‖ :=
  norm_sourceAwareCayleyCoefficient
    (sourceAwareCayleyPhase alpha) base
    (norm_sourceAwareCayleyPhase halpha) depth

/-- For a real centered parameter, the canonical finite packet obeys the
full multichannel inverse-Cayley equation at every interior marked collar;
the displayed residual is exactly its two boundary collars. -/
theorem canonical_sourceAwareCayley_packet_residual
    {alpha : ℂ} (halpha : alpha.im = 0)
    (base : SourceAwareLocalCarrier) (length : ℕ) :
    (alpha + Complex.I) • thetaSourceAwareScaleUnitary
        (sourceAwareMarkedCayleyPacket
          (sourceAwareCayleyPhase alpha) base (length + 1)) -
        (alpha - Complex.I) •
          sourceAwareMarkedCayleyPacket
            (sourceAwareCayleyPhase alpha) base (length + 1) =
      (alpha + Complex.I) •
        (sourceAwareMarkedScaleInsertion (-1)
            (thetaProfileScaleMemoryUnitary 0 base) -
          sourceAwareCayleyPhase alpha •
            sourceAwareMarkedScaleInsertion (length : ℤ)
              (sourceAwareCayleyCoefficient
                (sourceAwareCayleyPhase alpha) base length)) :=
  sourceAwareCayleyEigenEquation_packet_residual
    alpha (sourceAwareCayleyPhase alpha) base length
    (sourceAwareCayleyPhase_identity halpha)

end

end NativeProfileFaithfulHatThetaSourceAwareMarkedCayleyPackets
end AnalyticEEP
end HatHull
end EEPRH
