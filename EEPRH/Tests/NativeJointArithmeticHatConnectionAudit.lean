import EEPRH.AnalyticEEP.NativeJointArithmeticHatConnection

/-!
# Audit: joint arithmetic--Hat conditional connection

This audit checks the finite execution boundary without introducing a zero
location, passivity, critical-line, or RH assumption.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeJointArithmeticHatConnectionAudit

open NativeCriticalStripDependency
open NativeEulerCAPAuthenticatedInterRoleCandidate
open NativeEulerCAPInterRoleJunction
open NativeJointArithmeticHatConnection

example : ‖jointArithmeticHatConditionalConnection‖ ≤ 1 :=
  jointArithmeticHatConditionalConnection_norm_le_one

example (parent : MetaTile) :
    (∑ occurrence : NativeEulerCAPOccurrencePorts.CAPOccurrence,
      occurrenceCoupling occurrence parent) = 1 :=
  sum_occurrenceCoupling_parent parent

example (cutoff : ℕ) (point : SpectralPoint) (level : ℤ) :
    arithmeticHatCoarseState cutoff point level =
      NativeEulerCAPSameCurrentPositiveGreen.authenticatedThetaCAPRouterVisibleState
        cutoff point level :=
  arithmeticHatCoarseState_eq_existingVisible cutoff point level

example
    {cutoff depth : ℕ} {point : SpectralPoint}
    (hparent : finiteEulerAuthenticatedParentState cutoff point depth ≠ 0)
    (hzero : junctionBoundarySource cutoff
      (NativeEulerCAPAugmentedColligationBoundary.spectralPointComplex point) = 0) :
    JointArithmeticHatCrossRoleCompatibility cutoff point depth ↔
      point.1 = (1 / 2 : ℝ) :=
  jointArithmeticHatCrossRoleCompatibility_iff_centered hparent hzero

#print axioms jointArithmeticHatConditionalConnection_norm_le_one
#print axioms jointArithmeticHatCrossRoleCompatibility_iff_centered

end NativeJointArithmeticHatConnectionAudit
end AnalyticEEP
end HatHull
end EEPRH
