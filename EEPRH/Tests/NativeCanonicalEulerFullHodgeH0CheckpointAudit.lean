import EEPRH.AnalyticEEP.NativeCanonicalEulerNormalizedTileCarrier
import EEPRH.AnalyticEEP.NativeCanonicalEulerQECCPhysicalBacktrackGreen
import EEPRH.AnalyticEEP.NativeCanonicalEulerQECCPhysicalHierarchyGreenStokes
import EEPRH.AnalyticEEP.NativeCanonicalEulerQECCPhysicalThetaSourceBalance
import EEPRH.AnalyticEEP.NativeCanonicalEulerQECCPhysicalCorrectedThetaCompletion
import EEPRH.AnalyticEEP.NativeEulerCAPAnalyticCompletion

/-!
# H0 checkpoint for the full-Hodge Hat/CAP execution route

This is the executable dependency firewall for H0 of the approved H0--H7
plan.  It records only premise-free constructions on the corrected fused
carrier:

* normalized all-depth arithmetic provenance;
* the authenticated physical QECC/AP backtrack and its Green readout;
* finite positive hierarchy Green--Stokes;
* the exact same-current theta-source balance;
* bilateral analytic completion; and
* the proved centered theta--Xi comparison.

No admission, dominance, critical-line, zero-location, or RH premise is
imported or introduced by this checkpoint.
-/

namespace EEPRH.HatHull.AnalyticEEP

open NativeCanonicalEulerNormalizedTileCarrier
open NativeCanonicalEulerQECCPhysicalBacktrackGreen
open NativeCanonicalEulerQECCPhysicalHierarchyGreenStokes
open NativeCanonicalEulerQECCPhysicalThetaSourceBalance
open NativeCanonicalEulerQECCPhysicalCorrectedThetaCompletion
open NativeEulerCAPAnalyticCompletion

#check normalizedAllDepthCarrier
#check qecCPhysicalRoleScaleGreenCertificate
#check qecCPhysicalHierarchyGreenStokesCertificate
#check qecCPhysicalThetaSourceBalanceCertificate
#check qecCPhysicalCorrectedThetaCompletionCertificate
#check centeredThetaXiCAPComparison_proved

#print axioms normalizedAllDepthCarrier
#print axioms qecCPhysicalRoleScaleGreenCertificate
#print axioms qecCPhysicalHierarchyGreenStokesCertificate
#print axioms qecCPhysicalThetaSourceBalanceCertificate
#print axioms qecCPhysicalCorrectedThetaCompletionCertificate
#print axioms centeredThetaXiCAPComparison_proved

end EEPRH.HatHull.AnalyticEEP
