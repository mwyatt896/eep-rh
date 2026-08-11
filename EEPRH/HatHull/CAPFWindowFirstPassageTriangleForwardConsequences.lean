import EEPRH.HatHull.CAPFWindowFirstPassageTriangleForwardStreamingAudit
import EEPRH.HatHull.CAPFWindowTerminalCertificateConsequences

/-!
# Consequences of an exact forward triangle certificate

The finite forward table is only the final certificate-producing layer.  Its
all-depth mathematical content is supplied by the symbolic bad-coreachability
argument, and this module propagates the resulting barycentric packing theorem
through the already verified source-window and model-set consequence chain.

Keeping this bridge separate makes the trust boundary explicit:

* the symbolic modules prove that every hypothetical bad first return enters
  the finite energy carrier;
* a forward certificate rules out every bad terminal state in that carrier;
* the existing geometric development turns the resulting packing theorem into
  exact source-window equality, volume, positive-window-ball, relative-density,
  syndeticity, and Delone conclusions.
-/

namespace EEPRH.HatHull.CAPFWindowFirstPassageTriangleForwardConsequences

open CAPFWindowFirstPassageTriangleForwardTable
open CAPFWindowFirstPassageTriangleForwardStreamingAudit
open CAPFWindowTerminalCertificateConsequences

noncomputable section

/--
Every exact saturated forward triangle certificate closes the complete
downstream source-window and model-set theorem chain.
-/
def consequencesOfForwardCertificate
    (certificate : FirstPassageTriangleForwardCertificate) :
    TerminalCertificateConsequences :=
  consequences_of_firstReturnBarycentricPacking
    (firstReturnBarycentricPackingOfForwardCertificate certificate)

/--
A successful streaming audit closes every currently targeted source-window
and model-set consequence.  Keeping the audit equality explicit preserves
the trust boundary until the separate concrete native-certificate module has
finished replaying it.
-/
def consequencesOfStreamingAudit
    (audit : exactForwardStreamingAudit = true) :
    TerminalCertificateConsequences :=
  consequencesOfForwardCertificate
    (exactForwardCertificateOfStreamingAudit audit)

end

end EEPRH.HatHull.CAPFWindowFirstPassageTriangleForwardConsequences
