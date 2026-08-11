import EEPRH.HatHull.CAPFWindowFirstPassageTerminalHexTable
import EEPRH.HatHull.CAPFWindowTerminalCertificateConsequences

/-!
# Consequences of the exact stopped first-passage certificate

The exact first-passage carrier excludes transitions after either return word
has first reached `F0`.  Its no-contact certificate is therefore strictly
weaker than the earlier coarse terminal certificate, while still proving the
same all-depth packing theorem.

This module propagates that sharper certificate through the already verified
triangle-fill, volume, positive-window-ball, and Delone consequence chain.
-/

namespace EEPRH.HatHull.CAPFWindowFirstPassageCertificateConsequences

open CAPFWindowFirstPassageTerminalPacking
open CAPFWindowFirstPassageTerminalHexTable
open CAPFWindowTerminalCertificateConsequences

noncomputable section

/--
The sharp stopped first-passage certificate closes every currently targeted
source-triangle and model-set consequence.
-/
def firstPassageTerminalCertificateConsequences
    (certificate : FirstPassageTerminalNoInteriorOverlapCertificate) :
    TerminalCertificateConsequences :=
  consequences_of_firstReturnBarycentricPacking
    (firstReturnBarycentricPacking_of_firstPassageCertificate certificate)

/--
Filling the exact reachability-pruned six-direction terminal table therefore
closes the complete downstream geometric and model-set chain directly.
-/
def firstPassageHexGapTableConsequences
    (table : FirstPassageTerminalHexGapTableCertificate) :
    TerminalCertificateConsequences :=
  firstPassageTerminalCertificateConsequences
    (firstPassageTerminalCertificate_of_hexGapTable table)

end

end EEPRH.HatHull.CAPFWindowFirstPassageCertificateConsequences
