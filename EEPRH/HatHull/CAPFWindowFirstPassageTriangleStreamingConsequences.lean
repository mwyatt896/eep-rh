import EEPRH.HatHull.CAPFWindowFirstPassageTriangleForwardConsequences
import EEPRH.HatHull.CAPFWindowPostTriangleGeometricConsequences
import EEPRH.HatHull.CAPFWindowPostTriangleBoundaryConsequences

/-!
# Complete symbolic consequence package for the streaming triangle audit

The expensive finite computation has one deliberately narrow interface:

`exactForwardStreamingAudit = true`.

Everything after that equality is symbolic.  This module records the entire
downstream package behind that single explicit premise:

* source-triangle fill and the existing model-set consequences;
* nonempty interiors and topological regularity in all 24 components; and
* one common strict-dimension certificate proving component and total-window
  frontiers have Hausdorff dimension below two and zero planar measure.

No Boolean is evaluated here and no concrete native theorem is imported.
-/

namespace EEPRH
namespace HatHull
namespace CAPFWindowFirstPassageTriangleStreamingConsequences

open CAPFWindowFirstPassageTriangleForwardStreamingAudit
open CAPFWindowFirstPassageTriangleForwardConsequences
open CAPFWindowTerminalCertificateConsequences
open CAPFWindowPostTriangleGeometricConsequences
open CAPFWindowPostTriangleBoundaryConsequences

noncomputable section

/-- All consequences downstream of one successful exact streaming audit. -/
structure StreamingAuditConsequences where
  terminal : TerminalCertificateConsequences
  geometry : PostTriangleGeometricConsequences
  boundary : PostTriangleBoundaryConsequences

/--
The single streaming-audit equality closes the complete symbolic geometric
consequence chain.
-/
def consequencesOfExactStreamingAudit
    (audit : exactForwardStreamingAudit = true) :
    StreamingAuditConsequences := by
  let terminal := consequencesOfStreamingAudit audit
  exact
    { terminal := terminal
      geometry :=
        consequences_of_terminalCertificateConsequences terminal
      boundary :=
        boundaryConsequences_of_terminalCertificateConsequences terminal }

end
end CAPFWindowFirstPassageTriangleStreamingConsequences
end HatHull
end EEPRH
