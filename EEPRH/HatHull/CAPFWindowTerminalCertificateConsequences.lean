import EEPRH.HatHull.CAPFWindowFiniteTerminalPacking
import EEPRH.HatHull.CAPFWindowPackingVolumeEquivalence
import EEPRH.HatHull.CAPFWindowModelSetConsequences

/-!
# End-to-end consequences of the finite CAP terminal certificate

The arbitrary-depth first-return problem has been reduced to the finite
terminal interface in `CAPFWindowFiniteTerminalPacking`.  This file packages
the entire downstream theorem chain from the one remaining no-interior-contact
certificate:

* exact normalized barycentric packing;
* pairwise separation of all genuine first-return triangle interiors;
* equality of the compact `F⁰` window with its source triangle;
* the exact `F⁰`/source-triangle volume identity;
* a positive-radius ball in the total CAP window; and
* relative density, syndeticity, and the Delone property of the associated
  total-window model set.

Nothing in this file constructs the terminal certificate.  Its purpose is to
make the remaining boundary singular and machine-checkable: discharging
`FiniteTerminalNoInteriorOverlapCertificate` closes every result listed
above without an additional geometric assumption.
-/

namespace EEPRH.HatHull.CAPFWindowTerminalCertificateConsequences

open Set
open CAPInternalWindowIFS
open CAPFWindowTriangleVertices
open CAPFWindowFirstReturn
open CAPFWindowTriangleReturnCover
open CAPFWindowFirstReturnTriangleFixedPoint
open CAPFWindowFirstReturnPackingSharp
open CAPFWindowFiniteTerminalPacking
open CAPFWindowVolumeRigidity
open CAPFWindowPackingVolumeEquivalence
open CAPFWindowModelSetConsequences
open CAPWindowSeedInteriorCertificate
open CAPModelSetInclusion
open CAPModelSetRelativeDensity
open CAPModelSetUniformDiscreteness

noncomputable section

/--
All currently targeted geometric and model-set consequences of the exact
finite terminal no-contact certificate.
-/
structure TerminalCertificateConsequences where
  packing : FirstReturnBarycentricPacking
  interiorSeparation : FirstReturnInteriorSeparation
  sourceTriangleFill : CAPF0SourceTriangleFillCertificate
  sourceSetEquality : sourceT = f0K
  volumeIdentity : F0SourceTriangleVolumeIdentity
  totalWindowBall : CAPTotalWindowBallCertificate
  relativelyDense : IsRelativelyDense capTotalWindowModelSet
  syndetic : IsSyndetic capTotalWindowModelSet
  delone : IsDelone capTotalWindowModelSet

/--
All downstream source-triangle and model-set consequences already follow
from the exact all-depth packing theorem.  Keeping this constructor separate
lets sharper terminal certificates reuse the verified consequence chain
without strengthening themselves to the older coarse certificate.
-/
def consequences_of_firstReturnBarycentricPacking
    (packing : FirstReturnBarycentricPacking) :
    TerminalCertificateConsequences := by
  have separation : FirstReturnInteriorSeparation :=
    firstReturnBarycentricPacking_iff_interiorSeparation.mp packing
  have fill : CAPF0SourceTriangleFillCertificate :=
    fill_of_firstReturnInteriorSeparation separation
  have sourceEquality : sourceT = f0K :=
    sourceT_eq_f0_of_barycentricPacking packing
  have volumeIdentity : F0SourceTriangleVolumeIdentity :=
    volume_identity_of_firstReturnBarycentricPacking packing
  have totalWindowBall : CAPTotalWindowBallCertificate :=
    CAPFWindowModelSetConsequences.CAPF0SourceTriangleFillCertificate.totalWindowBallCertificate
      fill
  exact
    { packing := packing
      interiorSeparation := separation
      sourceTriangleFill := fill
      sourceSetEquality := sourceEquality
      volumeIdentity := volumeIdentity
      totalWindowBall := totalWindowBall
      relativelyDense :=
        CAPFWindowModelSetConsequences.CAPF0SourceTriangleFillCertificate.modelSet_relativelyDense
          fill
      syndetic :=
        CAPFWindowModelSetConsequences.CAPF0SourceTriangleFillCertificate.modelSet_syndetic
          fill
      delone :=
        CAPFWindowModelSetConsequences.CAPF0SourceTriangleFillCertificate.modelSet_delone
          fill }

/--
The original coarse finite terminal certificate remains sufficient through
the common packing-to-model-set consequence constructor.
-/
def terminalCertificateConsequences
    (certificate : FiniteTerminalNoInteriorOverlapCertificate) :
    TerminalCertificateConsequences :=
  consequences_of_firstReturnBarycentricPacking
    (firstReturnBarycentricPacking_of_terminalCertificate certificate)

end

end EEPRH.HatHull.CAPFWindowTerminalCertificateConsequences
