# AP occurrence-to-edge incidence audit

**Scope.** This is a bounded, read-only audit of the existing authenticated
CAP/AP geometry for the finite datum needed to define
`foldRoleOccurrenceAPEdge` without using either
`canonicalEulerAPObservation` or `apPathOfH1`.

**Verdict.** The required primitive datum is **not present** in the current
source. No replacement Lean module was created, because doing so would require
inventing an ordered directed-edge certificate that the repository explicitly
says it does not yet authenticate.

## 1. What is already authenticated

The repository contains all of the following, and each is useful input to a
future construction.

1. The twenty-two dependent CAP occurrences retain parent, child slot, child
   type, sixfold orientation, and exact displacement:
   `NativeEulerCAPOccurrencePorts.CAPOccurrence` and its projections in
   `EEPRH/AnalyticEEP/NativeEulerCAPOccurrencePorts.lean:33-55`.

2. Every reference metatile has an exact, ordered, oriented polygonal boundary
   word:
   `capFigureBoundarySteps : MetaTile -> List (AP.Edge × Fin 6)` in
   `EEPRH/HatHull/CAPDisplacementDerivation.lean:412-456`. Its exact closure is
   proved by `capFigureBoundaryTotal_zero` at lines 470-485, and its based
   vertices by `capFigureBoundaryVertex` and
   `capFigureBoundaryVertex_terminal` at lines 487-525.

3. The official coarse-side indexing is cross-walked to elementary CAP edge
   indices by `capCoarseBoundaryStarts` in
   `EEPRH/HatHull/CAPPlacementInterpreter.lean:32-91`; the exact placement
   interpreter is defined at lines 93-200 and all twenty-nine official
   instructions are executed at lines 202-220.

4. Every pointed descendant occurrence has an exact placed polygonal boundary
   via `CAPPointedTile.polygonBoundary` and `descendantPolygonBoundary` in
   `EEPRH/HatHull/CAPPolygonalSupportBoundary.lean:165-223`.

5. The occurrence-derived AP face substitution exists, and its **summed,
   abelianized** edge boundary is a chain map:

   ```lean
   theorem boundary2_faceSubstitution :
       (AP.boundary2 (R := ℤ)) * faceSubstitution =
         (AP.substitution1 (R := ℤ)) * (AP.boundary2 (R := ℤ))
   ```

   This is proved in
   `EEPRH/HatHull/CAPAPFaceSubstitution.lean:51-96`.

6. Genuine cocycle evaluation and its refinement law already exist for any
   independently supplied AP edge current:

   ```lean
   def apEdgePairing
       (cochain chain : AP.Edge -> AP.XiCoeff R) : AP.XiCoeff R

   def fullAPHolonomy
       (path : APPathCurrent PhaseScalar) : APHolonomyPair

   theorem fullAPHolonomy_refine
       (path : APPathCurrent PhaseScalar) :
       fullAPHolonomy
           ((AP.substitution1 (R := PhaseScalar)).mulVec path) =
         apInflationHolonomyMatrix.mulVec (fullAPHolonomy path)
   ```

   See `NativeCanonicalEulerAPStokesExecution.lean:47-93` and
   `NativeEulerAPInflationHolonomyExecution.lean:34-43,102-136`.

7. The canonical Fold tangent and its three-source endpoint sector are proved:
   `canonicalFoldTangent` and `canonicalFoldTangent_legal` in
   `NativeEulerCAPFoldTangent.lean:80-100,149-159`, and
   `endpointOf_canonicalFoldTangent_mem` in
   `NativeCanonicalEulerEndpointSector.lean:220-256`.

These facts are sufficient to evaluate and refine a **given** AP one-chain.
They are not sufficient to derive the required nontrivial one-chain from a
canonical Fold occurrence.

## 2. Coordinate injection is not AP evaluation

The current endpoint observation is a coordinate injection:

```lean
def canonicalEulerAPObservation :
    CanonicalEulerEndpoint ->ₗ[PhaseScalar]
      (Hat.H1 PhaseScalar × PhaseScalar) where
  toFun endpoint :=
    (![endpoint 0, endpoint 1, endpoint 2, 0], endpoint 5)
```

It occurs at
`EEPRH/AnalyticEEP/NativeCanonicalEulerEndpointSector.lean:258-278`.

The current path is then synthesized from those already selected coordinates:

```lean
def authenticatedEndpointRoleAPPath
    (role : EEPPortRole) (_occurrence : CAPOccurrence)
    (endpoint : CanonicalEulerEndpoint) :=
  apPathOfH1 (endpointRoleH1 role endpoint)

def canonicalEulerAPPath
    (endpoint : CanonicalEulerEndpoint) :=
  apPathOfH1 (canonicalEulerAPObservation endpoint).1
```

See
`EEPRH/AnalyticEEP/NativeCanonicalEulerRoleLabelledAPPathExecution.lean:240-277`.
The occurrence argument is unused. Consequently
`canonicalEulerAPPath_readout` is the right-inverse identity
`normalizedAPPathReadout_apPathOfH1`; it does not prove that a path was
produced by CAP incidence.

A genuine AP evaluation must have the opposite dependency direction:

```text
authenticated occurrence geometry
  -> directed AP edge current
  -> evaluation by mu1/mu2
  -> endpoint/cohomology coordinates.
```

It must not begin with endpoint coordinates and synthesize a dual path chosen
to reproduce them.

## 3. Why the existing finite data do not determine that path

The source itself records the exact missing boundary.

* `CAPDisplacementDerivation.lean:412-418` says that only boundary edge types
  are recorded there and that oriented vectors plus coarse-side grouping are
  still needed to execute the substitution.
* `CAPPolygonalSupportBoundary.lean:22-32` says that the repository has exact
  polygonal boundary walks but only the **abelianized AP matrices**, not an
  authenticated ordered directed-edge substitution with contraction maps. It
  names the source archive's `edges0.pdf` and `frac0.pdf` as the relevant
  missing fractile data.
* `CAPFiniteContactAutomaton.lean:352-368` independently states that the
  occurrence graph and polygonal boundary walks do not determine physical
  boundary recursion without the ordered fractile edge substitution or a
  polygon-region certificate.

The two cited source figures are present in the repository at
`vendor/hat-paper-source/edges0.pdf` and `vendor/hat-paper-source/frac0.pdf`.
They were visually inspected in this audit. The first is the paper's schematic
five-edge/inflated-edge figure and the second is the fractile-outline figure;
neither contains machine-readable child-slot addresses, ordered endpoint
coordinates, or contraction maps. The accompanying source text at
`vendor/hat-paper-source/hat-final.tex:493-533` says the edge inflations can in
principle be extracted from the border-forcing figure and warns that their
orientations are subtle. Thus the figures are valid external source evidence
from which a certificate may be transcribed and checked, but they are not
themselves the missing authenticated finite table.

The matrix identity `boundary2_faceSubstitution` cannot be inverted to recover
the missing data. It remembers only the sum of oriented AP edge types after all
occurrences have been combined. It forgets:

* which fine edge belongs to which child occurrence;
* the order of fine edges along an inflated coarse edge;
* the exact start and end points of each directed fine edge;
* which paired child edges are internal and cancel;
* which fine edges survive on the exterior/relative collar; and
* the contraction map needed to identify the same edge through refinement.

Many different ordered substitutions have the same abelianized matrix.

Using each child's ordinary AP face boundary is not a substitute. Cellular
Stokes proves that every published AP cocycle evaluates to zero on every such
face-derived boundary. This is formalized by
`apEdgePairing_faceBoundary_eq_zero` and
`publishedAPCocycles_vanish_on_relativeExposedPort` in
`NativeCanonicalEulerAPStokesExecution.lean:47-121`. The stronger obstruction
`no_faceBoundary_realizes_first_endpointCohomologyCoordinate` appears at
lines 237-252.

Finally, the existing AP extension is role-local. The exact role-indexed chain
map at
`NativeEulerCAPMixedCrossRoleScaleIncidenceExecution.lean:175-246` never
changes the arithmetic role, and its role locality is proved at lines 248-277.
`NativeEulerCAPGeometricCrossRoleConnectionExecution.lean:37-106` proves that
role-blind AP geometry alone can only induce identity role transport. Thus the
missing arithmetic role assignment cannot be recovered by relabeling the
present AP matrices.

## 4. Smallest missing finite certificate

The smallest source-level addition is an **ordered, occurrence-labelled,
directed AP edge substitution certificate**. Conceptually it must provide a
finite table of this shape (the exact dependent encoding may differ):

```lean
structure CAPFineBoundaryOccurrence
    (parent : MetaTile)
    (coarseStep : Fin (capFigureBoundarySteps parent).length) where
  childSlot : ChildSlot parent
  childStep :
    Fin (capFigureBoundarySteps (childType parent childSlot)).length
  reversed : Bool
  order : Nat
  startPoint : CAPCoeff
  endPoint : CAPCoeff

def capOrderedDirectedEdgeSubstitution
    (parent : MetaTile)
    (coarseStep : Fin (capFigureBoundarySteps parent).length) :
    List (CAPFineBoundaryOccurrence parent coarseStep)
```

Equivalently, if the authentic source is naturally keyed by the five AP edge
types rather than by metatile boundary steps, it may be represented as:

```lean
def capOrderedAPEdgeWord :
    AP.Edge -> List
      (CAPOccurrence × AP.Edge × Fin 6 × Bool)
```

but it must retain enough parent/slot and endpoint data to prove the following
facts rather than merely state a word:

1. every term is one actual child boundary edge under the authenticated child
   placement;
2. adjacent terms concatenate in their declared order;
3. the word has the same endpoints as the inflated coarse edge;
4. internal child edges occur in opposite directed pairs and cancel;
5. the surviving exterior word abelianizes to `AP.substitution1`;
6. the table is compatible with sixfold orientation and chiral reflection;
7. substitution of a word agrees with occurrence refinement.

Because the polygonal CAP substitution is proved not to be stone, the table
cannot honestly be inferred by pretending that the polygonal children tile the
inflated polygonal parent. It must come from the authenticated fractile edge
substitution (`edges0.pdf`/`frac0.pdf`) or from an equivalent exact fractile IFS
and boundary-contact certificate.

## 5. Exact implementation sequence once the table exists

The smallest non-circular sequence is:

1. **Geometry certificate module**
   `EEPRH/HatHull/CAPOrderedDirectedEdgeSubstitution.lean`.
   Import only the AP complex, occurrence/source displacement table, placement
   interpreter, and exact boundary data. Enter or derive the finite ordered
   table and prove the seven finite checks above. Do not import analytic Euler
   endpoints, Xi, Mellin, Green, or RH modules.

2. **Occurrence edge chain.** Define an occurrence-derived chain, before any
   endpoint readout:

   ```lean
   def occurrenceAPEdgeChain
       (occurrence : CAPOccurrence) :
       AP.Edge -> AP.XiCoeff ℤ
   ```

   and prove its boundary/exterior and one-step substitution laws from the
   ordered table.

3. **Role/Fold transgression module**
   `EEPRH/AnalyticEEP/NativeCanonicalFoldTangentAPEvaluation.lean`. Define:

   ```lean
   def foldRoleOccurrenceAPEdge
       (cutoff : ℕ) (s : ℂ)
       (variation : EulerCAPJunctionVariation)
       (role : EEPPortRole)
       (occurrence : CAPOccurrence) :
       AP.Edge -> AP.XiCoeff PhaseScalar
   ```

   Its coefficients may use the already proved Fold tangent components, but
   its AP support must come only from `occurrenceAPEdgeChain`. It must not
   mention `canonicalEulerAPObservation`, `apPathOfH1`, Xi zeros, passivity, or
   critical-line predicates.

4. **Finite cancellation and refinement.** Prove:

   ```lean
   theorem foldRoleOccurrenceAPEdge_internal_cancel ... : ...

   theorem foldRoleOccurrenceAPEdge_refine ... :
     foldRoleOccurrenceAPEdge ... refinedOccurrence =
       (AP.substitution1 (R := PhaseScalar)).mulVec
         (foldRoleOccurrenceAPEdge ... occurrence)
   ```

   with any normalization made explicit.

5. **Canonical Fold path.** Sum only the authenticated role/occurrence chains:

   ```lean
   def canonicalFoldTangentAPPath
       (cutoff : ℕ) (s : ℂ)
       (deltaPrime deltaArchimedean deltaPole : PhaseScalar) :
       APPathCurrent PhaseScalar
   ```

6. **Genuine evaluation theorem.** Apply `fullAPHolonomy` only after the chain
   has been constructed and prove the target comparison:

   ```lean
   theorem canonicalFoldTangentAPHolonomy_eq_endpointObservation
       (cutoff : ℕ) (s : ℂ)
       (deltaPrime deltaArchimedean deltaPole : PhaseScalar) :
       fullAPHolonomy
           (canonicalFoldTangentAPPath cutoff s
             deltaPrime deltaArchimedean deltaPole) =
         foldEndpointHolonomy
           (endpointOfFoldVariation
             (canonicalFoldTangent cutoff s
               deltaPrime deltaArchimedean deltaPole))
   ```

   Here `foldEndpointHolonomy` must be a separately stated comparison map with
   dimensions matching the two genuine published cocycles. A four-coordinate
   `Hat.H1` equality would additionally need the other chiral sector or an
   independently authenticated fourth observable; it must not silently pad a
   coordinate with zero.

7. **Sector/refinement corollary.** Combine the genuine evaluation theorem
   with `endpointOf_canonicalFoldTangent_mem` and
   `fullAPHolonomy_refine`. Only then replace the present coordinate-synthetic
   AP gate in the corrected carrier plan.

## 6. Exact downstream theorem currently blocked

The first blocked theorem in the approved plan is the proposed geometric
comparison:

```lean
theorem canonicalAPObservation_eq_cocycleEvaluation
    (patch : CanonicalEulerCAPPatch point n) :
    canonicalEulerAPObservation patch.endpointJet =
      actualAPCocycleEvaluation patch.apPath
```

The current source can prove this only by defining `patch.apPath` through
`apPathOfH1 (canonicalEulerAPObservation patch.endpointJet).1`, which is the
coordinate-injection cycle described above. The missing finite table blocks
an occurrence-first definition of `patch.apPath`, hence blocks a genuine proof
of this equality, its refinement stability, and its completion.

This AP blocker occurs before the later same-current Green--Euler--Mellin
identity. It does not negate the already proved Fold tangent, proper
three-sector, AP cocycle algebra, or analytic completion results. It means
those results cannot yet be composed through an authenticated AP path with the
dependency direction required by the corrected carrier plan.

## 7. Non-circular acceptance tests

A future implementation passes this gate only if:

* the ordered edge table is fixed before any spectral parameter or zero is
  inspected;
* no definition imports or references `canonicalEulerAPObservation`,
  `apPathOfH1`, Xi, passivity, centeredness, or RH;
* every fine edge is tied to an actual source occurrence and exact placed
  endpoints;
* internal cancellation and refinement are proved at finite depth;
* cocycles are evaluated only after the occurrence chain is constructed; and
* the resulting endpoint comparison is a theorem, not a field of the carrier
  or a right-inverse construction.

Until that finite certificate is authenticated, implementing
`foldRoleOccurrenceAPEdge` would manufacture the missing geometry and would
not be a valid proof step.
