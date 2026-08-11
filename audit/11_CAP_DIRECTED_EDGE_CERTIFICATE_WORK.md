# CAP directed-edge certificate work

**Date:** 9 August 2026  
**Scope:** source-only continuation of
[`09_AP_OCCURRENCE_EDGE_INCIDENCE_BLOCKER.md`](09_AP_OCCURRENCE_EDGE_INCIDENCE_BLOCKER.md)  
**Verification update:** the ordered-word, 27-generator integral-chain,
physical-collar ambiguity, and focused integration modules now compile.  No
million-state or numerical frontier computation was run.

## Verdict

An exact **generic ordered signed word** for each of the five AP edge types can
be transcribed from the pinned paper figure and checked against the published
edge-substitution matrix.  This sharpens the earlier audit: edge order itself
is not the irreducible blocker.

The exact source does suffice for an **abstract ordered AP cellular
substitution**.  `CAPAPDirectedWords.lean` now records the five ordered edge
words and four ordered face words, proves their abelianizations are
`AP.substitution1` and `AP.boundary2`, identifies the middle `H` pair as the
formal backtrack `[-X,+X]`, and proves the degree-2-to-degree-1 square
`partial_2 sigma_2 = sigma_1 partial_2`.  This abstract chain calculation does
not require a physical owner for the cancelling pair.

The stronger **occurrence-labelled geometric certificate** still cannot be
completed from the present source without adding a choice not recorded there.
Exact matching recovers 107 of its 109 contextual terms.  The last two are
opposite traversals of one concrete `H`-collar `X` segment.  Its coordinates
and a uniquely strong candidate collar placement are known, but the unlabelled
figure does not authenticate that placement or its stable collar address.  The
TeX explicitly says that tile assignment to supertiles is a choice and that
different choices give different edge fractalizations.

`CAPDirectedEdgeCollarAmbiguity.lean` formalizes the exact candidate and
three-phase counterexample, but deliberately leaves its semantic certificate
interface uninhabited.  No occurrence-labelled substitution module was
created; entering one now would authenticate the remaining collar selection
rather than data fixed by the repository.

## 1. Pinned source evidence

The inspected source artifacts are:

| artifact | SHA-256 |
|---|---|
| `vendor/hat-paper-source/edges0.pdf` | `809cfabd90a6cd4b1bace912c9283ce51fb3d96659c4829b972f6cc4ce62c522` |
| `vendor/hat-paper-source/frac0.pdf` | `2409832fdd4513438745af3932087c79267d27fc781d997a8a22776740c64c2c` |
| `vendor/hat-paper-source/infp0.pdf` | `873e7c13acc433acc52af3268d4005996d616287819f7c2e121ca794ee48099f` |
| `vendor/hat-paper-source/tiles2.pdf` | `615fe29c0017e24bf2c7d97a59361b88dd3c5fd42cc9499b4f934ae55a162e2c` |
| `vendor/hat-paper-source/hat-final.tex` | `85e359fddf26d3ef91cdc089387755a15a9cbdbd14e75b7e9ecb56e357385c03` |
| `vendor/hatviz/hat.js` | `577deec32bf67d1620f7453572b7dc6db86d9642490ad8260b6e3daf1fdf1041` |

The vendored visualizer is the official
`https://github.com/isohedral/hatviz.git` checkout at commit
`4bb9d01999e4e84accc2a78d0fa279ef20b47263`; its `constructPatch` and
`constructMetatiles` routines are the provenance of the 29-placement recipe
and the four selected child families.

The relevant statements in `hat-final.tex` are:

* lines 456-464: shaded tiles are assigned to a supertile, the assignment has
  choices, and other choices give different edge fractalizations;
* lines 472-485: the displayed construction is a pseudo-inflation with an
  enforced exterior belt;
* lines 497-502: iterating and rescaling produces the fractiles with stone
  inflation;
* lines 509-513 and 528-541: edge markers fix positive direction, while `L` is
  nondirectional and satisfies `r^3 L = -L`;
* lines 522 and 532-533: face and edge inflations are to be read from the
  figures, with edge orientations described as subtle; and
* lines 574-608 and 736-750: the boundary and substitution matrices are
  rotational block matrices and are subsequently evaluated representation by
  representation.

Visual and structural inspection of the four PDFs found vector drawings but
no text labels, child-slot identifiers, endpoint table, affine contraction
table, or semantic object identifiers connecting an edge-word term to one of
the repository's dependent child slots.  `frac0.pdf` is a limit-outline
picture, not a labelled first-level graph-directed IFS.

## 2. The part that *is* extractable: five ordered signed words

Use `+r^k E` for traversal in the positive direction of the rotated edge and
`-r^k E` for traversal in the reverse direction.  Following each thin path in
the positive direction of its thick reference edge in `edges0.pdf`, with the
marker-on-the-left convention, gives:

```text
A -> [ +B,       +X,       -r^4 X ]
B -> [ +r X,     -r^3 X,   +A      ]
X -> [ +r^5 X,   -r^3 X,   +L,       +X,      -r^4 F ]
F -> [ -r^3 X,   +L,       +X,       -r^4 F ]
L -> [ +r^5 L ]
```

For `X`, the two vertical green pieces have different marker sides.  Thus the
second term is `-r^3 X` and the fourth is `+X`; treating both merely as the
same spatially upward vector loses directed-edge data.  The same distinction
occurs in the `F` word.

Forgetting order gives the five columns

```text
A : B + (1-r^4)X
B : A + (r-r^3)X
X : (1+r^5-r^3)X - r^4 F + L
F : (1-r^3)X - r^4 F + L
L : r^5 L,
```

which are exactly the columns of `AP.substitution1` in
`EEPRH/HatHull/APComplex.lean:194-204`.  In the implemented `r = xi` sector,
`xi^3 = -1`, so the signed terms have the same specialized coefficients as
the matrix entered there.

This is an exact provenance-backed generic edge-word transcription.  It is
not yet an occurrence certificate: none of its sixteen terms names a parent,
child slot, collar placement, or local child boundary edge.

## 3. What the Lean source already fixes

The following finite data are independent and exact:

1. `CAPOccurrence = Sigma parent, ChildSlot parent` has the twenty-two source
   occurrences with child type, orientation, and displacement in
   `NativeEulerCAPOccurrencePorts.lean:33-55`.
2. `capFigureBoundarySteps` gives ordered polygonal CAP boundary walks of
   lengths `9, 3, 8, 9` for `H, T, P, F` in
   `CAPDisplacementDerivation.lean:420-525`.  Its exponent records the
   **spatial traversal vector**, not the marker-relative AP sign.  For
   example, its `T` boundary ends with spatial step `(B,3)`, whereas the
   published directed cellular boundary is `-B`, not `+r^3 B`.
3. `capCoarseBoundaryStarts` cross-walks the official straight-side recipe to
   elementary CAP boundary indices, and `officialCAPPatch` executes all 29
   source placements exactly, in `CAPPlacementInterpreter.lean:32-241`.
4. `CAPPointedTile.polygonBoundary` places every such polygonal boundary on an
   occurrence in `CAPPolygonalSupportBoundary.lean:167-240`.
5. `AP.substitution1` and `boundary2_faceSubstitution` prove the specialized,
   summed cellular law, but do not retain term order or occurrence labels.
6. `CAPOrientedOccurrenceSubstitution.lean` retains exact whole-tile addresses
   but explicitly stops short of boundary geometry, while
   `CAPFiniteContactAutomaton.lean:352-368` independently records the ordered
   fractile edge substitution as the missing physical-contact bridge.

These data determine the polygonal child-boundary ledger.  They do not identify
that ledger with the fractile boundary recursion.  The source expressly says
the polygonal CAP inflation is not stone, and
`capPolygonalStoneArea_ne` proves the corresponding exact area obstruction in
`CAPPolygonalSupportBoundary.lean:119-163`.

## 4. A second recoverable layer: directed face-boundary words

The marker sides in `tiles2.pdf`, checked against the printed `∂₂`
matrix, also recover the directed AP label of each spatial boundary step.  In
the same notation as section 2, and in the `capFigureBoundarySteps` order, the
four words are:

```text
T -> [ +r^5 A, +r A,   -B ]

H -> [ -A,      +r^3 X, -r X,
       +r^5 B,  +r^5 X, -r^3 X,
       +r B,    +r X,   -r^5 X ]

P -> [ +r^4 L,  +r^4 X, -r^2 X, +r^5 A,
       +r L,    +r X,   -r^5 X, -r^5 B ]

F -> [ +r^4 L,  +r^4 X, -r^2 X, +r^5 L,
       +r^5 X,  -r^3 F, +r F,   -r^5 X, -r^5 B ]
```

Their abelianizations are exactly the four columns of the paper's `∂₂`; for
`P`, `r^4 L + r L = 0` uses the stated relation
`r^3 L = -L`.

This distinction is essential.  In the implemented `r = xi` sector,
`xi^3 E = -E`, so a spatial step stored as `(E,3)` has the same coefficient
as a reversed reference edge.  The specialized matrix cannot recover which
description the marker actually selected.  The ordered words above therefore
come from the source markers, not by inverting the Lean matrix.

## 5. Exact finite crosswalk: 107 of 109 terms are already forced

Expanding the directed face words by the five generic edge words gives:

| parent | fine terms |
|---|---:|
| `H` | `1*3 + 2*3 + 6*5 = 39` |
| `T` | `2*3 + 1*3 = 9` |
| `P` | `2*1 + 4*5 + 1*3 + 1*3 = 28` |
| `F` | `2*1 + 4*5 + 2*4 + 1*3 = 33` |
| **total** | **109** |

An independent exact-coordinate diagnostic then did the following without
running Lean or Lake:

1. evaluate `CAPCoeff = Z[xi,eta]` in its four integral coordinates, using
   `xi^2 = xi-1` and `eta^2 = 3 eta-1`;
2. execute the literal 29-instruction `patchRecipe` and the exact coarse-side
   crosswalk;
3. rotate or reverse each generic word according to the directed face word;
4. align each resulting closed cycle with the official patch by one exact
   `CAPCoeff` translation; and
5. accept a local edge match only when its AP type agrees and its two exact
   endpoints agree, possibly in reverse order.

No real embedding or floating-point tolerance enters this test.  The result is:

| parent | exact cycle translation | selected-child matches | matches in all 29 placements |
|---|---|---:|---:|
| `T` | `capMk 3 (-5) (-4) 8` | `9/9`, all unique | `9/9` |
| `P` | `capMk 1 2 0 (-3)` | `28/28`, all unique | `28/28` |
| `F` | `capMk 1 3 (-3) 4` | `33/33`, all unique | `33/33` |
| `H` | `capMk 2 (-2) (-2) 5` | `33/39`, all unique | `37/39` |

For `H`, all eight marker-sign patterns compatible with its abelianized `∂₂`
column were enumerated.  The word in section 4 is the unique
pattern attaining the `37/39` exact match above.

The six non-child terms are not a sixfold positive orbit.  They are three
literal out-and-back `X` pairs, so they cancel already in the full directed
chain:

| zero-based term indices | signed labels | exact segment | present source placement |
|---|---|---|---|
| `0,38` | `+r^4 X, -r^4 X` | `capMk 2 (-2) (-2) 5` to `capMk 2 (-2) (-3) 5` | shared by placements `11:H/step8` and `17:F/step1` |
| `12,13` | `-X, +X` | `capMk 4 (-6) (-1) 1` to `capMk 3 (-6) (-1) 1` and back | **absent from every boundary in `officialCAPPatch`** |
| `25,26` | `-r^2 X, +r^2 X` | `capMk 0 2 1 (-3)` to `capMk 1 2 0 (-3)` and back | placement `2:H/step2` |

Thus 107 of the 109 contextual terms have exact geometric matches in the
present 29-placement source.  The remaining two terms are opposite traversals
of one and the same exact segment.  Deleting that backtrack would preserve the
abelianized chain and the geometric endpoints, but it would not be the ordered
word printed by the source and would not be an honest occurrence-labelled
certificate.

This corrects a tempting but invalid shortcut: interpreting every
`capFigureBoundarySteps` exponent as a positive AP rotation produces a
spurious sixfold `X` discrepancy.  Marker-relative sign must be retained.

## 6. Follow-up derivability audit of the missing collar edge

The missing coordinate itself is known.  Write

```text
p = capMk 3 (-6) (-1) 1
q = capMk 4 (-6) (-1) 1.
```

The two missing `H` terms are `-X : q -> p` and `+X : p -> q`.

### 6.1 What follows exactly: the candidate carries the directed edge

For

```lean
def hMiddlePositiveCandidate : CAPPlacedMeta :=
  { kind := MetaTile.F
    orientation := 2
    translation := capMk 5 (-8) (-1) 1 }
```

local boundary step `1` is an `X` edge with spatial orientation zero and
exact endpoints `p -> q`.  Hence the `+X` term uses that step forward and the
`-X` term uses the same step in reverse.  This proves the requested shared
directed-edge equality from the current coordinates alone.

Five further candidate steps meet official patch edges, always with opposite
boundary traversal:

| candidate step | exact official match |
|---:|---|
| `2` | `26:P/step1` |
| `3` | `26:P/step0` |
| `4` | `16:H/step5` |
| `5` | `15:F/step6` |
| `6` | `14:F/step5` |

The three selected-`H` anchors represented here are child slots `4`, `2`, and
`9`, respectively; slot `4` supplies two elementary matches.  Candidate step
`6` meets unselected placement `14`.

The candidate is also an exact 120-degree rotation of official placement
`17:F`.  If

```text
c = capMk 2 (-2) (-1) 1,
R(z) = c + r^2 (z-c),
```

then `R` cyclically permutes the three `H` backtrack segments and sends

```text
placement 17:F
  = (orientation 0, translation capMk 2 (-2) (-4) 7)
```

to `hMiddlePositiveCandidate`.  These are exact integral identities, not a
visual fit.

### 6.2 What does not follow: semantic collar membership or a unique side

The target segment by itself admits 28 distinct exact `H/P/F` placements.
Their numbers of other elementary sides coinciding with `officialCAPPatch`
are distributed as follows:

| coincident sides | number of fitting placements |
|---:|---:|
| `5` | `1` |
| `3` | `1` |
| `2` | `2` |
| `1` | `8` |
| `0` | `16` |

The positive `F` candidate is the unique maximum.  Thus the following
**geometry theorem** is derivable: it is the unique placement carrying
`p -> q` whose boundary has five further exact patch matches.  But the
repository contains no source theorem saying that an enforced belt tile is
selected by maximizing this count.  Using that property as the definition of
membership would add a new collar rule.

The opposite incident side is already non-unique under much stronger support
than mere endpoint agreement.  Three exact `H` placements carry `q -> p` and
have at least two further patch matches:

| kind | orientation | translation | local step | further matches |
|---|---:|---|---:|---:|
| `H` | `5` | `capMk 2 (-3) 1 (-2)` | `2` | `3` |
| `H` | `3` | `capMk 4 (-6) 0 (-2)` | `5` | `2` |
| `H` | `1` | `capMk 3 (-6) (-1) 1` | `8` | `2` |

These are not three different unlabelled polygons.  Exact comparison after
forgetting AP edge types shows that all three have the **same polygonal
boundary segment set**.  They are the three orientation phases of the
threefold-symmetric gray `H` support.  Their AP-labelled boundary words and
marked-corner/control-point data differ.  Therefore even a perfect
polygon-region/nonoverlap certificate cannot choose among them.  This is the
same phase ambiguity already noted in `CAPSourceDisplacementTable.lean`: the
gray `H` outline alone cannot distinguish orientations differing by two, and
the selected-child phases had to be authenticated using the published
`sigma_2` data.  No analogous phase label is present for this collar `H`.

For a directly checkable counterexample, the common directed vertex cycle,
written in the orientation-`5` phase, is

```text
capMk 2 (-3)  1 (-2)
capMk 5 (-6) (-2) 1
capMk 4 (-6) (-1) 1   = q
capMk 3 (-6) (-1) 1   = p
capMk 3 (-6)  2 (-2)
capMk 3 (-6)  1 (-2)
capMk 4 (-6)  0 (-2)
capMk 1 (-3)  0 (-2)
capMk 2 (-3)  0 (-2)
```

and then closes at its first vertex.  With zero-based indexing, the
orientation-`3` placement starts the same directed cycle at vertex `6`; the
orientation-`1` placement starts it at vertex `3`.  The long `A`/`B` edge phase
moves with that cyclic start.  Since
the current displacement model gives `A` and `B` the same exact shape vector,
all vertex and segment equalities survive while the AP-labelled occurrence
changes.  This nine-vertex identity is the exact ambiguity counterexample; it
does not rely on drawing tolerance or an incomplete local neighborhood.

In particular, the three exact control points are, in table order,

```text
capMk 3 (-4) 1 (-2),
capMk 4 (-6) (-1) (-1),
capMk 2 (-5) 0 0.
```

They yield different oriented refinement recurrences despite having identical
unlabelled polygonal support.

Threefold rotation does not remove the semantic ambiguity.  The first
backtrack edge is shared by official `17:F/step1` and `11:H/step8`.  Rotating
the `F` owner produces one collar orbit; rotating the `H` owner produces a
different orbit, and both reproduce the directed target edge.  Selecting one
orbit, or assigning the two traversal directions to the two incident orbits,
is precisely an incident-side convention not present in the 29-placement
data.

### 6.3 Cross-check against the authors' Hat validation archive

The later-discovered authors' `validate` archive is relevant primary source,
but it does not select this CAP occurrence.  The inspected archive and member
hashes are:

| artifact | SHA-256 |
|---|---|
| `hat-validate.tar.gz` | `9a3959bb16aa7d45be94c062a23595819ff7d179640b55070a34698f65f5f8f5` |
| `validate/matching.py` | `392154f4c73298b16b89f3bc7450cc1cddf3d3b63ae9f517e0cdeeb1a77a6975` |
| `validate/readme.txt` | `cc8e5b9a2dd096b71217e7d7d4278cc50ddac64138477d8ad474bc3cdcaafac1` |
| `validate/2patches.txt` | `7d6e737980a1a9e49b1f087cad96ba861bc3940aac8c4c5649cca70e2377b693` |

`readme.txt:45-55` says exactly what is certified: `matching.py` labels the
individual Hats in the zero- and one-coronas of each surroundable two-patch,
then checks the within-cluster and between-cluster conditions.  The supplied
file contains 188 patches, and the supplied program reports
`188/188 patches passed checks`.

`matching.py:26-54` defines the labels `H1,H2,H3,H4,T1,P2,F2,FP1` by exact
integer affine-neighbour tests.  Its four `X` checks, however, deliberately
retain alternatives:

* `matching.py:173-185`: top `X+` has two transforms and two non-singleton
  allowed label families;
* `matching.py:187-199`: right `X+` has two transforms and two non-singleton
  allowed label families;
* `matching.py:201-213`: right `X-` has two transforms and two non-singleton
  allowed label families; and
* `matching.py:215-227`: bottom `X-` has two transforms and two non-singleton
  allowed label families.

These are realized alternatives, not dead branches.  For example, among the
provided 188 patches a central `F2` at a top `X+` occurs six times with an
`H2` neighbour through alternative 1 and six times with an `H3` neighbour
through alternative 2.  A central `FP1` at a right `X+` occurs with `P2`,
`FP1`, and `H4` neighbours.

Most importantly, the repository has no authenticated map from the extra CAP
placement `hMiddlePositiveCandidate` and its local elementary step `1` to a
base-Hat transform and one of those four validation-edge positions.  This is
not a bookkeeping omission that the affine recipe silently fills:
`CAPDisplacementDerivation.lean:26-40` explicitly records that the original
straight-outline affine placements are not identified with the deformed CAP
placements.  Thus the archive authenticates the generic Hat neighbour-role
alternatives, but it neither selects one of the three CAP `H` phases above nor
provides a collar refinement address for this `p <-> q` occurrence.

### 6.4 Refinement: intrinsic yes, canonical fixed-`H` address no

The candidate has exact control point

```text
capMk 6 (-9) (-2) 2.
```

It can therefore be made an arbitrary `CAPPointedTile` root and refined by
`CAPPointedTile.refine`; descendants then have perfectly stable intrinsic
`CAPChildPath F depth` addresses.

It is not, however, a child occurrence of the canonical `H` root.  The three
`F`-typed `ChildSlot H` values are slots `5`, `7`, and `9`, realized by
official placements `6`, `8`, and `15`; none is the candidate.  Moreover its
five supported sides touch selected `H` child slots `4`, `2`, and `9`, so even
an adjacency-anchored relative address has three exact choices.  Treating the
candidate as an arbitrary pointed root proves coordinate recurrence, not that
it belongs to the unique legal completion of the canonical `H` occurrence.

Consequently current data do not supply a refinement address of the kind
needed by an occurrence-first certificate.

## 7. Exact smallest missing semantic certificate

No new endpoint or word table is needed.  The minimum external/source-level
certificate must select and stabilize the semantic fields that coordinates
cannot decide.  Schematically (the collar types below are deliberately the
missing interface, not definitions already present in the repository):

```lean
structure HMiddleBacktrackCollarCertificate where
  address : CAPCollarAddress MetaTile.H
  placed : CAPPlacedMeta
  placed_eq : placed = hMiddlePositiveCandidate
  localStep : Fin (capFigureBoundarySteps placed.kind).length
  localStep_eq : localStep.1 = 1
  belongsToEnforcedHCollar : AuthenticatedHCollarMembership address placed
  realizesMissingEdge :
    placedEdge placed localStep =
      (capMk 3 (-6) (-1) 1, capMk 4 (-6) (-1) 1)
  refineAddress : CAPCollarRefinement address
```

If the intended certificate assigns the two directions to distinct incident
tiles, it must additionally select the reverse-side placement from the exact
three-row ambiguity table above.  If it permits one collar edge occurrence to
carry both traversals, the positive candidate plus `reversed : Bool` is
sufficient.  In either convention, `belongsToEnforcedHCollar` and
`refineAddress` are the irreducible new semantic data.

Once supplied, the rest is finite derivation:

* the five generic words supply order, AP type, rotation, and reversal;
* the four face words supply every context;
* the exact patch and four translations supply 107 endpoint/local-edge
  matches;
* the collar certificate supplies the final two terms; and
* `reducedCAPShape_substitution` with `capEtaInv` supplies the edge-local
  graph-directed contraction after fixing reference starts at zero.

The clean external handoff is therefore either the labelled source that
generated the `infp0.pdf` belt, or a one-record certificate of the shape above
with its one-step collar transition.  A new 109-row numerical transcription is
not required.

## 8. What was formalized, and why no occurrence module was created

`edges0.pdf` fixes the five generic signed words.  `tiles2.pdf` fixes the four
directed face words.  `frac0.pdf` shows the limit outlines.  `infp0.pdf` shows
the chosen belt visually, but all four PDFs have empty text extraction and no
semantic recipe/collar identifiers.  In particular, the extra belt objects in
`infp0.pdf` are not keyed to `officialCAPPatch` or to a refinement address.

The exact diagnostic has reduced the numerical gap to one concrete segment
and a uniquely strongest positive-side tile candidate.  It has not turned
that candidate into authenticated collar membership, selected its opposite
incident side, or embedded either side in the canonical `H` refinement tower.
Creating `CAPOrderedDirectedEdgeSubstitution.lean` now would silently certify
those semantic choices.  That is the precise point at which extraction would
become invention.

Two narrower modules stay on the derivable side of that boundary:

* `EEPRH/HatHull/CAPAPDirectedWords.lean` proves the abstract ordered AP word
  transcription, its two matrix abelianizations, the formal middle `H`
  backtrack, and the existing `partial_2` substitution square.  It contains no
  child or collar ownership claim.
* `EEPRH/HatHull/CAPAPOrientedCellularChains.lean` lifts that calculation to
  the 27-generator integral oriented edge carrier and 24 oriented faces,
  proves `partial_2 S_2 = S_1 partial_2`, and recovers the Xi-Fourier sector.
  It still makes no placed-child ownership claim.
* `EEPRH/HatHull/CAPDirectedEdgeCollarAmbiguity.lean` proves the exact
  candidate incidence, finite support uniqueness, and three-phase polygon
  ambiguity, then exposes the missing semantic fields through a parameterized
  `HMiddleBacktrackCollarCertificate`.  It constructs no value of that type.

The matching focused audits are
`EEPRH/Tests/CAPAPDirectedWordsAudit.lean`,
`EEPRH/Tests/CAPAPOrientedCellularChainsAudit.lean`,
`EEPRH/Tests/CAPDirectedEdgeCollarAmbiguityAudit.lean`, and the combined
`EEPRH/Tests/NativeCanonicalEulerCorrectedCarrierAPIntegrationAudit.lean`.
All compile.  The small ordered-word Xi-sector theorem has the standard
`propext`/`Classical.choice`/`Quot.sound` footprint; the larger exact finite
ledgers use bounded `native_decide`, which is visible in their axiom audits.

The cleanest external handoff is any one of:

* confirmation that the `F/orientation 2/capMk 5 (-8) (-1) 1` placement is
  the intended positive-side `H` belt tile, together with the incident-side
  and refinement convention;
* the source file that generated `infp0.pdf`, preserving belt-tile IDs; or
* an equivalent signed graph-directed edge table with a crosswalk to the
  official 29 placements and every extra collar side it uses.

## 9. Acceptance test for a future source-only module

`EEPRH/HatHull/CAPOrderedDirectedEdgeSubstitution.lean` should be created only
after that collar datum is authenticated.  It must prove, rather than assume:

1. projection to the five generic signed words in section 2;
2. projection to the four directed face words in section 4;
3. exact adjacency of all 109 contextual terms;
4. the four exact cycle translations in section 5;
5. selected-child or explicitly collared ownership of every term;
6. the three `H` out-and-back pairs and their full-chain cancellation;
7. abelianization to `AP.substitution1` and compatibility with the published
   face boundary;
8. the edge-local contraction law from `reducedCAPShape` and `capEtaInv`;
9. sixfold rotation, chirality, and one-step occurrence refinement; and
10. absence of imports from endpoint observations, `apPathOfH1`, Xi, Mellin,
    Green, passivity, or RH modules.

Only after those checks may an occurrence-first AP chain replace the current
coordinate-synthetic path in the corrected carrier plan.
