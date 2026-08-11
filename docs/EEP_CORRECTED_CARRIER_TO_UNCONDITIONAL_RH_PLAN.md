# Corrected tile-native EEP carrier to an unconditional Lean RH theorem

**Status:** approved and in execution; not yet a completed RH proof  
**Audit basis:** the complete 715-artifact audit in [`../audit/FINAL_VERDICT.md`](../audit/FINAL_VERDICT.md)  
**Primary decision gate:** one finite, same-current Green–Euler–Mellin identity

> **Newer checkpoint:** the 107/109 collar gap described below has since been
> advanced to a complete 109/109 phase-5 convention, an exact 15-state
> algebraic pair-refinement carrier, and a role/scale-coloured Green defect.
> The current proof plan, including the weaker and sufficient positivity route,
> is [`EEP_PHYSICAL_COLOURED_GREEN_BRIDGE_PLAN.md`](EEP_PHYSICAL_COLOURED_GREEN_BRIDGE_PLAN.md).
> This older document is retained as the dependency-inversion history.

## 0. Execution checkpoint — 9 August 2026

The corrected carrier now has a proved root-level same-current Fold--Green
ledger, and the directed-edge audit has reduced the AP source gap to one
specific collar address.  These are substantial advances, but they do not
close Gate 5 or prove RH.

| Item | Current result |
|---|---|
| Unique canonical two-channel/five-role root carrier | Implemented; source uniqueness makes every inhabitant canonical |
| Completed CAP current and every finite prefix generated from that root | Implemented |
| Exact all-depth closed-coordinate provenance and refinement coherence | Implemented |
| Inverse scale normalization of every concrete coordinate layer | **Implemented and proved**; normalized decoding returns the unique root source at every depth |
| Corrected nonlinear Fold and additive boundary legality at every normalized depth | **Implemented and proved** |
| Correct additive Fold tangent `delta C = M delta W + W delta M`, `delta B = delta N + delta C` | Implemented and legal at the root for every parameter |
| Raw ten-slot PF occurrence variance as the universal Green detail | **Rejected by a formal reflected-pair obstruction**; retained only as a diagnostic |
| Fold-derived scale detail and signed scale flux | Implemented on the corrected Fold collar `C`, including the cross-flux |
| Same-current Mellin, Xi-boundary, Fold tangent, scale detail, and signed Green provenance | Implemented for projections of one carrier at the root |
| Normalized all-depth carrier agrees with the existing two-channel Euler CAP closing current | **Implemented and proved for every depth and parameter** |
| Corrected additive boundary-return port | Implemented; both traces are the carrier's Xi mode and the scale/return mismatch has an exact normal form |
| Authenticated scale/return gluing, or vanishing of that mismatch | **Not proved** |
| Ordered AP edge and face words | **Implemented and proved**; their abelianizations are the published edge-substitution and face-boundary matrices |
| Abstract ordered AP chain square | **Implemented and proved**; the middle `[-X,+X]` backtrack cancels and `partial_2 S_2 = S_1 partial_2` |
| Pre-Fourier oriented AP chain | **Implemented and proved** on the 27-edge/24-face integral carrier, including `r^3 L = -L` and Fourier recovery of the existing Xi sector |
| Contextual occurrence crosswalk | **107 of 109** placed terms matched exactly |
| Final directed-edge datum | **Missing:** authentication of one `H`-collar `X` backtrack and its stable collar/incident-side refinement address |
| All-depth normalized Fold legality | **Implemented and proved** |
| Abstract AP legality and refinement | **Complete** at ordered-word, integral-chain, and Xi-Fourier levels |
| Occurrence-first physical AP refinement and all-depth Green/gluing ledger | **Not proved**; abstract cancellation does not identify the two traces as one placed current fibre, and normalized source recovery does not manufacture the missing directed collar phase |
| Premise-free critical-line theorem and `RiemannHypothesis` | **Not constructed** |

The checkpoint above is machine-verified, not merely a source sketch.  The
carrier, normalized-coordinate, normalized all-depth, Fold-sector,
Fold-signed-Green, same-current Green, corrected boundary/scale-flux,
normalized closing-interface, raw-occurrence diagnostic, and reflected-pair
obstruction modules all compile.  A dedicated axiom audit reports only
`propext`, `Classical.choice`, and `Quot.sound` for the strongest closed
checkpoint theorems.  The new files contain no `sorry`, `admit`, or project
`axiom`.

The ordered-word, integral-chain, physical-collar ambiguity, and focused
corrected-carrier/AP integration audits also compile together.  The
monolithic 600-plus-import aggregator was not used as evidence: it slept
without CPU progress, so it was stopped and replaced by the bounded focused
integration audit.

The ordered-word/Xi-sector chain square is kernel-checked with the same
foundational axiom footprint.  The larger 27-generator and exact-placement
finite ledgers use Lean's `native_decide` evaluator; their focused audits
therefore display the corresponding native-evaluation trust markers.  They
are bounded finite certificates, not numerical sampling or the discarded
million-state frontier, but they are kept separate from the strongest
carrier axiom claim above.

The raw-occurrence failure is exact, not a numerical warning.  At reflected
parameters `(sigma,tau)=(0,0)` and `(1,0)`, the complete canonical source, raw
PF occurrence detail, Mellin mode, and Xi boundary mode agree, while the
hierarchy multiplier changes from `eta^(-1/2)` to `eta^(1/2)`.  The formal
audit proves

\[
R(1,0)-R(0,0)
=
(\eta-\eta^{-1})\,
\|\mathsf{pairedMellinHatMode}(0,0)\|^2>0.
\]

Thus the raw PF variance cannot close the universal Green residual.  The
replacement implemented so far differentiates the corrected Fold source in
the Mellin direction, obtaining `delta C = delta B = (1-m)C`.  On the
carrier's collar mode it proves the exact all-plane signed identity

\[
\|C\|^2-\|mC\|^2
=
\|(1-m)C\|^2+2m(1-m)\|C\|^2.
\]

The final term is the oriented scale-seam flux; it cannot be replaced by a
nonnegative square or discarded.  A separately legal boundary-return tangent
has both exterior traces equal to the same carrier boundary `B`, hence to the
native Xi mode.  The current implementation computes, but does not close, the
resulting oriented gluing mismatch:

\[
\Delta_{\mathrm{scale/return}}
=2m(1-m)\|C\|^2-2\|B\|^2.
\]

Even at a native Xi zero, only the second term is known to vanish.  The
remaining scale flux does not vanish without a new authenticated incidence or
gluing theorem.

The AP calculation has also been split at its exact logical boundary.  Lean
now records the five ordered signed edge substitutions and four directed
face-boundary words, proves their published matrix abelianizations, and proves
the abstract chain square `partial_2 S_2 = S_1 partial_2`.  A stronger
pre-Fourier theorem proves the same square on a 27-edge/24-face integral
carrier; the relation `r^3 L = -L` is essential.  Thus abstract AP
cancellation is complete and is no longer the blocker.

Exact-coordinate matching of those words with placed CAP children accounts
for 107 of the 109 contextual fine-edge terms.  The last two are opposite
traversals of the same concrete `H`-collar `X` segment.  A uniquely strong
`F`-tile placement candidate is known, but neither the paper archive, its
validation program, nor the vendored generator authenticates that collar
choice or gives it a stable incident-side/refinement address.  Entering it as
Lean data now would certify a repository choice, not transcribe authenticated
source data.

The root/all-depth distinction remains essential, but one part of it has now
been repaired.  Every concrete coordinate layer is the exact iterate of
authenticated closed CAP substitution, and inverse scale normalization is
proved to recover the unique root source at every depth.  Consequently the
corrected nonlinear Fold law, additive boundary law, Xi readout, and Mellin
readout are now legal at every normalized depth.  The resulting two-channel
Hilbert state is proved equal to the existing Euler CAP closing current at
every depth.  This does **not** yet construct the required
occurrence-labelled AP one-chain, cocycle evaluation, authenticated
boundary/scale gluing, or an all-depth signed Green telescoping law.

The honest remaining gates are:

1. authenticate the missing physical collar occurrence and its stable
   backtrack/incident-side/refinement address;
2. map that occurrence-labelled trace into the now-proved abstract integral
   AP chain and prove both traces are the same current fibre with opposite
   orientation;
3. use the completed normalized Fold/Mellin/Xi interface and lift the still
   missing AP/Green/gluing data from the root to every finite depth;
4. prove the cellwise boundary/scale gluing law, or obtain an honest residual
   with an explicit exterior term, rather than assume that the measured
   mismatch vanishes;
5. only then telescope, complete, derive forward passivity at Xi zeros, apply
   reflection, construct `NativeXiCriticalLineLaw`, and export RH.

Detailed evidence:

- [`../audit/09_AP_OCCURRENCE_EDGE_INCIDENCE_BLOCKER.md`](../audit/09_AP_OCCURRENCE_EDGE_INCIDENCE_BLOCKER.md)
- [`../audit/10_CANONICAL_ANALYTIC_OCCURRENCE_GREEN_OBSTRUCTION.md`](../audit/10_CANONICAL_ANALYTIC_OCCURRENCE_GREEN_OBSTRUCTION.md)
- [`../audit/11_CAP_DIRECTED_EDGE_CERTIFICATE_WORK.md`](../audit/11_CAP_DIRECTED_EDGE_CERTIFICATE_WORK.md)
- [`../EEPRH/HatHull/CAPAPDirectedWords.lean`](../EEPRH/HatHull/CAPAPDirectedWords.lean)
- [`../EEPRH/HatHull/CAPAPOrientedCellularChains.lean`](../EEPRH/HatHull/CAPAPOrientedCellularChains.lean)
- [`../EEPRH/HatHull/CAPDirectedEdgeCollarAmbiguity.lean`](../EEPRH/HatHull/CAPDirectedEdgeCollarAmbiguity.lean)
- [`../EEPRH/AnalyticEEP/NativeCanonicalEulerAnalyticFoldSignedGreen.lean`](../EEPRH/AnalyticEEP/NativeCanonicalEulerAnalyticFoldSignedGreen.lean)
- [`../EEPRH/AnalyticEEP/NativeCanonicalEulerSameCurrentFoldGreen.lean`](../EEPRH/AnalyticEEP/NativeCanonicalEulerSameCurrentFoldGreen.lean)
- [`../EEPRH/AnalyticEEP/NativeCanonicalEulerCorrectedBoundaryScaleFlux.lean`](../EEPRH/AnalyticEEP/NativeCanonicalEulerCorrectedBoundaryScaleFlux.lean)
- [`../EEPRH/AnalyticEEP/NativeCanonicalEulerCAPNormalizedCoordinates.lean`](../EEPRH/AnalyticEEP/NativeCanonicalEulerCAPNormalizedCoordinates.lean)
- [`../EEPRH/AnalyticEEP/NativeCanonicalEulerNormalizedTileCarrier.lean`](../EEPRH/AnalyticEEP/NativeCanonicalEulerNormalizedTileCarrier.lean)
- [`../EEPRH/AnalyticEEP/NativeCanonicalEulerNormalizedClosingInterface.lean`](../EEPRH/AnalyticEEP/NativeCanonicalEulerNormalizedClosingInterface.lean)
- [`../EEPRH/Tests/NativeCanonicalEulerCorrectedCarrierAxiomAudit.lean`](../EEPRH/Tests/NativeCanonicalEulerCorrectedCarrierAxiomAudit.lean)
- [`../EEPRH/Tests/NativeCanonicalEulerCorrectedCarrierAPIntegrationAudit.lean`](../EEPRH/Tests/NativeCanonicalEulerCorrectedCarrierAPIntegrationAudit.lean)

## 1. Short answer

The working diagnosis is **substantially correct, with one important qualification**.

The project does not need to reprove everything. It already contains major unconditional results in four layers:

1. authenticated Hat/CAP geometry, Fold, refinement, covariance, and recovery;
2. native Euler, theta, Gamma, Mellin, and completed-Xi constructions;
3. positive finite Green mechanics, Perron–Frobenius normalization, analytic tails, and completion; and
4. the final reduction from a native Xi critical-line theorem to Mathlib's `RiemannHypothesis`.

The old analytic carrier was nevertheless too permissive. It allowed arbitrary scalar amplitudes—or arbitrary endpoint currents—to be placed inside an otherwise legal hierarchy. That made it possible to construct:

- a correct geometric Green meter; and
- a correct arithmetic Euler–Mellin meter,

without proving that both meters were reading the **same tile-native current**.

The newest Fold-tangent and proper three-sector results supply the right candidate correction. They show that canonical Fold variations occupy a strict, structured subspace of the old six-port carrier. They do **not yet**, by themselves, connect the completed canonical analytic packet to that sector at every depth or identify its topological readout with genuine AP cocycle evaluation.

The repair is therefore a dependency inversion:

> Construct one canonical, tile-native Euler/CAP current first. Derive its Mellin mode, Xi boundary, Fold tangent, Green detail, AP class, scale transport, and completion only as projections of that one current.

Then reprove only the carrier-dependent bridge. If that finite bridge closes from primitive incidence rules, the already-proved analytic completion and RH suffix can be reused.

## 2. High-level picture

![Why the corrected EEP carrier changes the proof](visuals/corrected_carrier_plan/01_old_vs_corrected_carrier.png)

### Old construction

The old architecture behaved like two accurate instruments attached to two separately supplied pipes:

- the Green instrument measured geometric incidence and positive detail energy;
- the Euler–Mellin instrument measured parameter-weighted arithmetic flow;
- an additional proposition asserted that their readings agreed.

Lean correctly refused to treat that proposition as proved. The old carrier admitted counterexample currents whose geometry was legal but whose scalar amplitudes were arbitrary.

### Corrected construction

The corrected architecture uses one physical pipe:

- every arithmetic role is carried by authenticated Hat/CAP cells;
- Fold and refinement generate the legal current;
- all readouts are projections of that current;
- the finite Green–Euler–Mellin equality is derived cell by cell.

In the river analogy, the repair does not add a law saying that two independently installed flow meters must agree. It installs both meters on the same conserved flow and proves their equality from the junction geometry.

## 3. What the exhaustive audit established

The audit read and reconciled:

| Artifact class | Count |
|---|---:|
| Production analytic Lean modules | 365 |
| Focused Lean tests | 166 |
| Documentation artifacts | 80 |
| Visual route artifacts | 104 |
| **Total** | **715** |

Its central findings are:

- Later waves genuinely solved several earlier gaps whose diagrams still said “TO PROVE.”
- No unconditional theorem of exact type `RiemannHypothesis` exists in the current snapshot.
- All 43 terminal RH theorems still consume at least one unconstructed premise.
- The shortest missing premise is `NativeXiCriticalLineLaw`.
- On the same-current Green route, the first unresolved theorem is the construction of `HasFiniteConditionalGreenEulerMellinIdentification` for the canonical current.
- The later Fold/three-sector work is a real structural advance, but it has not yet been composed with the analytic packet and finite Green theorem in the required direction.

This means the project had not “forgotten” the proved Green, Mellin, or theta theorems. It had failed to make their carrier dependencies coincide. The next implementation should correct that once, at the type level.

## 4. Prior work: reuse, adapt, or reject

### 4.1 Reuse unchanged

| Existing result | Audited status | Role in the corrected proof |
|---|---|---|
| `canonicalEulerAnalyticSource_legal` | Unconditional | Canonical all-strip Euler root source |
| `canonicalEulerAnalyticCurrent` | Unconditional | Candidate completed current |
| `canonicalEulerAnalyticCurrent_boundary` | Unconditional | Xi boundary readout |
| `canonicalEulerAnalyticCurrent_mellin` | Unconditional | Mellin readout |
| `hSourceAddressEquiv` | Unconditional | Ten-slot source addressing |
| Source-addressed Fold and covariance | Unconditional | Local arithmetic plumbing |
| Positive finite conditional Green law | Unconditional | Geometric energy ledger |
| Factor-20 PF normalization | Unconditional | Occurrence/source normalization |
| `canonicalEulerEndpointSector_ne_top` | Unconditional | Proper three-dimensional endpoint sector |
| `endpointOf_canonicalFoldTangent_mem` | Unconditional | Fold tangent lies in that sector |
| `centeredThetaXiCAPComparison_proved` | Unconditional | Theta–Mellin equals centered Xi |
| `transportedNativeXi_eq_eepXi_apply` | Unconditional | Native completed function equals project/classical completed function |
| Theta/CAP tail and completion theorems | Unconditional | Passage from finite depth to completion |
| `riemannHypothesis_of_nativeXiCriticalLine` | Unconditional implication | Final RH export |

The continuous self-adjoint CAP operator, Cayley transform, and fixed-source Weyl theory remain valuable independent checks. The corrected same-current Green route does not need to force them to carry the primary proof.

### 4.2 Adapt before reuse

| Existing object | Why adaptation is required |
|---|---|
| `canonicalEulerAPObservation` | It currently places selected coordinates into a value of type `Hat.H1`; it is not yet proved to be evaluation of an authenticated AP cocycle/path. |
| `canonicalEulerAnalyticCurrent` | Its boundary and Mellin projections are proved, but its finite representatives must be connected to the authenticated Fold tangent and three-sector at every depth. |
| Finite Green bridge | It currently accepts an independently supplied Hilbert `state`; the corrected theorem must derive that state from the canonical patch. |
| Completion layer | It must complete the corrected current and the finite identity together, rather than complete unrelated objects and compare them afterward. |

### 4.3 Do not reuse as proof foundations

- `phaseLegalHierarchy value`, because it admits arbitrary scalar values;
- unrestricted six-port primitive currents;
- a carrier field asserting weighted completion, passivity, zero-mode admission, critical-line centering, or Green–Mellin identification;
- a detail channel defined as the square root of the desired norm defect;
- the disproved identification of the source-separated generator with the existing CAP generator;
- any theorem whose only output is another equivalence to the desired critical-line statement.

## 5. The corrected carrier invariant

The fundamental invariant should be:

> There is one canonical arithmetic-geometric current. Every observable used later in the proof is derived from it, and every legal current is generated by primitive Hat/CAP operations rather than accepted as arbitrary coordinate data.

A conceptual Lean interface is:

```lean
inductive CanonicalEulerCAPPatch (point : SpectralPoint) : ℕ → Type
  | root
      (source : CanonicalEulerRoleSource point)
      (authenticated : AuthenticatedHatCAPRoot source) :
      CanonicalEulerCAPPatch point 0
  | refine
      {n : ℕ}
      (patch : CanonicalEulerCAPPatch point n)
      (step : LegalEulerCAPRefinement patch) :
      CanonicalEulerCAPPatch point (n + 1)
```

The exact implementation may use a subtype or inverse system rather than this literal inductive definition. The non-negotiable rule is that its inhabitants are generated from:

- authenticated Hat/CAP occurrences;
- the ten role/channel addresses;
- orientation and chirality;
- the canonical Euler source;
- Fold and its tangent law;
- AP boundary/coboundary maps;
- substitution and refinement;
- scale memory; and
- recovery.

It must **not** contain fields for the conclusion we hope to derive.

The following become functions, not independent inputs:

```lean
visibleMellin     : CanonicalEulerCAPPatch point n → SpectralHatHilbert
outerBoundary    : CanonicalEulerCAPPatch point n → PhaseScalar
occurrenceDetail : CanonicalEulerCAPPatch point n → DetailCarrier
endpointJet      : CanonicalEulerCAPPatch point n → CanonicalEulerEndpoint
apPath           : CanonicalEulerCAPPatch point n → AuthenticatedAPPath
apClass          : CanonicalEulerCAPPatch point n → Hat.H1 PhaseScalar
scaleTransfer    : CanonicalEulerCAPPatch point n → ScaleTransferData
```

## 6. Base current versus Fold tangent

This distinction prevents a subtle repetition of the old error.

The proper three-sector is a space of **variations**. It is not a statement that the raw five-role Euler values themselves lie in a three-dimensional space.

The correct chain is:

1. construct the base canonical Euler/CAP patch;
2. linearize its Fold/refinement action;
3. obtain the endpoint jet of that variation;
4. prove it is definitionally or propositionally equal to
   `endpointOfFoldVariation (canonicalFoldTangent ...)`;
5. apply `endpointOf_canonicalFoldTangent_mem`;
6. prove this sector membership is preserved by refinement and completion.

The old arbitrary six-port countermodel must fail to inhabit this generated carrier. That is an early regression test, not a late philosophical claim.

## 7. Authenticate the AP/H¹ observation

The abstract AP part is now complete: ordered words, the integral oriented
chain square, and its Xi-Fourier image are proved.  The remaining distinction
is physical occurrence ownership.  The current theorem
`canonicalEulerAPObservation_separates_sector` proves a useful coordinate
fact, but the corrected proof still needs the stronger geometric statement
that those coordinates evaluate the occurrence-labelled trace of the same
canonical tile current.

Target shape:

```lean
theorem canonicalAPObservation_eq_cocycleEvaluation
    (patch : CanonicalEulerCAPPatch point n) :
    canonicalEulerAPObservation patch.endpointJet =
      actualAPCocycleEvaluation patch.apPath
```

Then prove:

1. `actualAPCocycleEvaluation` is injective on the derived three-sector;
2. refinement preserves the sector;
3. AP evaluation commutes with refinement;
4. the canonical endpoint jet remains in the sector at every depth; and
5. completion preserves its class.

If genuine AP evaluation is not injective on this sector, add an independently authenticated observable. Do not revive the globally impossible six-to-five compression.

## 8. Same-current projection theorems

Before inspecting any zero, prove for every point and finite depth:

```lean
theorem canonicalPatch_outerBoundary
    (point : SpectralPoint) (n : ℕ) :
    outerBoundary (canonicalPatch point n) =
      nativeXiEEP point.1 point.2

theorem canonicalPatch_visibleMellin
    (point : SpectralPoint) (n : ℕ) :
    visibleMellin (canonicalPatch point n) =
      pairedMellinHatMode point.1 point.2

theorem canonicalPatch_visibleMellin_ne_zero
    (point : SpectralPoint) (n : ℕ) :
    visibleMellin (canonicalPatch point n) ≠ 0
```

Also prove a single provenance theorem recording that boundary, Mellin, Green detail, endpoint jet, AP path, and scale memory are projections of the same `canonicalPatch point n`.

This provenance theorem is the formal version of “the tile is the atomic unit.”

## 9. The seven-gate Lean roadmap

![From the corrected tile-native carrier to an unconditional Lean theorem](visuals/corrected_carrier_plan/02_seven_gate_lean_roadmap-v2.png)

| Gate | Work | Status entering this plan | Exit criterion |
|---|---|---|---|
| 1. Authenticated atoms | Hat/CAP occurrences, ten addresses, chirality | Reusable | Imported without new axioms |
| 2. Canonical Euler root | Build the all-strip Euler source in the carrier | Mostly reusable | Exists for every parameter |
| 3. Fold jet + AP sector | Derive tangent; authenticate H¹ observation | Abstract AP chain complete; physical occurrence trace missing | Same-current occurrence evaluation, refinement stable |
| 4. Same-current projections | Derive Xi, Mellin, Green, endpoint, AP data | To integrate | One provenance theorem |
| 5. Finite identity | Prove Green–Euler–Mellin match cell by cell | **Decisive new gate** | Residual is proved zero or equals an explicit exterior boundary term |
| 6. Telescope + complete | Cancel internal seams and pass to limit | Infrastructure reusable | Premise-free completed Green law |
| 7. Zero + reflection | Forward passivity, reflection, critical line, RH | Conditional suffix reusable | Closed theorem `RiemannHypothesis` |

## 10. The decisive finite theorem

This gate must be attempted **before** more analytic completion work.

The existing target is:

```lean
theorem canonicalFiniteGreenEulerMellinIdentification
    (cutoff : ℕ) (point : SpectralPoint) :
    HasFiniteConditionalGreenEulerMellinIdentification
      cutoff point
      (visibleMellin (canonicalPatch point cutoff)) := by
  ...
```

Expanded, the existing equality has the form

\[
20\,G_{N}(s)+\Sigma_{N}(s)
=R_{N}\!\left(s,\mathsf{visibleMellin}(P_{s,N})\right),
\]

where:

- \(P_{s,N}\) is the canonical finite tile current;
- \(G_N\) is the proved source-conditional Green energy;
- \(\Sigma_N\) is the proved PF normalization seam; and
- \(R_N\) is the Euler–Mellin source-facing detail radicand.

If the correct cell calculation produces a separate exterior term \(B_N(s)\), do not discard it. First prove the stronger honest ledger

\[
20\,G_N(s)+\Sigma_N(s)
=R_N(s)+B_N(s),
\]

then prove that \(B_N\) is exactly the external Xi-boundary contribution. It may be set to zero only after a Xi-zero hypothesis is introduced in the final deduction. If the existing `conditionalPFNormalizationSeam` already includes this reservoir, prove that equivalence explicitly.

### Intended finite proof

1. Unfold the canonical ten-slot role current.
2. Rewrite by the proved Fold and covariance identities.
3. Apply the proved finite conditional Green/Pythagorean identity.
4. Rewrite occurrence detail using the proved factor-20 PF normalization.
5. Apply the canonical role identities on the same current:

   \[
   c=a\,p,
   \qquad
   b=o+c.
   \]

6. Rewrite the source-facing Euler–Mellin radicand as a projection of that current.
7. Cancel internal AP/CAP incidences in opposite orientations.
8. Isolate any surviving exterior boundary reservoir.
9. Normalize both sides to the same endpoint ordering.
10. Close the finite symbolic equality without using `hzero`, passivity, centeredness, `NativeXiCriticalLineLaw`, or division by Xi.

The regression theorem should be a direct equality:

```lean
theorem canonicalFiniteResidual_eq_zero
    (cutoff : ℕ) (point : SpectralPoint) :
    canonicalFiniteEulerHatMellinResidual cutoff point = 0 := by
  ...
```

An equivalence

```lean
canonicalFiniteEulerHatMellinResidual cutoff point = 0 ↔
  HasFiniteConditionalGreenEulerMellinIdentification ...
```

does not close the gate; that classification is already proved.

## 11. Stop/go rule after the finite calculation

The finite residual determines whether this route is viable.

| Normal form of the residual | Meaning | Action |
|---|---|---|
| Exactly zero | Corrected carrier supplies the missing bridge | Proceed to completion |
| Exact external Xi-boundary term | Promising non-circular factorization | Carry it through completion; set it to zero only at a Xi zero |
| Nonzero internal Fold/AP term | Carrier or routing still mismatched | Repair finite typing; do not enter limits |
| Desired norm defect or centeredness | Circular definition | Reject the construction |
| Arbitrary free endpoint coordinate | Old carrier freedom survived | Tighten generated legality |
| Nonuniform cutoff error | Genuine analytic issue | Prove an estimate after the finite identity is correct |

This is why the plan can be scientifically decisive even if the proposed theorem fails: it produces an explicit finite obstruction instead of another conditional RH wrapper.

## 12. Refinement, telescoping, and completion

Only after Gate 5 passes:

1. prove `canonicalPatch` refinement coherence;
2. prove that every same-current projection commutes with refinement;
3. prove that the finite Green ledger commutes with refinement;
4. telescope all paired internal seams;
5. retain the exterior Xi-boundary term;
6. reuse the already-proved theta/CAP tail estimates;
7. construct the inverse-limit current;
8. pass the finite identity through the limit; and
9. obtain a completed, premise-free, same-current Green theorem.

Target shape:

```lean
theorem completedCanonicalSameCurrentGreen
    (point : SpectralPoint) :
    CompletedCanonicalGreenLedger
      (canonicalCompletedCurrent point) := by
  ...
```

The theorem must not receive `hidentify`, `EEPForwardAdmission`, weighted completion, graph admission, endpoint admission, or a critical-line hypothesis.

## 13. Final RH deduction

At a native Xi zero \(s=(\sigma,\tau)\):

1. `canonicalPatch_outerBoundary` identifies the exterior boundary with `nativeXiEEP σ τ`;
2. the zero closes that exterior boundary;
3. completed positive Green gives forward passivity;
4. `canonicalPatch_visibleMellin_ne_zero` prevents the zero-vector escape;
5. forward passivity yields \(\sigma\le \tfrac12\);
6. the already-proved reflection/chiral symmetry yields \(\sigma\ge\tfrac12\);
7. therefore \(\sigma=\tfrac12\); and
8. the existing native-to-classical reduction yields Mathlib's RH.

Final targets:

```lean
theorem canonical_nativeXiCriticalLineLaw :
    NativeXiCriticalLineLaw := by
  intro sigma tau hzero
  -- same-current completed Green
  -- forward inequality
  -- reflection

theorem eep_riemannHypothesis : RiemannHypothesis :=
  riemannHypothesis_of_nativeXiCriticalLine
    canonical_nativeXiCriticalLineLaw
```

## 14. Non-circular acceptance tests

![Non-circular acceptance tests for the repaired EEP](visuals/corrected_carrier_plan/03_non_circular_acceptance_tests.png)

The implementation is accepted only if all of these pass:

1. The canonical carrier is constructed for every parameter, not only at zeros.
2. Its definition contains no critical-line, passivity, admission, or weighted-completion field.
3. The old strict-right arbitrary-current countermodel does not inhabit it.
4. Mellin and boundary are projections of the same tile current.
5. The three-sector is derived from the actual Fold tangent.
6. `Hat.H1` is obtained by genuine AP cocycle evaluation.
7. The finite identity is proved before any zero hypothesis.
8. No division by Xi occurs.
9. No detail channel is manufactured from the desired defect.
10. The finite residual is proved zero—or factored through an explicit exterior boundary—not merely made equivalent to the desired predicate.
11. Reflection is used only after forward passivity is independently established.
12. The final theorem receives no RH-strength premise.
13. `#print axioms eep_riemannHypothesis` contains only accepted foundational axioms.
14. There is no `sorry`, `admit`, project `axiom`, hidden structure field, or million-state search.

## 15. Low-level implementation waves

The proposed module names are intentionally new so the repaired route cannot silently import a conditional wrapper from an older route.

### Wave A — Carrier and provenance

**Proposed module:** `EEPRH/AnalyticEEP/NativeCanonicalEulerTileCarrier.lean`

Tasks:

- define the generated finite carrier;
- embed authenticated Hat/CAP occurrences and ten-slot addresses;
- construct the canonical Euler root for every spectral point;
- define legal refinement;
- derive boundary, Mellin, detail, endpoint, AP path, and memory projections;
- prove the old arbitrary-current countermodel cannot be embedded.

Exit test: one finite current owns every later observable.

### Wave B — Fold jet and topological authentication

**Proposed modules:**

- `NativeCanonicalEulerFoldJet.lean`
- `NativeCanonicalEulerAPCocycle.lean`

Tasks:

- linearize the canonical Fold/refinement law;
- identify the derived endpoint with `canonicalFoldTangent`;
- inherit proper-sector membership;
- define actual AP path/cocycle evaluation;
- prove equality with the three-coordinate observation;
- prove separation and refinement stability.

Exit test: no freely assigned endpoint or fake H¹ coordinate remains.

### Wave C — Same-current analytic projections

**Proposed module:** `NativeCanonicalEulerSameCurrentProjections.lean`

Tasks:

- connect the finite carrier to the canonical analytic packet;
- prove Xi boundary and Mellin projection theorems;
- prove nonvanishing of the visible mode;
- prove the provenance theorem for all projections.

Exit test: the Green and Mellin expressions are definitionally tied to the same patch.

### Wave D — Decisive finite identity

**Proposed module:** `NativeCanonicalFiniteGreenEulerMellin.lean`

Tasks:

- calculate the finite residual;
- prove cellwise cancellation;
- prove the factor-20 normalization rewrite;
- isolate the exterior boundary;
- prove the direct residual theorem;
- bridge to the existing finite identification predicate only afterward.

Exit test: direct equality, no premise, no zero hypothesis.

**Hard stop:** if Wave D produces a nonzero internal residual, do not proceed to completion. Record the counterexample and revise the carrier or abandon this route.

### Wave E — Completion

**Proposed module:** `NativeCanonicalCompletedGreenEulerMellin.lean`

Tasks:

- prove refinement compatibility;
- telescope internal seams;
- reuse existing analytic tail theorems;
- construct the completed current;
- pass the Green identity through the limit.

Exit test: premise-free completed same-current Green theorem.

### Wave F — RH export and adversarial audit

**Proposed modules:**

- `NativeCanonicalXiCriticalLine.lean`
- `NativeUnconditionalRiemannHypothesis.lean`

Tasks:

- derive forward passivity at native Xi zeros;
- apply reflection;
- construct `NativeXiCriticalLineLaw`;
- export `RiemannHypothesis`;
- run `#print axioms`;
- rerun the terminal-premise and countermodel audits.

Exit test: a closed theorem of exact type `RiemannHypothesis` with no project-specific premise.

## 16. Definition of done

The route is complete only when all four statements are true:

1. Lean contains

   ```lean
   theorem eep_riemannHypothesis : RiemannHypothesis := by
     ...
   ```

   with no theorem parameters.

2. Its dependency graph contains no premise definitionally or propositionally equivalent to `NativeXiCriticalLineLaw`.

3. The corrected carrier is generated from primitive Hat/CAP/Euler data and excludes the audited strict-right arbitrary-current countermodel.

4. The finite Green–Euler–Mellin identity is a direct theorem about one canonical current, proved before zeros or completion.

Until those conditions hold, the correct description remains:

> a substantial unconditional EEP/Hat/CAP/theta/Xi development and an exact conditional reduction to RH, with a sharply specified carrier-repair route to test.

## 17. Expected result of this plan

This plan is intentionally stronger than “try another equivalent form of admission.” It tests whether the latest Fold/three-sector structure truly repairs the old carrier.

- **If the finite residual closes:** most earlier results compose, and only refinement/completion plus the already-proved RH suffix remain.
- **If it factors through the exterior Xi boundary:** the route can remain non-circular by carrying that term to the final zero argument.
- **If a nonzero internal residual remains:** the corrected carrier still does not force the desired arithmetic–geometry identity, and Lean will provide an explicit obstruction.

The plan therefore does not presume RH. It creates the shortest non-circular experiment capable of turning the newest carrier results into an unconditional proof—or proving precisely why they do not.

## 18. Primary audit references

- [`../audit/FINAL_VERDICT.md`](../audit/FINAL_VERDICT.md)
- [`../audit/02_DEPENDENCY_CLOSURE.md`](../audit/02_DEPENDENCY_CLOSURE.md)
- [`../audit/03_ASSUMPTION_LEDGER.md`](../audit/03_ASSUMPTION_LEDGER.md)
- [`../audit/04_GEOMETRY_AUTHENTICATION.md`](../audit/04_GEOMETRY_AUTHENTICATION.md)
- [`../audit/05_ANALYTIC_OPERATOR_REVIEW.md`](../audit/05_ANALYTIC_OPERATOR_REVIEW.md)
- [`../audit/06_ROUTE_GENEALOGY.md`](../audit/06_ROUTE_GENEALOGY.md)
- [`../audit/07_ADVERSARIAL_RECONSTRUCTION.md`](../audit/07_ADVERSARIAL_RECONSTRUCTION.md)

The exact prompts used to generate the three roadmap visuals are recorded in
[`visuals/corrected_carrier_plan/IMAGE_PROMPTS.md`](visuals/corrected_carrier_plan/IMAGE_PROMPTS.md).
