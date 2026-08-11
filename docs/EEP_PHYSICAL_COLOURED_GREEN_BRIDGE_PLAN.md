# The physical role/scale-coloured Green bridge

**Status:** execution in progress; the algebraic phase-5 occurrence bridge and
the exact critical-line suffix are now proved, while the carrier-specific
positive finite Green--Stokes law is not yet proved  
**Checkpoint date:** 9 August 2026  
**Scope:** corrected tile-native carrier to a premise-free
`NativeXiCriticalLineLaw`, then Mathlib's `RiemannHypothesis`

For the expanded completed-versus-missing map and the exact intended Lean
proof, see
[`EEP_FINAL_FINITE_GREEN_STOKES_PROOF_BLUEPRINT.md`](EEP_FINAL_FINITE_GREEN_STOKES_PROOF_BLUEPRINT.md).

## 1. Executive answer

The project has now proved substantially more than the earlier completion
ledger recorded.  In particular, it is no longer accurate to say that the
missing task is simply to find the two absent middle-edge occurrences.

The corrected state of the project is:

1. one canonical tile-native Euler current exists;
2. normalized decoding recovers that same current at every hierarchy depth;
3. Mellin, Xi, Fold tangent, scale detail, and signed Green data are all
   projections of that one current;
4. the ordered and integral AP chain laws are proved;
5. a transparent phase-5 EEP collar convention accounts for all 109
   contextual edge terms;
6. an exact 15-state pointed-polygon seam automaton proves persistent
   refinement of the selected algebraic seam; and
7. the role/scale-coloured chain and its exact Green defect are proved.
8. the formerly abstract role/scale occurrence interface is now inhabited by
   the exact phase-5 pointed-polygon recurrence; and
9. Lean proves that nonnegative corrected coloured flux at every native Xi
   zero is equivalent to the native critical-line law and implies Mathlib RH.

What is not yet proved is one **physical-coloured Green bridge** with two
inseparable layers:

- the algebraic phase-5 seam must be realized as a genuine legal collared
  Hat/fractile occurrence whose refinement agrees with the ordered AP edge
  substitution; and
- the role/scale currents on that physical seam must satisfy a finite
  **positive** Green--Stokes identity: the corrected mismatch must equal a
  genuine nonnegative CAP detail energy, an external term factoring through
  the completed Xi boundary, and a telescoping collar-storage difference.

The second layer is the load-bearing theorem.  A direct Lean countermodel now
also proves that occurrence ownership and refinement stability alone do not
force the sign of an arbitrary Green local coefficient.  Merely declaring the two ports
to be glued, or asserting nonnegativity at Xi zeros, would insert a statement
with critical-line strength.  The positive identity must instead be derived
from a finite incidence calculation **before any zero is assumed**.

![Current proved checkpoint](visuals/physical_coloured_green_bridge/01_proved_corrected_carrier.png)

## 2. Why this sounds like work already done

It sounds familiar because each side of the final bridge has already been
constructed separately.  The unresolved issue is their typed composition.

| Earlier construction | What it genuinely proves | What it deliberately forgets |
|---|---|---|
| Corrected normalized carrier | One legal Euler source at every depth | A physical placed AP collar occurrence |
| Same-current Fold/Green | Exact signed scale flux on that carrier | Which physical directed edge owns each port |
| Ordered/integral AP chain | Exact oriented substitution and `partial_2 S_2 = S_1 partial_2` | Arithmetic role and scale/return colour |
| Phase-5 109-term convention | A complete finite owner table | Physical Hat-hull/fractile realization |
| 15-state pair automaton | Exact persistent pointed-polygon contact | Equality with the full fractile edge substitution |
| Role/scale-coloured chain | The two middle traversals remain distinct and yield the exact Green defect | An authenticated physical owner and a theorem making the defect an exterior Xi boundary |

The old routes repeatedly identified two of these columns at a time.  The new
route must construct one dependent object carrying all of them at once:

\[
\boxed{
\text{placed occurrence}
\times \text{directed AP side}
\times \text{Euler role}
\times \text{scale/return colour}
\times \text{carrier current}
\times \text{refinement address}.
}
\]

That is the precise sense in which the carrier repair changes the proof.  It
does not discard the prior Green, Mellin, theta, or AP work.  It prevents them
from being applied to different implicit carriers.

## 3. What Lean already proves

### 3.1 Corrected all-depth carrier

The following are closed theorems in
[`NativeCanonicalEulerNormalizedTileCarrier.lean`](../EEPRH/AnalyticEEP/NativeCanonicalEulerNormalizedTileCarrier.lean):

- `normalizedSourceAt_eq_rootSource`;
- `normalizedSourceAt_legal`;
- `normalizedSourceAt_collar_fold`;
- `normalizedSourceAt_boundary_sum`;
- `normalizedSourceAt_boundary`;
- `normalizedSourceAt_mellin`; and
- `normalizedAllDepthCarrier`.

Thus the normalized hierarchy does not contain arbitrary scalar amplitudes.
Every depth decodes to the unique root Euler source, with Fold and boundary
legality preserved.

### 3.2 Same-current analytic and Green data

[`NativeCanonicalEulerSameCurrentFoldGreen.lean`](../EEPRH/AnalyticEEP/NativeCanonicalEulerSameCurrentFoldGreen.lean)
proves, among other results:

- `completedCurrent_mellin_eq_carrierMellinSource`;
- `completedCurrent_boundary_eq_carrierBoundarySource`;
- `carrierMellinSource_eq_pairedMellinIntegral`;
- `carrierBoundarySource_eq_nativeXiEEP`;
- `carrierScaleFiniteDifferenceTangent_legal`;
- `carrierFoldScaleCollarGreenIdentity`;
- `carrierFoldScaleCollarHasAugmentedLosslessBalance`; and
- `sameCurrentFoldGreenProvenance`.

These eliminate the old cross-carrier ambiguity: Mellin, Xi, Fold variation,
and Green flux are read from one generated carrier.

### 3.3 The exact unresolved flux

[`NativeCanonicalEulerCorrectedBoundaryScaleFlux.lean`](../EEPRH/AnalyticEEP/NativeCanonicalEulerCorrectedBoundaryScaleFlux.lean)
constructs the measured mismatch

\[
D(s)
=2m(s)(1-m(s))\,\lVert C_s\rVert^2
-2\lVert B_s\rVert^2,
\]

where:

- `m(s)` is the hierarchy multiplier;
- `C_s` is the corrected Fold collar mode; and
- `B_s` is the boundary-return mode, proved equal to the native Xi mode.

The exact Lean theorems are:

- `correctedBoundaryScaleFluxMismatch_eq_gluedFlux`;
- `correctedBoundaryScaleFluxMismatch_eq`;
- `correctedBoundaryScaleFluxMismatch_of_nativeXiEEP_eq_zero`; and
- `correctedBoundaryScaleFluxMismatch_eq_zero_iff_factor_eq_zero`.

At a native Xi zero, Lean therefore proves

\[
D(s)=2m(s)(1-m(s))\,\lVert C_s\rVert^2.
\]

It does **not** prove `D(s)=0`.

### 3.4 Ordered, integral, and Fourier AP chains

[`CAPAPDirectedWords.lean`](../EEPRH/HatHull/CAPAPDirectedWords.lean)
proves the ordered words, their matrix abelianizations, the formal middle
backtrack `[-X,+X]`, and the ordered chain square.

[`CAPAPOrientedCellularChains.lean`](../EEPRH/HatHull/CAPAPOrientedCellularChains.lean)
lifts this to a 27-edge/24-face integral carrier and proves

\[
\partial_2 S_2=S_1\partial_2,
\]

together with the Xi-Fourier projections.  In the uncoloured chain,
`[-X,+X]` is exactly zero.

### 3.5 Complete algebraic collar data

[`CAPEEPPhase5CollarConvention.lean`](../EEPRH/HatHull/CAPEEPPhase5CollarConvention.lean)
supplies a transparent phase-5 EEP convention and proves:

- every one of the 109 contextual fine terms has an owner;
- every owner side matches exactly;
- the census is `107` official, `1` chosen positive, `1` chosen reverse;
- all contextual walks close; and
- forgetting ownership recovers the existing ordered words.

[`CAPDirectedEdgePairRefinement.lean`](../EEPRH/HatHull/CAPDirectedEdgePairRefinement.lean)
then proves a finite 15-state normalized contact carrier and exact persistent
F/H `X`-seam addresses.  For the selected phase 5, the address is

\[
(F0,H2),(F4,H0),(F4,H0),\ldots.
\]

This is a real finite algebraic refinement theorem, not a million-state
search.  Its explicit boundary is the still-uninhabited
`CAPDirectedEdgePairPhysicalCrosswalk`: exact endpoint contact has not yet
been promoted to a physical Hat/fractile collar theorem.

### 3.6 Role/scale-coloured defect

[`NativeCanonicalEulerRoleScaleColouredOccurrenceGreen.lean`](../EEPRH/AnalyticEEP/NativeCanonicalEulerRoleScaleColouredOccurrenceGreen.lean)
uses 54 generators: the 27 oriented AP generators crossed with the two roles
`scale` and `boundaryReturn`.

It proves:

- the coloured middle boundary is nonzero;
- forgetting the two colours recovers the zero integral backtrack;
- its Green pairing is exactly the corrected carrier mismatch; and
- at a Xi zero, only the scale term remains.

This is the cleanest diagnosis of the gap:

> Geometry says the two traversals are opposite.  Green theory additionally
> asks what current each traversal carries.  Erasing that colour cancels the
> edge but also erases the quantity whose sign selects the critical line.

### 3.7 Phase-5 algebraic occurrence bridge and exact suffix

[`NativeCanonicalEulerPhase5AlgebraicCollarBridge.lean`](../EEPRH/AnalyticEEP/NativeCanonicalEulerPhase5AlgebraicCollarBridge.lean)
constructs a closed inhabitant of
`HMiddleRoleScaleOccurrenceCertificate` from the exact phase-5 owner table
and the recurrent pointed-polygon pair orbit.  No Xi zero or critical-line
premise occurs in that construction.

[`NativeCanonicalEulerColouredGreenSelectionBoundary.lean`](../EEPRH/AnalyticEEP/NativeCanonicalEulerColouredGreenSelectionBoundary.lean)
now proves:

- the corrected collar source and its faithful Hilbert mode are nonzero at a
  native Xi zero;
- corrected coloured Green nonnegativity at a zero implies `m <= 1` and
  `sigma <= 1/2`;
- reflection supplies the reverse inequality; and
- `EveryNativeXiZeroHasNonnegativeCorrectedColouredGreen` is equivalent to
  `NativeXiCriticalLineLaw` and conditionally yields Mathlib RH.

[`NativeCanonicalEulerPhase5SameCurrentTrace.lean`](../EEPRH/AnalyticEEP/NativeCanonicalEulerPhase5SameCurrentTrace.lean)
also completes the algebraic part of Wave 2: at every normalized hierarchy
depth, the scale occurrence reads the canonical collar mode, the return
occurrence reads the canonical Xi boundary mode, both readings are invariant
under refinement, and both occurrence addresses remain stable.  The remaining
qualification is physical/fractile realization and the positive cell law,
not cross-carrier bookkeeping.

Finally,
[`NativeCanonicalEulerPhase5IncidencePositivityBoundary.lean`](../EEPRH/AnalyticEEP/NativeCanonicalEulerPhase5IncidencePositivityBoundary.lean)
constructs a one-dimensional negative Green local coefficient compatible
with the same combinatorial occurrence certificate.  This proves that the
remaining sign cannot follow from ownership/refinement data alone: it must
come from the canonical Euler current's positive cell metric and a finite
Green--Stokes calculation.

[`NativeCanonicalEulerPhysicalColouredGreenFiniteInterface.lean`](../EEPRH/AnalyticEEP/NativeCanonicalEulerPhysicalColouredGreenFiniteInterface.lean)
packages the exact finite acceptance interface: nonnegative finite bulk
energy, an exact finite identity, and a residual which becomes arbitrarily
small at a closed native-Xi boundary.  Lean proves directly—by an elementary
epsilon argument—that any constructor of this interface supplies the global
sign and hence RH.  The focused axiom audit in
[`NativeCanonicalEulerPhysicalColouredGreenBridgeAudit.lean`](../EEPRH/Tests/NativeCanonicalEulerPhysicalColouredGreenBridgeAudit.lean)
reports only `propext`, `Classical.choice`, and `Quot.sound` on this terminal
suffix; route-critical finite checks no longer introduce `native_decide`
trust axioms.

## 4. Physical intuition

Imagine one seam with two meters attached:

- the `+X` traversal carries hierarchy-scale memory;
- the `-X` traversal carries the exterior boundary return.

If the arrows are viewed only as an unlabelled topological chain, they cancel.
But their Green fluxes are

\[
\mathcal F_{\mathrm{scale}}
=2m(1-m)\lVert C\rVert^2,
\qquad
\mathcal F_{\mathrm{return}}
=2\lVert B\rVert^2.
\]

Opposite arrows do not imply equal meter readings.  A physical local law must
show how the one tile current routes energy between those two ports.  The
desired positive Green--Stokes theorem says that the oriented difference is
accounted for by:

1. a genuine nonnegative local CAP detail energy;
2. the exposed Xi boundary; and
3. finite hierarchy storage that telescopes between adjacent collars.

No unexplained energy may disappear in the completed hierarchy.

![Exact remaining bridge](visuals/physical_coloured_green_bridge/02_exact_bridge_to_attempt.png)

## 5. The exact construction plan

### Wave 1 — Construct the physical collared EEP subhull

Create `CAPEEPPhysicalRoleScaleCollar.lean`.

Define a finite collared state whose data are not supplied as proof fields:

```lean
structure EEPPhysicalCollaredOccurrence where
  owner          : CAPPlacedMeta
  sideIndex      : Fin (boundaryLength owner.kind)
  directedLetter : APDirectedEdgeLetter
  eulerRole      : EulerCAPCellKind
  seamRole       : RoleScaleSeamRole
  address        : CAPFHAddressStep
```

The concrete constructor must be computed from:

- `phase5EEPHMiddleCollarConvention`;
- `contextualCollarOwner?`;
- the exact pointed-pair contact ledger; and
- `hMiddlePairAddress`.

Then prove, rather than assume:

```lean
theorem canonicalPhysicalCollar_seed_legal : ...
theorem canonicalPhysicalCollar_no_overlap : ...
theorem canonicalPhysicalCollar_opposite_sides : ...
theorem canonicalPhysicalCollar_refine_commutes : ...
theorem canonicalPhysicalCollar_forget_eq_orderedAPTrace : ...
```

The first hard gate is `seed_legal`: the chosen extra F/H collar must be
shown to occur in a legal Hat/CAP patch, with compatible interiors and local
matching.  Exact endpoint coincidence is not enough.

The second hard gate is the fractile crosswalk: polygon-side refinement must
be shown to implement the full ordered contracted AP edge word, not merely a
persistent single contact.

An acceptable construction may define the phase-5 collared system as an EEP
substitution convention, but it must still prove:

1. every finite collared supertile is legal;
2. refinement preserves the collar labels;
3. the finite tower is compatible; and
4. its inverse-limit hull is nonempty and forgets to a legal Hat hull.

No Xi, Mellin, zero, passivity, or critical-line statement may occur in these
definitions or proofs.

### Wave 2 — Attach the canonical current to the physical occurrences

Create `NativeCanonicalEulerPhysicalRoleScaleTrace.lean`.

Define the depth-`n` trace only from the physical collared occurrence and the
normalized canonical carrier:

```lean
def canonicalPhysicalRoleScaleTrace
    (carrier : CanonicalEulerTileCarrier sigma tau)
    (depth : ℕ) :
    Finset (EEPPhysicalCollaredOccurrence × SpectralHatHilbert)
```

Prove:

```lean
theorem physicalTrace_normalized_depth ...
theorem physicalTrace_refine_commutes ...
theorem physicalTrace_scale_projection_eq_carrierScalePort ...
theorem physicalTrace_return_projection_eq_carrierBoundaryReturnPort ...
theorem physicalTrace_forget_eq_integralAPChain ...
```

The key typing rule is:

> `scale` and `boundaryReturn` are determined by the authenticated source
> address and Fold branch.  They are not freely attached labels.

This proves that the two Green meters read two projections of one physical
tile current.

### Wave 3 — Perform the decisive finite symbolic calculation first

Create `NativeCanonicalEulerPhysicalColouredFiniteGreen.lean`.

Before proving any completion theorem, compute the finite Green residual on
the 109-term/15-state carrier.  Work first with symbolic legal source values

\[
M, W, N, C=WM, B=N+C, m>0,
\]

rather than substituting a Xi zero.

Define:

```lean
def finitePhysicalColouredGreenDefect
    (depth : ℕ) (source : LegalEulerSource) : ℝ

def finitePositiveCAPEnergy
    (depth : ℕ) (source : LegalEulerSource) : ℝ

def finiteExteriorXiTerm
    (depth : ℕ) (source : LegalEulerSource) : ℝ

def finiteCollarStorage
    (depth : ℕ) (source : LegalEulerSource) : ℝ
```

The target theorem is schematically

\[
\boxed{
D_N(s)
=Q_N(s)+E_{\Xi,N}(s)
+\Phi_{N+1}(s)-\Phi_N(s).
}
\]

Here `Q_N(s)` must be an independently defined sum or Gram form of local CAP
detail currents, together with a proved theorem `0 <= Q_N(s)`.

In Lean:

```lean
theorem oneCellPhysicalColouredGreenStokes ...

theorem finitePhysicalColouredGreenStokes
    (carrier : CanonicalEulerTileCarrier sigma tau)
    (depth : ℕ) :
    correctedBoundaryScaleFluxMismatch carrier =
      finitePositiveCAPEnergy depth carrier +
      finiteExteriorXiTerm depth carrier +
      finiteCollarStorage (depth + 1) carrier -
      finiteCollarStorage depth carrier := by
  ...
```

The exact signs and normalization must be outputs of the cell calculation,
not chosen to make the displayed identity true.

#### The mandatory early factorization test

Reduce the calculated residual using only:

- the finite incidence table;
- the Fold relations `C = W*M` and `B = N+C`;
- chirality/orientation;
- refinement; and
- the proved AP chain relations.

Then test whether its non-telescoping part splits into a proved nonnegative
Gram/detail form plus an external term that factors through the boundary `B`.

This gives a sharp go/no-go result:

- **Pass:** the residual is `Q_N + E_{Xi,N}` with `Q_N >= 0`, while the
  exterior term vanishes when the Xi boundary closes.  Continue to Wave 4.
- **Fail:** the remaining interior form is indefinite, or its asserted
  positivity uses critical-line information.  This particular physical
  collar does not prove RH; do not disguise the remainder as a passivity axiom.

This finite factorization is the first task to run after the physical trace
exists.  It prevents another long analytic detour around a local
incompatibility.

### Wave 4 — Telescope and complete

Create `NativeCanonicalEulerPhysicalColouredGreenCompletion.lean`.

Use the finite theorem to prove:

1. internal coloured seams cancel pairwise;
2. collar storage telescopes across depths;
3. normalized source recovery keeps the current fixed;
4. the two outer theta/CAP tails tend to zero; and
5. the completed external trace is the already-proved `nativeXiEEP` mode.

The completed target is a positivity theorem, not equality of the two ports:

```lean
theorem completedPhysicalColouredGreen_nonneg_of_nativeXi_zero
    (carrier : CanonicalEulerTileCarrier sigma tau)
    (hzero : nativeXiEEP sigma tau = 0) :
    0 <= correctedBoundaryScaleFluxMismatch carrier := by
  ...
```

Existing analytic convergence, theta/Mellin continuation, normalized carrier,
and tail results should be reused here.  They should not be reconstructed.

### Wave 5 — Close the exact native critical-line theorem

At a native Xi zero:

1. completed positive Green--Stokes gives `0 <= D(s)`;
2. the existing zero normal form gives

   \[
   0\le 2m(s)(1-m(s))\lVert C_s\rVert^2;
   \]

3. `m(s)>0` is already proved;
4. from `B_s=N+C_s=0` and `N=1/2`, prove `C_s=-1/2`, hence
   `C_s \ne 0` and its faithful trace mode is nonzero;
5. therefore `m(s)<=1`, so `sigma<=1/2`;
6. apply the same result to the reflected Xi zero, obtaining
   `1-sigma<=1/2`, hence `sigma>=1/2`;
7. conclude `sigma=1/2`.

The only small new suffix lemma expected is the explicit nonzero-collar
lemma at a Xi zero.  It is elementary compared with Wave 3.  The needed Xi
reflection and native-Xi-to-Mathlib-RH reduction are already proved.

Construct the premise-free terminal theorem:

```lean
theorem canonicalPhysicalNativeXiCriticalLine :
    NativeXiCriticalLineLaw := by
  intro sigma tau hzero
  ...

theorem eep_riemannHypothesis : RiemannHypothesis :=
  riemannHypothesis_of_nativeXiCriticalLine
    canonicalPhysicalNativeXiCriticalLine
```

The last line is already supported by
[`NativeRiemannReduction.lean`](../EEPRH/AnalyticEEP/NativeRiemannReduction.lean).
The one-sided positive ledger is therefore sufficient; proving the stronger
flux equality would add an unnecessary and potentially false requirement.

## 6. Non-circular acceptance tests

The final route is acceptable only if all of the following hold.

| Test | Required result |
|---|---|
| Carrier provenance | Every mode and port is a projection of one canonical carrier |
| Physicality | The selected collar is proved legal and refinement-stable, not merely endpoint-coincident |
| Role authenticity | `scale` and `boundaryReturn` follow from source addresses and Fold branches |
| Finite-first | The local Green identity is proved before limits or zeros |
| No desired-defect definition | No detail or reservoir is defined as a square root of the target residual |
| No Xi division | No `1 / nativeXiEEP` or zero-dependent constructor |
| No hidden admission | No `NativeXiCriticalLineLaw`, passivity, endpoint admission, or weighted-completion premise |
| Positive interior | The local remainder is an independently defined Gram/detail energy with a proved nonnegative sign |
| Explicit exterior term | The finite residual visibly factors through a boundary readout proved equal to Xi |
| Independent tails | Tail decay is proved without a zero-location premise |
| Premise-free terminal | `eep_riemannHypothesis : RiemannHypothesis` has no project hypothesis |

The most important adversarial test is this:

> Set the external boundary variable `B` to zero in the fully reduced finite
> identity before using any fact about `m`.  The surviving interior term need
> not vanish, but it must be an independently proved nonnegative CAP energy.
> If it is indefinite, or is made positive by inserting a condition on `m`,
> the bridge has failed.

## 7. What would count as completion

The project should not call this route an unconditional Lean proof until all
three formerly empty interfaces have concrete constructors or have been
replaced by stronger derived theorems:

1. `HMiddleBacktrackCollarCertificate`;
2. `CAPDirectedEdgePairPhysicalCrosswalk`; and
3. `HMiddleRoleScaleOccurrenceCertificate`.

More importantly, it must contain a closed constructor for the completed
physical-coloured Green theorem—not merely one of these certificates.

The decisive dependency chain is:

\[
\begin{aligned}
&\text{phase-5 legal physical collar}\\
&\to\text{role/scale-labelled same-current trace}\\
&\to\text{finite coloured Green--Stokes identity}\\
&\to\text{telescoping and analytic completion}\\
&\to\Xi_{\mathrm{EEP}}(s)=0\Rightarrow D(s)\ge0\\
&\to m(s)\le1\Rightarrow\operatorname{Re}(s)\le\tfrac12\\
&\to\text{reflection}\Rightarrow\operatorname{Re}(s)\ge\tfrac12\\
&\to\operatorname{Re}(s)=\tfrac12\\
&\to\mathrm{RiemannHypothesis}.
\end{aligned}
\]

If the finite factorization gate succeeds, the remaining suffix is largely
composition of already-proved results.  If it fails, that is a mathematically
useful obstruction showing that this particular EEP collar convention does
not supply the proposed RH mechanism.

## 8. Updated immediate execution order

1. **Done algebraically:** construct the selected phase-5 owner pair and its
   persistent pointed-polygon refinement certificate.
2. Prove or refute physical legality of the selected phase-5 seed patch.
3. Prove the polygon-to-fractile refinement crosswalk for one step and then
   by the finite automaton.
4. Attach canonical role/scale values to the physical occurrences.
5. Compute the one-cell coloured Green residual symbolically using the
   canonical positive cell metric, not an arbitrary Green local coefficient.
6. Run the boundary-factorization test before any completion work.
7. **Done conditionally:** the nonzero-collar, reflection, critical-line, and
   Mathlib-RH suffix is machine checked once the completed sign is supplied.
8. Only on success of the finite gate, telescope, reuse the existing analytic tails, and export
   the premise-free critical-line and RH theorems.

This order is intentionally local-first.  It avoids the discarded million-
state frontier and prevents a finite obstruction from being hidden behind a
long operator or completion construction.
