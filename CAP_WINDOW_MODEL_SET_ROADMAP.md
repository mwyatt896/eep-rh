# CAP Internal Windows and Model-Set Roadmap

## Current proved core

The Lean development now contains the following exact constructions that
meet at the CAP internal-window problem:

1. `CAPSourceDisplacementTable.lean` authenticates the 22 typed child
   occurrences and rotates them through all 24 oriented CAP colours.
2. `CAPInfiniteOccurrenceTower.lean` proves that the fixed-\(H^0\)
   dependent-occurrence tower is genuinely infinite and has unbounded finite
   levels.
3. `CAPAncestryInternalPhase.lean` and
   `CAPAncestryPhaseCocycle.lean` construct the continuous contracting star
   coordinate of an outward supertile ancestry and prove its exact affine
   shift law.
4. `CAPInternalWindowIFS.lean` turns the authenticated oriented occurrence
   table into a 24-state graph-directed Hutchinson operator and proves that it
   has a unique family of nonempty compact fixed sets.
5. `CAPInternalWindowCoding.lean` proves both directions of the symbolic
   coding theorem: every legal backward code lands in its component, and every
   component point has at least one legal backward code.
6. `CAPTotalInternalWindow.lean` packages the finite union of all components
   and proves its exact all-edge fixed equation.
7. `CAPWindowPrimitivity.lean` proves the 24-state graph strongly connected
   by explicit paths of length at most twelve and proves that one seed
   interior propagates to every component.
8. `CAPWindowFiniteCoding.lean` proves exact finite-prefix decomposition and
   exponential cylinder-diameter decay.
9. `CAPWindowCodeSpace.lean` packages compact legal code spaces and proves
   their continuous coding maps surjective onto every component.
10. `CAPWindowGraphPrimitive.lean` authenticates the fixed-\(H\) self-loop
    and proves a common graph exponent: every ordered pair has a path of
    exactly twelve edges.
11. `CAPWindowSeedInteriorCertificate.lean` proves total interior is enough
    for all 24 components and packages the two exact certificate interfaces
    that would discharge the remaining seed datum.
12. `CAPWindowContactScaffold.lean` proves the exact overlap-descent
    recurrence and reduces contact-table finiteness to a uniform physical
    overlap bound, with the internal bound supplied by compactness.
13. `CAPRegularHexagonCandidate.lean` constructs the exact edge-\(\phi\)
    hexagon, proves its compact convex interior and sixfold symmetry, and
    cross-checks its area expression.
14. `CAPGeometricContactBound.lean` derives a uniform physical shift bound
    for the authenticated conservative common-closed-ball support envelopes
    and proves the resulting productive envelope-contact set finite.  This
    does not identify the relation with literal polygonal or fractile
    contact.
15. `CAPRegularHexagonArea.lean` evaluates the actual planar Lebesgue measure
    of the exact candidate by a measurable three-region decomposition and
    proves it is \((3\sqrt3/2)\phi^2\).
16. `CAPBoundaryDimensionCertificate.lean` proves the complete analytic
    finite-path-cover theorem: a strict superharmonic certificate plus
    productive envelope branch closure gives dimension below two and zero
    planar measure for the productive overlap boundary.  This contact-graph
    route is retained as an audited auxiliary theorem.  Productive closure is
    now proved for the conservative common-ball envelope, while literal
    support contact remains unclaimed; neither is a current source-side
    blocker because the later deleted-cylinder theorem proves actual window
    frontier dimension and nullity from one seed interior.
17. `CAPInternalWindowRotation.lean` proves exact sixfold covariance of every
    compact component by rotating legal backward addresses and their
    convergent star codes.
18. `CAPRegularHexagonUpperBound.lean` proves exact componentwise Bellman
    support bounds and deduces that the total abstract attractor lies in the
    centered edge-\(\phi\) regular hexagon.  An explicit \(H^0\) witness also
    proves the componentwise Bellman polyhedra are strict, formally ruling out
    the naïve componentwise reverse-inclusion argument.
19. `CAPTotalWindowHexagonReduction.lean` proves the total-attractor volume is
    at most the source-derived hexagon area and proves literal total-window
    equality is equivalent to equality in that one scalar volume bound.  The
    scalar equality itself is not proved.
20. `CAPWindowTopologicalRegularity.lean` proves that one component seed
    interior forces \(\overline{\operatorname{int}W_i}=W_i\) for every
    component and
    \(\overline{\operatorname{int}W_{\mathrm{total}}}=W_{\mathrm{total}}\)
    for their finite union.  The exact shrinking-cylinder and open-affine-map
    argument is complete; item 30d reduces the concrete seed-interior
    certificate to its pending finite audit.
21. `CAPWindowScalarConsequences.lean` proves that the one open
    total-attractor volume equality would simultaneously imply literal
    total-window/hexagon equality, nonempty interior in all 24 components,
    and topological regularity of all 24.  The dependency collapse is
    complete; the scalar equality remains open.
22. `CAPWindowVolumeEquations.lean` records the original productive-boundary
    route to exact planar measure.  `CAPWindowInteriorDisjointness.lean` now
    proves the stronger result directly: incoming sibling images are
    almost-everywhere disjoint and satisfy the exact 24-state volume equations
    without a boundary certificate or contact classification.  Their four
    kind sums form the
    \(\eta_+^2\) transpose-incidence eigenspace, and an explicit \(4\times4\)
    calculation proves that this eigenspace is exactly the line spanned by
    the published frequency vector.  This fixes relative kind areas but not
    their global scalar.  The conservative zero-shift component-envelope
    classification is also proved, but the set-theoretic total-union identity
    still needs the strictly stronger
    `DistinctComponentFrontierClassification` (equivalently, distinct-component
    interior separation).  Independently,
    `CAPControlPointDensityRealization` states the actual model-set density
    identity; that premise alone fixes the remaining scalar and, with the
    proved upper inclusion, yields literal equality with the regular
    hexagon.  The overlap equations do not imply the density realization.
22a. `CAPBoundaryDimensionObstruction.lean` proves that the original
    productive-contact carrier cannot support the certificate used in item
    22.  Its zero-shift diagonal states contain the entire occurrence graph;
    PF aggregation gives exact transfer factor
    \(\eta_-^s\eta_+^2>1\) for every \(s<2\), contradicting strict decay.
    This theorem is unconditional and does not use
    `ProductiveBranchClosure`.  The analytic certificate method survives,
    but it must be applied to a pruned off-diagonal or boundary-labelled
    contact carrier rather than the full-window self-overlap carrier.
22b. `CAPPrunedBoundaryCarrier.lean` constructs that corrected finite
    off-diagonal carrier.  Exact kernel-checked occurrence separation proves
    distinct initial siblings descend into it.  More generally, diagonal
    re-entry is equivalent to one explicit rank-four displacement
    coincidence, and every such branch is proved to be a complete affine
    child window.  Common-source occurrence pairs construct genuine abstract
    examples of this re-entry.  Thus the precise remaining premise is a
    physical-boundary `NoDiagonalReentry` classification, not an informal
    boundary assumption.
    `CAPPrunedBoundaryDimensionCertificate.lean` defines the corresponding
    finite transfer and strict certificate and proves transfer-iterate
    decay.  The outstanding construction is an explicit positive weight
    vector after the reachable pruned graph and its physical branch
    classification are authenticated.
22c. `CAPFrontierBoundaryCarrier.lean` constructs the stronger geometric
    carrier whose overlap locus is required to lie on the actual component
    frontier.  This label is preserved by every exact CAP descent.  One seed
    interior propagates to all 24 components and proves that no
    frontier-labelled branch can satisfy the exact whole-window coincidence
    equation, eliminating `NoDiagonalReentry` as an independent obligation.
    Pairwise disjoint sibling interiors, combined with the already-proved
    regular-closed consequence of one seed interior, imply the precise
    sibling-frontier entry classification.  With the independent conservative
    common-ball support-envelope classification, every nonempty distinct
    sibling overlap enters the finite frontier carrier.  This does not
    authenticate literal polygonal or fractile contact.
    `CAPWindowInteriorDisjointness.lean` now proves that pairwise
    sibling-interior disjointness rather than assuming it.  The 24
    set-theoretic window equations give real-volume subeigenvector
    inequalities; pairing with the strictly positive dual Hat PF vector and
    using `η₋² η₊² = 1` forces every slack to vanish.  This yields exact real
    and `ENNReal` component equations, planar-null distinct-sibling
    intersections, and disjoint sibling interiors without any boundary
    certificate.
    `CAPFrontierBoundaryDimensionCertificate.lean` defines its finite
    transfer and strict certificate and proves transfer-iterate decay.  This
    auxiliary carrier is no longer the route used to prove frontier
    dimension: the deleted-cylinder construction closes that theorem from
    the seed interior alone.
23. `CAPModelSetInclusion.lean` defines the total-window model set directly
    from the rank-four coefficient carrier and proves the first physical-side
    bridge.  Every finite fixed-\(H^0\) descendant path is reversed and
    extended forever by the authenticated zero-displacement \(H^0\)
    self-loop.  Prepending each exact source edge preserves backward legality
    and applies exactly the corresponding star-affine map, so the resulting
    address phase is the descendant control coefficient's internal
    projection.  Therefore the entire increasing fixed-\(H^0\) projected
    occurrence support is contained in the total-window model set.  This is
    one-way inclusion, not model-set equality or a hull theorem.
24. `CAPModelSetLocalFiniteness.lean` proves that model set is locally finite.
    Compactness gives a uniform bound on selected internal coordinates;
    intersecting with a physical closed ball gives a joint bound in the
    genuine rank-four Minkowski lattice, which contains only finitely many
    coefficient points.  Relative density, natural-density existence,
    reverse inclusion, coverage, recognizability, and hull equality remain
    separate.
25. `CAPModelSetTopology.lean` proves the strongest unconditional topology
    following from local finiteness.  Every compact physical set has finite
    intersection with the model set, so the model set has no accumulation
    points and is closed and discrete.  Its integer-radius closed-ball
    exhaustion proves countability.  Uniform discreteness, relative density,
    the Delone property, reverse inclusion, coverage, recognizability, and
    hull equality are not inferred.
26. `CAPModelSetUnbounded.lean` constructs an exact unbounded sequence in the
    total-window model set.  Its occurrence address takes the authenticated
    alternative `H⁰` child once, then appends the zero-displacement fixed `H⁰`
    child at every finer level.  The resulting coefficient is exactly
    `capInflate^[n]` of a proved nonzero source digit.  Physical projection
    scales its norm by `η₊^n`, and `η₊ > 1`, while the one-way support theorem
    places every term in the model set.  This proves unboundedness, not
    relative density or a physical-hull theorem.
27. `CAPMinkowskiCoarseRounding.lean` proves uniform coarse lattice rounding.
    Coordinatewise floor in the published rank-four Minkowski basis assigns
    every physical point a genuine CAP coefficient whose physical error and
    star coordinate are both bounded by one exact fundamental-parallelepiped
    radius.
28. `CAPModelSetRelativeDensity.lean` proves the full finite-correction
    covering theorem from a `CAPTotalWindowBallCertificate`.  Dense internal
    projection gives corrections pointwise; compactness of the bounded
    residual ball extracts a finite correction family; its finitely many
    physical norms give one uniform covering radius.  Hence the total-window
    model set is relatively dense, equivalently syndetic under compact
    physical translates, as soon as one exact positive-radius
    internal ball is certified inside the canonical total window.  Item 30d
    reduces that concrete ball certificate to the pending finite audit.
28a. `CAPModelSetUniformDiscreteness.lean` proves uniform discreteness
    unconditionally.  Differences of two selected coefficients have one
    compact-window internal bound.  Restricting also to physical norm at
    most one leaves a finite subset of the exact rank-four Minkowski lattice,
    so its nonzero physical norms have a positive minimum.  Together with
    item 28, a `CAPTotalWindowBallCertificate` now implies the full metric
    Delone property.
29. `CAPFWindowTriangleUpperBound.lean` solves the sharp three-support
    Bellman problem for the oriented `F⁰` component.  All \(22\times6=132\)
    reference edge inequalities are checked over the exact quadratic-field
    source data and rotated through all 24 components; infinite-address
    telescoping proves
    \(W_{F^0}\subseteq\operatorname{conv}\{L,R,T\}\).  An exact affine-basis
    calculation identifies the three half-spaces literally with that source
    triangle.  Together with the independently coded vertex-membership
    theorems, this gives
    \(\operatorname{conv}(W_{F^0})=\operatorname{conv}\{L,R,T\}\).
    The reverse set inclusion—equivalently convexity/filling of `F⁰`—is
    reduced by item 30d to the pending finite audit.
    `CAPFWindowModelSetConsequences.lean`
    proves that this fill certificate constructs the exact positive-radius
    total-window ball required above and therefore yields relative density,
    syndeticity, and the Delone property immediately.
30. `CAPFWindowRenewalPolynomial.lean`, `CAPFWindowRenewalCounts.lean`,
    `CAPFWindowRenewalGeneratingFunction.lean`, and
    `CAPFWindowRenewalMarkov.lean` prove the exact finite-state,
    algebraic, and stochastic portions of the genuine `F⁰` first-return
    renewal calculation.  The graph-defined first positive return counts are
    \(1,2,14,90,582\).  A finite staged observability certificate and an
    invariant invisible residual prove the all-depth order-four recurrence
    with numerator
    \(t-6t^2+9t^3-8t^4+t^5\) and denominator
    \(1-8t+11t^2-8t^3+t^4\).  At the Hat area contraction
    \(t=\eta_-^2\), their difference factors through
    \(t^2-7t+1\), so the quotient is exactly one; the common denominator is
    also proved strictly positive.  For every cutoff, Lean proves the exact
    identity
    \(D(t)S_{n+5}(t)=P(t)+\operatorname{Tail}_n(t)\), with an explicit
    four-term tail.  An explicit positive integral super-eigenvector proves
    coefficient growth at most \((13/2)^n\), while
    \((13/2)\eta_-^2<1\).  Hence the boundary tail vanishes, the partial sums
    tend to one, and the complete area-weighted first-return series has
    `HasSum 1` and `tsum = 1`.  Independently, Perron normalization produces
    an exact positive backward Markov kernel.  Every reverse-path probability
    telescopes, and common exponent-twelve primitivity supplies a uniform
    positive twelve-step route from every state to `F⁰`.  The complementary
    escape factor is strictly below one and its powers tend to zero.
    `CAPFWindowFirstReturnCounting.lean` removes the combinatorial ambiguity
    by proving that the cardinality of the actual dependent depth-\(n\)
    first-return-word type is exactly the recurrence coefficient
    `firstReturnCountAtDepth n`.
30a. `CAPFWindowFirstReturnWindowSeparation.lean` proves unconditional
    arbitrary-depth separation for first-return cylinders built from the
    actual CAP windows: distinct cylinders have disjoint interiors and
    planar-null intersections.  It also gives the exact decomposition of
    the `F⁰` window into the finite-return union plus a non-return tail.
    `CAPFWindowNonreturnTailNull.lean` constructs finite non-return survivor
    unions, proves a twelve-step geometric area bound from the exact Markov
    escape contraction, and proves the concrete non-return tail has planar
    measure zero.  This completes actual-window renewal exhaustion without
    a triangle approximation.
    `CAPFWindowReturnAttractorUniqueness.lean` upgrades this to the exact
    topological identity that the closure of genuine finite first-return
    cylinders is the full `F⁰` window.  It also proves that this window is
    the unique nonempty compact fixed point of the corresponding closed
    first-return Hutchinson operator.
30b. `CAPFWindowTriangleReturnCover.lean` proves the exact area of every
    genuine first-return source-triangle cylinder and uses the dependent
    word cardinality plus the all-depth renewal `HasSum` to prove that the
    complete countable family has total area exactly equal to the source
    triangle.  Pairwise interior separation therefore implies dense
    triangle coverage, and a maximum-distance contraction proof then forces
    the actual `F⁰` window to fill the triangle.  The exact proposition
    `FirstReturnInteriorSeparation` is reduced by the triangle-bad
    construction in item 30d to a pending finite forward audit; the earlier
    coarse all-state sibling-separation predicate is neither assumed nor
    needed.
30c. `CAPFWindowFirstReturnTopology.lean`,
    `CAPFWindowFirstReturnPacking.lean`, and
    `CAPFWindowFirstReturnPackingSharp.lean` identify the remaining
    separation statement exactly.  The return-triangle lower barycentric
    vectors satisfy
    \(\sum_i\ell_i(w)=1-\eta_-^{|w|}\), and distinct return triangles have
    disjoint interiors if and only if
    \[
      \|\ell(u)-\ell(v)\|_1
      \ge \eta_-^{|u|}+\eta_-^{|v|}.
    \]
    `CAPFWindowFirstReturnPackingReduction.lean` proves exact common-prefix
    cancellation and reduces all words to first-divergent incoming edges.
    `CAPFWindowSynchronousContactFinite.lean` proves that equal-depth
    overlaps descend to finitely many terminal rank-four shifts.
    `CAPFWindowAsynchronousContactFinite.lean` stops descent when one word is
    exhausted, proves a uniform geometric-series bound for every residual
    cylinder, and obtains the same finite-shift conclusion for unequal
    depths while preserving the genuine first-passage language.
    `CAPFWindowFiniteTerminalPacking.lean` packages those shifts, the two
    active component colours, and the exhausted side into an actual finite
    terminal type.  It proves that a no-interior-contact certificate over
    this finite type implies the complete all-depth packing theorem.
    `CAPFWindowFirstPassageTerminalPacking.lean` corrects the reachability
    carrier to match the stopped process exactly: paired descent can step
    only while both current colours are nonterminal.  It reproves the
    complete word-to-terminal descent and shows that the resulting strictly
    weaker stopped certificate still implies all-depth packing.
    `CAPFWindowPackingVolumeEquivalence.lean` proves that packing, triangle
    interior separation, and the exact `F⁰`/source-triangle area identity are
    equivalent; the scalar route is therefore a reformulation, not an
    independent shortcut.  `CAPFWindowTerminalCertificateConsequences.lean`
    packages the resulting implication through literal triangle fill, a
    positive total-window ball, relative density, syndeticity, and the
    Delone property.
    `CAPFWindowUpperRegionSiblingCounterexample.lean` proves that the earlier
    three-half-space 24-state surrogate cannot finish the proof: two distinct
    branches have the same positive-interior surrogate image.
    `CAPFWindowVolumeRigidity.lean` gives the independent equivalence between
    triangle fill and equality of the two planar areas, but does not supply
    that scalar equality.
    `CAPFWindowFiniteTerminalSetCertificate.lean`,
    `CAPFWindowFiniteTerminalSeparatorCertificate.lean`,
    `CAPFWindowFiniteTerminalHexCertificate.lean`, and
    `CAPFWindowFiniteTerminalHexTable.lean` reduce every infinite residual
    language to a well-founded finite-state separator table.  Exact CAP
    Bellman inequalities close all finishing and non-finishing edge entries;
    this left strict terminal gaps on legitimately reachable stopped states
    for the later certificate in item 30d.
    `CAPFWindowFirstDivergentPacking.lean` independently closes six
    of the twenty-eight unordered first-head pairs for arbitrary tail depth.
    `CAPFWindowFiniteTerminalHexTableObstruction.lean` proves that the
    universal ambient cover is necessarily too coarse because it contains
    the zero-shift source/source state.  This narrowed the task to a
    reachability-pruned finite terminal table on the stopped first-passage
    carrier, not a new unbounded-depth or convergence argument.
    `CAPFWindowFirstPassageTerminalHexTable.lean` constructs that exact
    semantic cover and proves the sharp table-to-packing implication.  It
    excludes zero shift for every unequal one-edge \(F^0/F^0\) return and
    isolated the longer-path issue exactly as
    `FirstPassageZeroCollisionFree`.
    `CAPFWindowFirstPassageZeroCollision.lean` then constructs the underlying
    pair of stopped typed occurrence paths and proves that their contact shift
    is exactly the difference of their normalized rank-four CAP codes.
    Consequently the collision-free proposition is equivalent to the absence
    of a bounded divergent first-passage pair with equal exact code.  The
    zero-state workload is now a named coefficient singular-pair theorem.
    `CAPFWindowFirstPassageCodeInjectivity.lean` further proves that equality
    of those normalized terminal codes is equivalent to equality of the
    ordinary integral `windowWordCoefficient`s of the two reconstructed
    equal-depth typed paths.  Hence the required zero-state exclusion is
    exactly injectivity of the authenticated CAP finite-word code on the
    stopped divergent first-passage language.
    `CAPFWindowFirstPassageCodeSeparation.lean` proves that distinct stopped
    paths have disjoint cylinder interiors and that equal integral codes give
    the same affine cylinder.  Thus an independently established nonempty
    interior for \(W_{F^0}\) implies the required code injectivity.  Invoking
    source-triangle fill at this point would be circular, so the module keeps
    that sufficient premise explicit.
    `CAPFWindowFirstPassageRecognizability.lean` proves that a naive
    base-\(\eta\) residue decoder is impossible because \(\eta\) is a unit,
    then isolates the correct exact substitute: typed first-edge
    recognizability from depth, endpoints, and the rank-four coefficient.
    A proposition-level recognizer or a constructive decoder implies stopped
    code injectivity and zero-collision freedom uniformly in depth.
    `CAPFWindowFirstPassageOffDiagonalCertificate.lean` gives a
    compositional interface: code injectivity rules out the diagonal
    zero-shift \(F^0/F^0\) state, and a suitable terminal separator yields
    the complete sharp certificate and all downstream consequences.
    `CAPFWindowCollisionCarryBounds.lean`,
    `CAPFWindowJointCarryEnergyBound.lean`, and
    `CAPFWindowFirstPassageCarryTable.lean` now supply code injectivity
    unconditionally.  They combine the all-depth radii \(28\) and \(7\)
    into the exact energy bound \(833\) and an exact 12,990-state,
    seven-round saturated reverse-carry table, proving that no unequal
    stopped path pair returns
    to the zero \(F^0/F^0\) state.  The follow-on
    `CAPFWindowFirstPassageOffDiagonalCertificateObstruction.lean` proves
    that a single six-support direction is nevertheless insufficient even
    after exact reachability pruning: the reachable state
    \((0,H^1,F^0,\mathrm{right})\) has no such strict gap.  This obstruction
    fixes the required scope of the successful exact source-triangle
    separator in item 30d.
30d. `CAPFWindowFirstPassageTriangleBadStateTable.lean`,
    `CAPFWindowFirstPassageTriangleSupportInverse.lean`,
    `CAPFWindowFirstPassageTriangleBadStateIntegration.lean`, and
    `CAPFWindowFirstPassageTriangleForwardTable.lean` reduce the sharper
    terminal separator to one finite audit.  Symbolically, failure of all exact source-triangle
    gaps forces both contracting coordinates below `7` in absolute value;
    reverse bad-coreachability propagates this at arbitrary depth.  Together
    with the forward expanding bound below `28`, every hypothetical bad
    prefix lies in the integral energy carrier `28^2 + 7^2 = 833`.  The exact
    executable closure starts from every unequal compatible first-edge state
    in that carrier and reports stabilization after six expansion rounds at
    1,068,046 states, with no terminal failure of the exact three-normal
    triangle predicate.  A first monolithic native replay was stopped after
    roughly ninety minutes without producing an `.olean`, so these concrete
    facts are not yet promoted as build-verified theorems.
    `CAPFWindowFirstPassageTriangleForwardStreamingAudit.lean` now compiles
    the one-traversal Boolean interface and its symbolic extraction theorems:
    `exactForward_child_mem_of_streamingAudit`,
    `exactForward_terminal_good_of_streamingAudit`, and
    `exactForwardCertificateOfStreamingAudit`.  Its separate concrete
    `native_decide` replay is the active finite obligation; the compiled
    extraction layer does not by itself certify the Boolean.  The surrounding all-depth reduction and
    exact-Boolean-to-real-gap integration are symbolic.  The energy theorem
    inherits the previously isolated native 132-edge digit facts.  Once the
    finite replay succeeds, `firstReturnBarycentricPacking_of_streamingAudit`
    gives arbitrary-depth packing and the existing consequence constructor
    yields literal source-triangle fill, source-window equality, exact area
    normalization, a positive total-window ball, relative density,
    syndeticity, and the Delone property.  Reverse model-set inclusion,
    natural-density existence, recognizability, and physical-hull equality
    remain separate.
    `CAPFWindowFirstPassageTriangleStreamingConsequences.lean` packages the
    complete symbolic tail behind the same single Boolean equality.  Its
    `StreamingAuditConsequences` bundle includes the terminal/source-triangle
    consequences, all-component interior and topological regularity, and the
    deleted-cylinder component and total-window frontier dimension/nullity
    conclusions.  It consumes but does not evaluate the pending Boolean.

Except for the explicitly provisional finite replay in item 30d, the promoted
statements above are unconditional results about the exact algebraic CAP
source data.  The replay-dependent consequences remain implications until
the concrete Boolean certificate is checked.  None of these statements yet
identifies a complete physical tiling hull with a regular model set.

## Direction audit

The graph-directed IFS follows a pointed tile *outward* through its successive
supertile parents.  In this direction, consecutive oriented edges satisfy

\[
  \operatorname{source}(e_n)
  =
  \operatorname{target}(e_{n+1}).
\]

Consequently, outward ancestries are backward paths through the IFS and their
star-coordinate series can be coded directly into the compact attractor.

The coarse-to-fine hierarchy address has the opposite edge orientation:

\[
  \operatorname{target}(e_n)
  =
  \operatorname{source}(e_{n+1}).
\]

Only a finite coarse-to-fine prefix becomes a backward IFS word after
reversal.  For every finite fixed-\(H^0\) occurrence, the authenticated
zero-displacement fixed self-loop now supplies an exact legal infinite tail,
which proves its star-window membership.  No analogous window-membership
statement for an arbitrary infinite one-sided coarse-to-fine address is
asserted without additional two-sided data.

## Published theorem boundary

The published CAP cut-and-project argument supplies:

- a rank-four Minkowski lattice with physical and internal planes;
- a 24-colour displacement recurrence;
- the conjugate graph-directed IFS;
- compact topologically regular windows with measure-zero boundary;
- mutually interior-disjoint colour windows;
- a regular-hexagon total window and matching density calculation.

At singular torus phases, the published conclusion is not unconditional
literal equality of every coloured control set with its model set.  Boundary
choices can differ on a density-zero set.  The exact formal target is
therefore:

- literal equality under a nonsingularity hypothesis excluding star-lattice
  points from window boundaries; and
- a boundary-fibre / density-zero-difference theorem in general.

## Formalization stages

| Stage | Formal target | Status |
|---|---|---|
| A | Audit source/target conventions and prove the exact 24-colour occurrence-level substitution decomposition | Complete |
| B | Prove that legal backward ancestry codes have range exactly the abstract compact attractor components | Complete |
| C | Prove seed interiors, interior disjointness, topological regularity, and boundary dimension \(<2\) | Complete symbolically from one explicit seed interior; concrete seed discharge remains at the pending finite source-triangle audit.  The deleted-cylinder proof constructs one common omitted depth-12 block in all 24 components, derives strict transfer loss below exponent \(2\), and proves every component frontier and the total-window frontier have Hausdorff dimension \(<2\) and zero planar measure.  The topological-regularity implication, sibling interior disjointness, component-volume equations, and one-dimensional four-kind eigenspace are also complete.  This Hausdorff route does not require the separate conservative contact-envelope automaton |
| D | Identify the union of all 24 windows with the exact regular hexagon and prove its area | Exact candidate geometry, actual candidate area, total-attractor upper inclusion, closed-subset/equal-volume rigidity, the scalar volume upper bound, and the iff reduction are complete.  Literal equality follows from the separate density realization in Stage E; neither the homogeneous component equations nor eigenspace uniqueness alone fixes the global scale |
| E | Package lattice density, PF tile density, window area, and the equality of the two densities | The algebraic density ledger and the exact implication from `CAPControlPointDensityRealization` to total-window area and literal hexagon equality are complete.  The geometric/model-set density realization itself remains open and is independent of the boundary-nullity branch |
| F | Construct the full Delone control-point hull and prove the nonsingular equality / singular density-zero model-set theorem | The total-window model set, unconditional inclusion of the increasing fixed-\(H^0\) projected occurrence support, local finiteness, closed/discrete/countable topology, and uniform discreteness are complete.  A positive-radius total-window ball, relative density, syndeticity, and the Delone property follow from the triangle-bad certificate once its finite audit is replayed.  Reverse inclusion, natural-density existence, coverage, recognizability, singular-fibre density zero, and the full physical-hull theorem remain open |
| G | Prove a concrete re-rooting seam family exhausts every physical-chart fibre | Not yet complete |

## Window-regularity dependency graph

The regularity stage is not one monolithic theorem.  Its shortest honest
formalization path is:

1. **Finite words and converse coding.**  Infinite converse coding and
   vanishing residuals are complete.  The finite typed-word/cylinder API,
   exact prefix decomposition, compact code-space topology, continuous
   surjection, and explicit diameter decay are also complete.
2. **Primitivity.**  Prove the oriented 24-state occurrence graph strongly
   connected by explicit source paths.  Since nonzero affine scalings and
   translations are homeomorphisms, one seed interior then propagates to
   every colour.  **Complete:** the constructive paths, homeomorphisms,
   propagation theorem, authenticated padding self-loop, and literal common
   exponent \(12\) are now formalized.
3. **Seed interior.**  Supply and check one exact return-subsystem polygon
   certificate: a compact polygon containing a positive-radius ball and
   covered by finitely many exact return-word images of itself.  The
   propagation and Baire reductions are complete.  Three exact noncollinear
   \(F^0\) window vertices are now reconstructed from authenticated
   eventually-periodic source addresses, and their convex hull has nonempty
   interior.  The exact triangle-bad construction reduces the filled-triangle
   inclusion \(\operatorname{conv}\{L,R,T\}\subseteq W_{F^0}\) to its pending
   finite audit.  The reverse upper inclusion and the
   exact identity
   \(\operatorname{conv}(W_{F^0})=\operatorname{conv}\{L,R,T\}\) are now
   proved, so no uncertainty remains about the intended triangle's
   coordinates or scale.  Independently, the one scalar
   total-attractor volume equality from step 8 is now proved sufficient to
   supply nonempty interior in every component, so a separate seed
   certificate is not required if that scalar route is closed first.
4. **Topological regularity.**  **Complete conditional on the concrete
   seed.**  Every finite word is an open affine map, prefix cylinders shrink
   uniformly, and the image of an interior point in the terminal component
   supplies an interior point arbitrarily close to the coded point.  Together
   with primitivity, one seed interior proves
   \(\overline{\operatorname{int} W_i}=W_i\) for every component and
   \(\overline{\operatorname{int}W_{\mathrm{total}}}
     =W_{\mathrm{total}}\) for the finite union.  The topological argument
   itself is closed; the seed in step 3 awaits the finite audit.
5. **Neighbour/contact automaton (independent auxiliary route).**  For a contact state \((i,j,z)\), descend
   overlaps under
   \[
     z'=\eta^{-1}(z+d_f-d_e).
   \]
   Finiteness must use both physical and internal bounds together with the
   discrete rank-four Minkowski lattice; internal boundedness alone is
   insufficient because the star image is dense.  **Complete for the
   conservative envelope; literal-contact variant open:**
   the exact descent, discrete-lattice finite-ball theorem, joint-bound
   finiteness, and automatic internal bound are proved.  A uniform physical
   bound, finite typed productive contact automaton, and exact graph-directed
   recursion are complete for the conservative common-closed-ball support
   envelope, without enumeration.  Literal polygonal/fractile-contact
   authentication remains a distinct unproved statement, not a prerequisite
   for the envelope automaton.
   Productive closure is proved for the conservative common closed-ball
   support envelope using the authenticated 132-edge digit facts.  This is
   not a classification of literal polygonal or fractile contacts, and it is
   no longer needed for the strict-dimension theorem in step 6.
6. **Boundary dimension.**  **Complete conditional only on one seed
   interior.**  Rather than certify the obstructed unpruned contact graph,
   the exact deleted-cylinder construction finds one common depth-12
   interior cylinder.  Every frontier path avoids it, so a positive amount
   of Markov mass is lost at each block.  Lean turns that strict loss at
   exponent \(2\) into an exponent \(0<s_0<2\), constructs shrinking finite
   path covers, and proves every component frontier and the total-window
   frontier have Hausdorff dimension \(<2\) and zero planar measure.  The
   published exact value
   \[
     \frac{\log(2+\sqrt3)}{2\log\phi}
   \]
   remains a later checksum rather than an input.
7. **Interior disjointness and boundary measure zero.**  Pairwise incoming
   sibling interior disjointness and exact 24-state component equations are
   unconditional by PF slack cancellation.  From one seed interior, step 6
   now gives component and total-window boundary measure zero directly.
   Cross-component set-union volume additivity is separate: it still
   requires distinct-component interior separation, which does not follow
   from the broad common-ball envelope classification.  The explicit
   four-state eigenspace theorem fixes relative kind masses uniquely up to
   one common scalar.
8. **Hexagon rigidity.**  The total attractor is now proved to be contained
   in the exact regular hexagon.  The componentwise Bellman polyhedra used for
   this proof are formally strict, so reversing those component inclusions is
   not a valid equality argument.  The closed-subset rigidity theorem already
   proves that a matching total-attractor volume would identify the two sets
   literally.  The synthesis theorem now proves the converse as well: total
   equality holds if and only if the total-attractor volume equals the
   source-derived hexagon area.  Thus exact equality has one remaining scalar
   obstruction.  The separate source-density realization is now proved
   sufficient to determine that scalar; it is not a consequence of the
   homogeneous overlap equations and remains to be established
   geometrically.  A direct total lower inclusion would be another sufficient
   route.  Once the scalar equality is supplied, the same
   scalar theorem also closes every component-interior and
   topological-regularity obligation through the compiled consequence module.

Stopped finite-word injectivity and zero-collision freedom are complete.  For
the sharper source-triangle terminal theorem, the symbolic all-depth
reduction confines any hypothetical bad branch to energy `833`.  The
executable six-round closure reports a 1,068,046-state carrier and no
terminal exact-gap failure, but its monolithic native replay did not finish;
a compiled streaming extraction interface now reduces the concrete work to
one Boolean replay, which is the sole remaining step in this branch.  Once that
audit is accepted, the resulting packing theorem closes source-triangle
fill, positive interior, relative density, syndeticity, and the Delone
conclusion through the compiled consequence module.  The finite saturation
and terminal scan retain an explicit compiler trust boundary, and the energy
reduction inherits the previously isolated native 132-edge digit facts.

For the full-window boundary route, the stable frontier-labelled carrier
remains available, but the symbolic deleted-cylinder theorem supersedes its
strict-certificate obligation.  One seed interior now suffices to prove
component and total-window frontier dimension \(<2\) and planar nullity.
The running source-triangle audit is the concrete route to that seed.
Cross-component set-union volume additivity remains a separate
distinct-component interior-separation obligation.
`CAPControlPointDensityRealization` remains independent and fixes the
absolute area scale.  A seed polygon/return-word cover remains an alternative
route to interior if the scalar normalization is not closed first.

## Claim boundary

Contraction alone proves existence and uniqueness of the compact attractor.
It does not prove interior, boundary regularity, a Delone property, plane
coverage, recognizability, or model-set equality.  Those are the substantive
geometric and analytic stages above and remain visible in the completion
ledger.
