# CAP internal-window seed-interior audit

Date: 2026-07-30  
Scope: exact local repository and Baake–Gähler–Sadun source-archive audit  
Policy: no floating-point sampling, no inferred vertices from raster images,
and no new axioms

## 1. Executive result

The exact twenty-four-state CAP graph-directed IFS is now formalized and its
source graph is proved primitive at the common path length 12. Nonempty
interior of one component therefore propagates to every component.

This audit also establishes a new unconditional reduction:

> If the total compact CAP window has nonempty interior, then at least one
> component has nonempty interior, and therefore all twenty-four components
> have nonempty interior.

The first implication is a Baire-category argument using compactness of the
components; the second is the constructive source-graph theorem.

The source table now also yields three exact, noncollinear points of the
oriented `F⁰` component. Their filled convex hull has nonempty Euclidean
interior. Thus the remaining missing datum has been reduced further:

> prove that the filled exact source triangle—not only its three
> vertices—lies in the canonical `F⁰` window.

This is an exact lower-inclusion statement. It would follow at once from an
exact convexity theorem for `F⁰`, but convexity is not inferred from the
published raster.

The complementary sharp upper problem is now closed symbolically.  A
three-support Bellman certificate proves

\[
W_{F^0}\subseteq \operatorname{conv}\{L,R,T\},
\]

and an exact affine-basis calculation proves that its three half-spaces are
literally that convex hull.  Since the three vertices already lie in
`W_{F⁰}`, this also gives the unconditional equality

\[
\operatorname{conv}(W_{F^0})
  =\operatorname{conv}\{L,R,T\}.
\]

Thus no larger convex candidate, alternative side placement, or raster
coordinate remains possible.  The sole set-theoretic gap is whether
`W_{F⁰}` fills its now-proved convex hull.

## 2. What the published source archive contains

Audited source:

`/private/tmp/hat_bgs_source_v4/hat-final.tex`

The archive states:

- the CAP internal space is two-dimensional;
- the total window is a regular hexagon;
- the regular hexagon has edge length \(\phi\);
- the twenty-four subwindows satisfy the graph-directed IFS
  \[
  W_i=\bigcup_j \phi^{-2}W_j+D_{ij}^{\star};
  \]
- the `F` control-point window consists of six regular triangles;
- other colored subwindows have partly fractal boundaries;
- the colored windows are asserted to be topologically regular compact sets
  and mutually interior-disjoint.

Relevant source locations are approximately:

| Claim | `hat-final.tex` lines |
|---|---:|
| internal space and total hexagonal window | 239–242 |
| regular-hexagon figure caption | 953–962 |
| edge length and total area | 1040–1044 |
| twenty-four-state graph-directed IFS | 1051–1073 |
| topological regularity assertion | 1080–1084 |
| union and interior-disjointness assertion | 1112–1116 |
| six regular `F` triangles | 1203–1206 |

## 3. What the archive does not contain

The source bundle contains prose, PDFs, and the raster `window.png`. It does
not contain:

1. exact algebraic coordinates for the outer regular hexagon;
2. an explicit exact vertex ledger for the six `F` triangles;
3. exact vertices or finite descriptions for all twenty-four colored
   subwindows;
4. a return-word subsystem whose invariant set visibly contains a positive
   radius ball;
5. a finite lower-inclusion ledger proving a polygonal seed lies inside one
   canonical IFS component;
6. source code that generated the window picture;
7. a machine-checkable derivation of topological regularity from the
   authenticated twenty-two source occurrences alone.

The raster image is evidence for reconstructing the intended geometry, but
it is not an exact certificate and was not sampled. Three `F⁰` vertices have
instead been reconstructed from exact eventually-periodic source addresses,
independently of the raster.

## 4. New formal results

New module:

`EEPRH/HatHull/CAPWindowSeedInteriorCertificate.lean`

Additional exact reconstruction module:

`EEPRH/HatHull/CAPFWindowTriangleVertices.lean`

Sharp upper-certificate module:

`EEPRH/HatHull/CAPFWindowTriangleUpperBound.lean`

### Unconditional theorems

| Lean theorem | Meaning |
|---|---|
| `exists_component_interior_nonempty_of_total` | total-window interior implies some component interior |
| `all_components_interior_nonempty_of_total` | total-window interior implies every component interior |

The second module proves:

| Lean theorem | Meaning |
|---|---|
| `leftVertex_mem` | the exact point `star(capMk (-1) (-1) (-1) 2)` lies in `F⁰` |
| `rightVertex_mem` | the exact point `star(capMk 1 (-4) (-2) 5)` lies in `F⁰` |
| `topVertex_mem` | the exact point `star(capMk 0 (-1) (-3) 5)` lies in `F⁰` |
| `f0VertexDeterminant_eq` | twice the oriented area is exactly `sqrt(3) * (-3 + 9 η₋)` |
| `f0VertexDeterminant_ne_zero` | the three points are noncollinear |
| `f0SourceVertexFamily_affineSpan_eq_top` | the exact vertices affinely span the full internal plane |
| `f0SourceTriangle_convexHull_interior_nonempty` | their filled convex hull has nonempty Euclidean interior |
| `f0SourceTriangle_subset_window` | all three vertices lie in the canonical `F⁰` window |

The sharp upper module proves:

| Lean theorem | Meaning |
|---|---|
| `reference_edge_f0TriangleSupport_Bellman` | all \(22\times6=132\) exact reference edge/support inequalities |
| `capInternalWindows_subset_f0TriangleComponentUpperRegion` | every one of the 24 canonical components lies in its exact three-support Bellman region |
| `f0TriangleComponentUpperRegion_F0_eq_convexHull` | the `F⁰` Bellman region is exactly \(\operatorname{conv}\{L,R,T\}\) |
| `capInternalWindows_F0_subset_sourceTriangleConvexHull` | \(W_{F^0}\subseteq\operatorname{conv}\{L,R,T\}\) |
| `convexHull_capInternalWindows_F0_eq_sourceTriangle` | \(\operatorname{conv}(W_{F^0})=\operatorname{conv}\{L,R,T\}\) |

These proofs use the exact quadratic-field source table, symbolic rotation
covariance, infinite-address telescoping, and exact barycentric coordinates.
They use no raster sampling and no convexity premise.

The proof uses only:

- compactness and hence closedness of each canonical component;
- finiteness/countability of the twenty-four labels;
- the Baire property of \(\mathbb R^2\);
- the already-proved graph primitivity and interior propagation.

### Exact certificate interfaces

| Interface | Required exact data | Consequence |
|---|---|---|
| `CAPTotalWindowBallCertificate` | an algebraic center, positive radius, and proof that its closed ball lies in the total window | all twenty-four windows have nonempty interior |
| `CAPExactSeedFamilyCertificate` | a compact twenty-four-region candidate family, exact IFS fixed equation, and one positive-radius seed ball | Banach uniqueness identifies the candidate with the canonical windows; all components have interior |
| `CAPF0SourceTriangleFillCertificate` | proof that the convex hull of the three exact source vertices lies in `F⁰` | `F⁰`, hence all twenty-four components, has nonempty interior |

The latter is deliberately non-circular: the candidate is independently
defined, its fixed equation is checked, and equality with the canonical
attractor is derived from contraction uniqueness.

The triangle-fill interface is still smaller: exact convexity of `F⁰` alone
instantiates it through `f0SourceTriangleFillCertificate_of_convex`.

## 5. Exact reconstruction specification

There are two acceptable ways to discharge the remaining seed datum.

### Route 0 — exact `F⁰` triangle fill

1. Use the exact vertices already proved to lie in `F⁰`.
2. Prove either:
   - `Convex ℝ (capInternalWindows (F, 0))`, or directly
   - `convexHull ℝ f0SourceTriangle ⊆ capInternalWindows (F, 0)`.
3. Instantiate `CAPF0SourceTriangleFillCertificate`.
4. Apply
   `CAPF0SourceTriangleFillCertificate.all_components_interior_nonempty`.

No outer-hexagon equality, ball-radius calculation, or twenty-four-region
polygon ledger is needed on this route.

### Route A — total-window lower certificate

1. Fix exact coordinates in
   \(\mathbb Q(\sqrt5,\sqrt3)^2\) for the published regular hexagon.
2. Prove an exact positive-radius closed ball lies in that hexagon.
3. Prove the hexagon lies in the total canonical window. This step cannot be
   inferred from the picture; it needs either:
   - exact address families covering the ball/hexagon, or
   - an independently proved model-set identification with the published
     acceptance window.
4. Instantiate `CAPTotalWindowBallCertificate`.
5. Apply
   `CAPTotalWindowBallCertificate.all_components_interior_nonempty`.

Only a lower inclusion is needed. Exact equality with the whole total window
is stronger than necessary.

### Route B — exact graph-directed seed family

1. Define twenty-four nonempty compact candidate regions using exact
   algebraic polygons, graph-directed subregions, or certified return-word
   attractors.
2. For every target label, prove the exact union identity
   \[
   P_t=\bigcup_{\operatorname{target}(e)=t}
   \left(\eta_- P_{\operatorname{source}(e)}+d_e^\star\right).
   \]
3. Exhibit an exact positive-radius ball inside one `P_t`.
4. Instantiate `CAPExactSeedFamilyCertificate`.
5. Banach uniqueness gives \(P_t=W_t\) for all twenty-four labels, after
   which source-graph primitivity propagates interior.

This route does not require boundary-measure or disjoint-interior results.

## 6. Source-graph strengthening completed in parallel

The exact `H` slot-1 self-loop pads every canonical path to common length
12. The new declarations in `CAPWindowPrimitivity.lean` are:

- `edgeHLoop`;
- `hLoopPath`;
- `primitiveWindowPath`;
- `primitiveWindowPath_length`;
- `capWindowGraph_primitiveAt_twelve`.

Thus the result is stronger than mere strong connectivity: every ordered
pair of oriented classes has a path of exactly the same length.

## 7. Boundary of the result

The completed work does not yet prove:

- the total-window regular-hexagon equality;
- a concrete seed ball;
- the filled-triangle lower inclusion in `F⁰`;
- convexity of `F⁰` (equivalently now, equality with its proved convex hull);
- topological regularity or boundary measure zero;
- interior-disjointness;
- a regular model-set identification;
- any cryptographic hiding property.

It does prove that **one** exact interior certificate—total or component—is
enough. More sharply, it now proves that the three intended `F⁰` corners are
exact source-table points, form a genuine two-dimensional triangle, and
determine the exact convex hull of the canonical component. No further
graph-theoretic, nondegeneracy, upper-support, or propagation theorem is
missing; only the filled lower inclusion is.

## 8. Verification

The exact target builds succeed:

```text
lake build +EEPRH.HatHull.CAPWindowPrimitivity:olean
lake build +EEPRH.HatHull.CAPWindowSeedInteriorCertificate:olean
lake build +EEPRH.HatHull.CAPFWindowTriangleVertices:olean
lake env lean EEPRH/HatHull/CAPFWindowTriangleUpperBound.lean
```

No `sorry`, admitted theorem, floating-point computation, or new axiom is
used in these modules.
