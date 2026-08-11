# The authenticated mixed cross-role/scale incidence theorem

## Exact intended proof and acceptance criteria

### Executive statement

The oriented/Krein carrier has removed the earlier sign obstruction.  The
remaining failure occurs one layer earlier: the current formalization has an
authenticated arithmetic Fold complex and an authenticated scale prism, but
it compares their traces only *after* they have been constructed separately.
For the canonical nonzero Euler current that comparison closes exactly when
the spectral parameter is centered.  It therefore cannot be used as the
independent reason that the parameter must be centered.

The proposed repair is to construct a single finite mixed cellular complex in
which both traces are boundaries of the same oriented CAP current.  The new
ingredient is a scale-memory seam obtained from actual parent/child collar
incidence.  Its boundary carries the local difference between Fold grading and
uniform hierarchy motion from scale `n` to scale `n + 1`.

This is not yet a proof.  It is the exact next theorem and a falsifiable route.
If the required chain map cannot be derived from the authenticated collared
Hat/CAP incidence data, the route fails and the gluing law must not be added by
definition.

![Why the old prism fails and what the mixed cell must add](assets/eep-mixed-cross-role-repair-overview-v1.png)

## 1. What is already constructed

Four ingredients are already formal and should be reused rather than rebuilt.

1. **The finite arithmetic Fold complex.**  Its face carrier is
   `CrossRoleScalePort × CAPOccurrence`: five arithmetic roles over each of the
   twenty-two authenticated CAP occurrences.  Its two local Fold rows encode

   \[
   c=a p,
   \qquad
   b=o c.
   \]

   The corresponding tangent boundary is already proved occurrence by
   occurrence.

2. **The graded scale cocycle.**  The primitive roles have degree one, the
   collar has degree two, and the outer boundary has degree three:

   \[
   (p,a,o,c,b)\longmapsto (1,1,1,2,3).
   \]

   This graded motion is a legal Fold tangent for every parameter.

3. **The parent/child scale prism and reservoir side.**  Subtracting uniform
   hierarchy motion from graded Fold motion produces the exact local side
   current

   \[
   (0,0,0,qc,2qb),
   \]

   together with an authenticated boundary trace.  Oriented internal prism
   endpoints telescope exactly.

4. **The adjacent-degree oriented/Krein carrier.**  For
   `m = hierarchyMultiplier(point)`, Lean proves

   \[
   [\kappa_m(x),\kappa_m(x)]_J
   =2m^2(1-m^2)\lVert x\rVert^2.
   \]

   Thus strict-right parameters are represented by negative oriented flux;
   the former “nonnegative square cannot represent the sign” obstruction is
   gone.

The missing fact is not another metric.  It is one authenticated incidence
operator whose boundary contains both the Fold trace and the hierarchy trace.

## 2. Why the existing prism cannot prove the result

At present there are two separately calibrated meters:

- the arithmetic meter reads whether the nonlinear Euler Fold closes;
- the hierarchy meter reads how the same state changes under scale.

For the canonical typed current their readings agree exactly at
`Re(s) = 1/2`.  That is a correct characterization, but it is not an
independent derivation of centering.  Declaring the two readings equal would
insert the conclusion being sought.

The physical analogy is two gauges mounted on different pipes.  Their equality
does not follow from conservation until one proves that both gauges are ports
of the same lossless junction.  The proposed mixed incidence complex is that
single junction.  Its memory seam is the local eddy/reservoir that transports
an imbalance to the next inflation collar instead of deleting it.

## 3. The proposed finite mixed complex

Let `A_*` denote the existing arithmetic Fold complex and `S_*` the oriented
parent/child scale-seam complex.  Construct, from collared CAP incidence, a
parameter-independent chain map

\[
\Gamma:A_*\longrightarrow S_*.
\]

`Gamma` is not a spectral coefficient and is not chosen from a desired norm
defect.  Its entries may use only:

- the published CAP parent/child occurrence;
- edge and vertex orientation;
- chirality;
- the exact AP cellular boundary;
- substitution/refinement incidence; and
- the already-authenticated role grading.

The mixed carrier is the mapping cone

\[
\operatorname{Mix}_*:=\operatorname{Cone}(\Gamma),
\]

with total boundary, up to the fixed cellular sign convention,

\[
D_{\mathrm{mix}}(a,m)
=
\bigl(d_{\mathrm{Fold}}a,
      \Gamma a-d_{\mathrm{scale}}m\bigr).
\]

Equivalently, the operator is the block boundary

\[
D_{\mathrm{mix}}
=
\begin{pmatrix}
d_{\mathrm{Fold}}&0\\
\Gamma&-d_{\mathrm{scale}}
\end{pmatrix}.
\]

The first load-bearing finite identity is

\[
d_{\mathrm{scale}}\Gamma
=
\Gamma d_{\mathrm{Fold}}.
\tag{M1}
\]

It follows solely from matching oriented edges and `boundary-of-boundary = 0`.
It gives

\[
D_{\mathrm{mix}}^2=0.
\tag{M2}
\]

This is the precise sense in which arithmetic and scale become one cellular
law rather than two traces compared afterward.

## 4. The scale-memory seam

For every authenticated parent occurrence at depth `n`, introduce the
oriented collar strip joining that parent to its substituted children.  A
candidate Lean carrier is conceptually

```lean
structure AuthenticatedScaleMemoryFace where
  occurrence : CAPOccurrence
  edge       : AP.Edge
  endpoint   : HierarchyEndpoint
  orientation : Fin 2
```

The final type should reuse the strongest existing collared edge/vertex type;
the displayed structure is a specification, not permission to replace the
geometry by unconstrained labels.

The memory current `M_n` is read from this strip.  The local mixed boundary
must prove, rather than define from its right-hand side,

\[
\Phi_{\mathrm{scale},n}
-\Phi_{\mathrm{arith},n}
=M_{n+1}-M_n+\mathcal D_n+\mathcal B_n.
\tag{M3}
\]

Here:

- `Phi_scale,n` is the adjacent-degree oriented/Krein scale flux;
- `Phi_arith,n` is the Euler-facing external flux;
- `M_{n+1}-M_n` is the oriented memory transport;
- `D_n` is a positive local detail energy determined by the cell partition;
- `B_n` is the genuine exterior Euler boundary contribution.

Neither `D_n` nor `M_n` may be defined as the square root or residual of the
desired equality.  They must be explicit reads of authenticated cells.

## 5. The finite proof, lemma by lemma

### Lemma A — authenticated seam construction

Construct all scale-memory faces from the collared parent/child substitution
and prove that their endpoints are genuine matching CAP edges or vertices.
This is where a missing cross-role edge must either be found or the route must
be rejected.

### Lemma B — chain-map identity

Prove (M1) by finite symbolic calculation over the exact incidence tables.
No spectral parameter, Xi value, norm inequality, or zero premise is allowed.

### Lemma C — total boundary squares to zero

Deduce (M2) algebraically from Lemma B and the two existing chain-complex
identities.  This proves that the new junction conserves the complete oriented
current locally.

### Lemma D — canonical Euler current is locally admitted

Insert the existing prime, Archimedean, pole, collar, and boundary currents
into `Mix_*` and prove the mixed boundary equations before assuming a zero.
The arithmetic dependence belongs to the current; the incidence operator is
fixed independently of it.

### Lemma E — finite Green identity

Equip the mixed boundary with the already-constructed adjacent-degree `J`
metric and prove (M3) by cellular summation by parts.  All internal oriented
edges must occur twice with opposite signs.  The only uncancelled terms are
the detail cells, two memory endpoints, and the true Euler exterior.

### Lemma F — inflation telescoping

Sum (M3) from scale `0` through `N-1`.  Pairwise internal memory seams cancel:

\[
\sum_{n<N}
  (\Phi_{\mathrm{scale},n}-\Phi_{\mathrm{arith},n})
=
M_N-M_0
+\sum_{n<N}\mathcal D_n
+\sum_{n<N}\mathcal B_n.
\tag{M4}
\]

This step is structural induction over substitution depth, not numerical
sampling.

### Lemma G — completion and tail control

Prove from the explicit memory-cell weights, the Pisot contraction of the
internal window, and the already-established theta-tail estimates that the
completed canonical current has

\[
M_N\longrightarrow0
\]

in the required completed norm.  This estimate must be uniform on the stated
parameter domain and proved without assuming critical-line location.

## 6. Zero-mode consequence if the mixed theorem succeeds

At a completed Euler/Xi zero, the genuine exterior Euler term vanishes.  After
telescoping and passing to the completed limit, the mixed Green identity gives
an independently derived nonnegative constraint on the oriented scale flux.
In its strongest lossless form the remaining flux is zero; in the more general
form it equals a sum of positive detail energies.  Either form rules out a
negative strict-right flux for a nonzero state:

\[
2m^2(1-m^2)\lVert x\rVert^2\ge0
\quad\Longrightarrow\quad
m\le1.
\]

For the hierarchy multiplier this is the forward half-plane conclusion.
Reflection supplies the reverse inequality, yielding centering.  This final
deduction is routine *only after* Lemmas A–G have been proved independently.

It is not valid to define the mixed seam by demanding this conclusion.

![Construction and proof roadmap](assets/eep-mixed-incidence-proof-roadmap-v1.png)

## 7. Lean implementation plan

The implementation should be split so that failure at the finite gate stops
the route before analytic completion.

1. `NativeEulerCAPMixedScaleMemoryFaces.lean`
   - the collared oriented memory-face type;
   - projections to AP edge/vertex and CAP occurrence;
   - authentication and finiteness theorems.

2. `NativeEulerCAPMixedIncidenceChainMap.lean`
   - `mixedIncidenceGamma`;
   - proof of `d_scale ∘ Gamma = Gamma ∘ d_Fold`;
   - an explicit theorem that `Gamma` is independent of `s`.

3. `NativeEulerCAPMixedTotalComplex.lean`
   - mapping-cone carrier and `mixedBoundary`;
   - `mixedBoundary_sq_zero`;
   - restriction lemmas recovering both existing boundaries.

4. `NativeEulerCAPMixedEulerCurrent.lean`
   - canonical Euler current on the mixed carrier;
   - local admission for every parameter;
   - rejection of an artificial route not generated by the incidence rules.

5. `NativeEulerCAPMixedGreenIdentity.lean`
   - the fixed `J` form;
   - explicit detail and memory reads;
   - the one-cell and finite-patch Green identities.

6. `NativeEulerCAPMixedTelescoping.lean`
   - substitution induction;
   - internal seam cancellation;
   - formula (M4).

7. `NativeEulerCAPMixedCompletion.lean`
   - completed current;
   - memory-tail convergence;
   - passage of the finite identity to the limit.

8. `NativeEulerCAPMixedZeroConsequence.lean`
   - exterior closure at an intrinsic Xi zero;
   - forward passivity from the mixed identity;
   - reflection and the conditional RH conclusion.

The last file must import the preceding construction; it must not accept an
admission, passivity, or critical-line premise.

## 8. Non-circular acceptance tests

The route is accepted only if all of the following hold.

| Test | Required result |
|---|---|
| Incidence precedes arithmetic | `Gamma` contains no `s`, `Xi`, zero, or centeredness input |
| Cellular validity | `D_mix^2 = 0` follows from exact incidence |
| Trace recovery | restricting the mixed boundary recovers both existing traces |
| Canonical admission | the Euler current satisfies the local mixed rules before a zero is assumed |
| No residual definition | memory and detail are explicit cell reads, not the desired defect renamed |
| Finite rejection test | a non-incidence-generated fake route is rejected locally |
| Tail theorem | memory decay follows from proved weights and convergence estimates |
| Dependency audit | the final centering theorem has no RH-equivalent hypothesis |

## 9. What this means physically

The arithmetic Fold says how prime, gamma, pole, collar, and boundary currents
combine at one scale.  Inflation says how the same current is distributed over
the next collar.  Those are presently two valid pieces of plumbing with no
proved common manifold.

The mixed cell is the manifold.  Its oriented internal seams ensure that a
current leaving one tile enters its neighbour, while its memory strip ensures
that an imbalance at one scale is carried to the next scale instead of being
discarded.  When all cells are assembled, interior seams cancel and only true
external boundaries remain.  This is the geometric mechanism capable of
turning a local Hat/CAP conservation law into a global arithmetic–scale law.

The crucial word is **capable**.  The existence of the required authenticated
chain map is the theorem to prove; it is not guaranteed merely by the presence
of aperiodicity, chirality, or the oriented metric.

