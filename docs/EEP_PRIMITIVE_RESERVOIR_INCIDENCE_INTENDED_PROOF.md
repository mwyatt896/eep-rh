# The Primitive Reservoir-Incidence Theorem

## Intended non-circular proof and Lean construction plan

![The corrected three-boundary arithmetic--scale bridge](figures/three_boundary_arithmetic_scale_bridge.png)

![From primitive Hat incidence to the reservoir theorem](figures/primitive_reservoir_theorem_roadmap.png)

## 1. Where this fits

The current formal development contains two independently defined boundary
currents.

The degree-two hierarchy collar carries

\[
\Phi_{\mathrm{scale},n}(s,\psi_n)
=2m(s)^2\bigl(1-m(s)^2\bigr)\|\psi_n\|^2,
\qquad
m(s)=\eta^{\operatorname{Re}(s)-1/2}.
\tag{1}
\]

The source-facing Euler Fold port carries

\[
\Phi_{\mathrm{Euler},n}(s).
\tag{2}
\]

At a closed Euler boundary, the second flux is zero.  The Wave-41 sign audit
proves that the two ports cannot be the entire boundary of a lossless
all-parameter complex: on the strict left half-plane, (1) is positive for a
nonzero state while (2) is nonpositive.

The corrected local law therefore has a third boundary:

\[
\boxed{
\Phi_{\mathrm{scale},n}-\Phi_{\mathrm{Euler},n}
=R_{n+1}-R_n.}
\tag{3}
\]

The purpose of the next construction is to derive (R_n) from primitive
oriented Hat/CAP faces.  It may not be defined as the cumulative mismatch in
(3).

## 2. Physical intuition

Imagine comparing two cross-sections of a lossless pipe.  The incoming and
outgoing flow rates need not agree at each instant if the section between
them stores energy in an eddy or plenum.  Conservation reads

\[
\text{outflow}-\text{inflow}
=\text{stored energy after}-\text{stored energy before}.
\]

Here:

- the Euler port is the arithmetic inflow;
- the graded hierarchy port is the scale outflow;
- the Hat collar between hierarchy levels is the storage region;
- (R_n) is the oriented flux on its interface.

This analogy does **not** license inventing a reservoir of whatever size is
needed.  The reservoir must be the literal side boundary of the same finite
Hat/CAP cell whose other faces produce the Euler and scale ports.

## 3. The finite geometric object

### 3.1 Existing data

At every authenticated occurrence (\omega) there are five role faces

\[
(p,a,o,c,b)
\]

and two Fold cells

\[
a\cdot p=c,
\qquad
o\cdot c=b.
\]

The existing carrier has 110 role faces and 44 Fold cells.  Its Fold
coboundary is proved, and the graded variation with degrees

\[
(1,1,1,2,3)
\tag{4}
\]

is a cocycle at every spectral parameter.

### 3.2 Add the hierarchy direction

For each Fold cell (F), occurrence (\omega), and adjacent pair of hierarchy
levels (n,n+1), form the oriented product prism

\[
P(F,\omega,n)=F\times[n,n+1].
\tag{5}
\]

Its boundary is determined by the cellular product rule

\[
\partial(F\times I)
=(\partial F)\times I+F\times\partial I.
\tag{6}
\]

The horizontal faces in (6) are the Fold/arithmetic faces.  The top and
bottom faces are the hierarchy traces.  The remaining vertical side faces
are the candidate reservoir faces.  Their signs are forced by orientation,
not by an energy equation.

In Lean the new finite types should have the schematic form

```lean
inductive ReservoirSideKind
  | primeSide | archimedeanSide | poleSide
  | collarSide | boundarySide

structure AuthenticatedReservoirFace where
  occurrence : CAPOccurrence
  side : ReservoirSideKind
  orientation : Orientation
  depth : Int

structure FoldScalePrism where
  occurrence : CAPOccurrence
  junction : CrossRoleScaleJunction
  depth : Int
```

The actual implementation should reuse the existing authenticated occurrence
and orientation types rather than duplicate them.

## 4. The chain-level theorem

Define the prism boundary map by (6), then sum the two Fold prisms at each
occurrence.  Glue equal role faces with opposite orientations.  Prove a
fixed-point-free involution on all internal faces.  After cancellation, the
boundary must be computed as

\[
\boxed{
\partial Q_{N,n}(s)
=\iota_{\mathrm{scale}}\Gamma_{\mathrm{scale},n}(s)
-\iota_{\mathrm{Euler}}\Gamma_{\mathrm{Euler},n}(s)
+\iota_R\rho_{N,n+1}(s)
-\iota_R\rho_{N,n}(s).}
\tag{7}
\]

Here (\rho_{N,n}) is a vector on authenticated reservoir faces.  It is the
output of the product boundary map.  Equation (7) defines neither its values
nor its norm from a desired deficit.

Required finite theorems:

1. every face in (7) is authenticated by an actual CAP occurrence;
2. internal Fold, occurrence, and hierarchy faces pair with opposite signs;
3. the unmatched faces are exactly the four terms displayed in (7);
4. (\partial^2Q_{N,n}=0) follows from the cellular boundary rules;
5. refinement is a chain map.

## 5. Derive the positive Green form

The chain identity alone gives signed current conservation.  To obtain energy
conservation, use the already-authenticated occurrence weights to define the
Hilbert metric on reservoir faces:

\[
\langle x,y\rangle_R
=\sum_{f\in\mathcal F_R}\mu_f\langle x_f,y_f\rangle,
\qquad \mu_f>0.
\tag{8}
\]

The weights (\mu_f) must come from CAP/Perron--Frobenius occurrence measure
and the tensor-degree normalization in (4).  They may not depend on a zero of
(\Xi), on the sign of (\operatorname{Re}(s)-1/2), or on the desired residual.

Let

\[
R_{N,n}(s)=\Phi_R(\rho_{N,n}(s))
\tag{9}
\]

be the signed Green flux induced by this fixed metric and orientation.  The
finite matrix theorem to prove is the (J)-unitarity identity for the prism
incidence operator:

\[
U_{N,n}(s)^*J_{\mathrm{out}}U_{N,n}(s)=J_{\mathrm{in}}.
\tag{10}
\]

Equivalently, applying the Green pairing to (7) must produce

\[
\boxed{
\Phi_{\mathrm{scale},n}(s)
-\Phi_{\mathrm{Euler},n}(s)
=R_{N,n+1}(s)-R_{N,n}(s).}
\tag{11}
\]

This is a finite symbolic identity over the authenticated occurrence labels.
It is not a numerical frontier experiment.  If the incidence-derived matrix
does not satisfy (10), this particular reservoir construction fails; its
coefficients must not be repaired by inserting (11) as a premise.

## 6. Refinement and telescoping

Construct reservoir refinement (W_R) from subdivision of the vertical prism
faces and prove

\[
\partial W_Q=W_{\partial}\partial,
\qquad
\rho_{N,n+1}=W_R\rho_{N,n}.
\tag{12}
\]

The already-formalized hierarchy theorem then gives

\[
\sum_{n=-L}^{L}
\bigl(\Phi_{\mathrm{scale},n}
-\Phi_{\mathrm{Euler},n}\bigr)
=R_{N,L+1}-R_{N,-L}.
\tag{13}
\]

Internal reservoir interfaces cancel because the same oriented face appears
once as (R_{n+1}) and once as (-R_{n+1}).

## 7. Close the two hierarchy tails independently

EEP supports both inflation and deflation, so the natural completed scale
carrier is bi-infinite.  Prove the primitive Euler reservoir belongs to its
fixed Hilbert completion by an estimate of the form

\[
\|\rho_{N,n}(s)\|_R
\le C_{N,s}
\left(e^{-c\eta^n}+e^{-c\eta^{-n}}\right).
\tag{14}
\]

The two decays must be derived from the native theta/Archimedean source and
the CAP refinement weights.  They may not use a hypothesis about the
location of a zero.  Equation (14) implies

\[
R_{N,n}(s)\longrightarrow0
\quad(n\to\pm\infty).
\tag{15}
\]

Taking (L\to\infty) in (13) yields global flux matching.  The Euler cutoff
limit (N\to\infty) is then taken using the already-proved source convergence
on its initial domain and the separately established analytic continuation.

## 8. Zero-mode consequence

At an intrinsic completed Euler zero,

\[
\Phi_{\mathrm{Euler}}(s)=0.
\tag{16}
\]

Equations (13)--(15) give

\[
\sum_{n\in\mathbb Z}\Phi_{\mathrm{scale},n}(s)=0.
\tag{17}
\]

For fixed (s), every nonzero summand has the same scalar factor:

\[
\Phi_{\mathrm{scale},n}(s)
=2m(s)^2(1-m(s)^2)\|\psi_n\|^2.
\tag{18}
\]

For a nonzero Mellin hierarchy witness,

\[
\sum_n\|\psi_n\|^2>0.
\]

Thus (17) and (18) imply

\[
m(s)=1,
\qquad
\operatorname{Re}(s)=\frac12.
\tag{19}
\]

This is the downstream implication.  It becomes an independent proof only
after the primitive incidence identity (10)--(11), refinement (12), and the
zero-independent tail estimate (14) are constructed.

## 9. Lean theorem sequence

The implementation should be accepted only if it reaches the following
dependency order:

```lean
theorem foldScalePrism_boundary_decomposition : ...
theorem internalReservoirFaces_pair : ...
theorem primitiveReservoir_green_identity : ...
theorem reservoirRefine_chainMap : ...
theorem finitePrimitiveReservoir_telescopes : ...
theorem intrinsicEulerReservoir_mem_completion : ...
theorem intrinsicEulerReservoir_tendsto_zero_atTop : ...
theorem intrinsicEulerReservoir_tendsto_zero_atBot : ...
theorem completedArithmeticScaleFluxMatch : ...
theorem centered_of_completedEulerZero : ...
```

The final audit must show no dependency on:

- `RiemannHypothesis`;
- a critical-line or half-plane premise;
- universal weighted admission;
- a reservoir defined as a cumulative mismatch;
- a square root of the desired energy deficit;
- a million-state or other sampled frontier.

## 10. Acceptance and failure criteria

The route passes only if:

1. the reservoir vector is produced before any Green-flux equality;
2. its orientations and coefficients come from the product-cell boundary;
3. its positive metric comes from authenticated occurrence weights;
4. the finite (J)-unitarity identity is proved symbolically;
5. refinement transports the same reservoir faces;
6. both completion tails vanish by independent analytic estimates;
7. the zero-mode conclusion uses the resulting theorem rather than a field
   inserted into the definition of complete EEP.

If the primitive incidence matrix fails (10), or if the Euler reservoir does
not satisfy the independent two-tail estimate, the proposed RH route remains
incomplete.  That outcome would be a precise obstruction, not a reason to
rename the desired residual as geometry.

## 11. Execution result

The first finite phase has now been executed in
`NativeEulerCAPPrimitiveReservoirIncidence.lean`.

The construction forms the vertical side as the difference between the
Fold-compatible graded motion and the uniform hierarchy motion on the same
five-role, twenty-two-occurrence carrier.  Lean proves the product identity

\[
d(\Gamma_{\rm graded}-\Gamma_{\rm uniform})
=-d\Gamma_{\rm uniform}
\]

and computes the resulting authenticated boundary, at every occurrence, as

\[
\rho_{\partial}(s)
=\bigl(q_s c_s,\;q_s b_s\bigr),
\qquad q_s=1-m_s.
\]

The vertical side has zero primitive prime, Archimedean, and pole
coordinates; its collar coordinate is \(q_sc_s\), and its boundary coordinate
is \(2q_sb_s\).  Internal hierarchy interfaces pair with opposite
orientations, and their finite sum telescopes to the two exterior interfaces.

The side is also serialized in the canonical positive occurrence Hilbert
metric using the authenticated reciprocal-child-count weights.  The lift is
isometric and coarsens back to the exact primitive parent state.  On a
nonzero collar its energy satisfies the exact symbolic criterion

\[
E_R(s)=0
\quad\Longleftrightarrow\quad
\operatorname{Re}(s)=\frac12,
\]

and hence \(E_R(s)>0\) away from the center.

This both advances and narrows the route.  The missing source/collar
*incidence row* now exists; it was not necessary to invent its coefficients.
However, its positive occurrence energy does not independently vanish at the
two completed hierarchy tails.  Declaring that it does, for every closed
Euler zero with nonzero collar, would declare the center-selection theorem.
The remaining valid task is therefore a separate arithmetic theta/CAP tail
or gluing theorem that makes the independently constructed side current close
at an Euler zero.  It cannot be obtained from Fold cocycle legality alone.
