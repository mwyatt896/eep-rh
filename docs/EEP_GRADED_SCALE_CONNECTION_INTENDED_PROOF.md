# Intended proof of the graded Hat scale connection

## Executive correction

The connection should not try to make all five *collapsed scalar
coordinates* transform identically.  That conflicts with the two native Fold
products.  The correct carrier retains the tensor degree of every Fold
output:

\[
  p,a,o\in L,
  \qquad
  c\in L^{\otimes2},
  \qquad
  b\in L^{\otimes3},
\]

where \(L\) is the atomic Hat scale line.  The scale connection on the
composite roles is then the tensor-product connection induced by the atomic
Hat refinement.  The Euler--Mellin readout is preserved *covariantly*: its
zero and its normalized value are independent of the selected scale frame,
although its raw coordinate carries its natural degree.

![Graded Hat scale-connection proof roadmap](figures/graded_hat_scale_connection_proof_roadmap.png)

## Executed result

The finite graded connection has now been constructed and audited in Lean.

| Component | Result |
|---|---|
| Authenticated atomic occurrence lift | complete; reused as a real-linear Hilbert isometry |
| Degree-two and degree-three tensor carriers | complete |
| Tensor coarsenings and exact recovery | complete |
| Native tensor Folds | complete |
| Fold/refinement commutation | complete for both Folds |
| Scale weights | complete; forced weights are `(1,1,1,2,3)` |
| Covariant coarsening/readout | complete |
| Zero-set preservation under nonzero frame change | complete |
| Positive degree-two detail decomposition | complete |
| Parameter-weighted passivity | **not derived**; for every nonzero collar state it is equivalent to `m(s)^2 <= 1` |

The implementation is
`EEPRH/AnalyticEEP/NativeEulerCAPGradedScaleConnection.lean`; its axiom audit
is `EEPRH/Tests/NativeEulerCAPGradedScaleConnectionAudit.lean`.

The calculation resolves the scale/Fold mismatch exactly, but it also
corrects the originally intended Theorem 6 below.  A genuine occurrence lift
has zero incidence detail for *every* parent tensor, whether or not the point
is a Xi zero.  Its parameter-weighted norm is

\[
  \|m(s)^2 W^{[2]}c\|=m(s)^2\|c\|.
\]

Consequently, for nonzero `c`, contractivity is equivalent to

\[
  m(s)^2\le 1
  \quad\Longleftrightarrow\quad
  \operatorname{Re}(s)\le\tfrac12.
\]

Thus vanishing occurrence detail does not itself establish passivity.  Any
closing argument must provide an additional, independently constructed
arithmetic CAP routing/colligation law whose complementary reservoir absorbs
the parameter-weighted excess at a Xi zero.  Merely declaring the scaled
tensor lift contractive would insert the desired half-plane conclusion.

## Existing finite ingredients

The current formalization already supplies the following inputs.

1. The twenty-two authenticated CAP occurrences and the normalized
   occurrence lift \(W_n\).
2. A positive finite occurrence energy and the identity
   \(W_n^*W_n=I\).
3. The source-derived Fold laws

   \[
     c=ap,
     \qquad
     b=oc.
   \]

4. Their exact tangent boundary map and the proof that the Fold-compatible
   tangent has degrees \((1,1,1,2,3)\).
5. The intrinsic CAP outer boundary and Mellin amplitude as projections of
   the same finite Euler current.
6. Refinement covariance, finite Green telescoping, critical reflection, and
   the final critical-line implication once positive zero-mode admission is
   available.

The new work is therefore a dependency inversion of the scale carrier, not a
new Euler encoding.

## Theorem 1 — atomic scale line

For every hierarchy depth \(n\), define the atomic finite Hilbert carrier

\[
  L_n := \ell^2(\operatorname{Occ}_n;\mathbb E),
\]

where \(\mathbb E\) is the EEP phase coefficient space and occurrences retain
their parent, child slot, orientation, and displacement labels.

The existing normalized occurrence lift becomes

\[
  W_n:L_n\longrightarrow L_{n+1}.
\]

The first theorem is

\[
  \langle W_nx,W_ny\rangle_{n+1}
  =\langle x,y\rangle_n,
\]

and hence

\[
  W_n^*W_n=I.
\]

This is the atomic geometric scale law.  It contains no spectral parameter.

### Lean target

Package the already-proved occurrence-energy identity as an actual linear
isometry `atomicHatScaleIsometry n` rather than only an equality of squared
norms.

## Theorem 2 — tensor-power transport

Define recursively

\[
  L_n^{[0]}:=\mathbb E,
  \qquad
  L_n^{[d+1]}:=L_n\otimes L_n^{[d]}.
\]

The induced transport is

\[
  W_n^{[d]}:=W_n^{\otimes d}.
\]

Prove by induction on \(d\):

\[
  (W_n^{[d]})^*W_n^{[d]}=I,
\]

and for pure tensors,

\[
  W_n^{[d]}(x_1\otimes\cdots\otimes x_d)
  =W_nx_1\otimes\cdots\otimes W_nx_d.
\]

Define the role-degree function

\[
  \deg(p)=\deg(a)=\deg(o)=1,
  \qquad
  \deg(c)=2,
  \qquad
  \deg(b)=3.
\]

The finite graded carrier is then

\[
  \mathcal G_n
  :=L_n\times L_n\times L_n\times L_n^{[2]}\times L_n^{[3]}.
\]

## Theorem 3 — native tensor Fold

Do not multiply the Fold outputs down to a degree-one scalar carrier.  Define
the lifted Folds

\[
  F_1(a,p):=a\otimes p\in L_n^{[2]},
\]

and

\[
  F_2(o,c):=o\otimes c\in L_n^{[3]}.
\]

The intrinsic Euler source becomes

\[
  X_n(s)
  =\bigl(p_n(s),a_n(s),o_n(s),
    a_n(s)\otimes p_n(s),
    o_n(s)\otimes a_n(s)\otimes p_n(s)\bigr).
\]

Authentication is local: all factors entering a Fold retain the same
published junction/occurrence label.  This prevents the tensor carrier from
combining unrelated tile locations.

## Theorem 4 — commuting scale connection

Let

\[
  m(s)=\eta^{\operatorname{Re}(s)-1/2}>0
\]

be the analytic scalar attached to one atomic hierarchy step.  Define

\[
  \mathcal W_{s,n}^{[d]}:=m(s)^d W_n^{[d]}.
\]

The central finite commuting identities are

\[
  \mathcal W_{s,n}^{[2]}F_1(a,p)
  =F_1(\mathcal W_{s,n}^{[1]}a,
       \mathcal W_{s,n}^{[1]}p),
\]

and

\[
  \mathcal W_{s,n}^{[3]}F_2(o,c)
  =F_2(\mathcal W_{s,n}^{[1]}o,
       \mathcal W_{s,n}^{[2]}c).
\]

These follow from tensor functoriality, not from a zero or centeredness
hypothesis.  Differentiating at the identity recovers the already-proved
weights

\[
  (1,1,1,2,3)
\]

and the coordinate correction

\[
  (0,0,0,qc,2qb).
\]

This is the geometry-derived scale connection: one atomic scale action is
applied once for each atomic factor represented by the composite tile
current.

## Theorem 5 — covariant Euler--Mellin readout

Let

\[
  R_{d,n}:L_n^{[d]}\longrightarrow\mathbb E
\]

be the authenticated coarsening followed by multiplication of the \(d\)
atomic factors.  Prove

\[
  R_{d,n+1}\mathcal W_{s,n}^{[d]}
  =m(s)^d R_{d,n}.
\]

This is the correct meaning of preserving the readout.  The raw scalar is a
degree-\(d\) coordinate, so it is not literally unchanged.  Because
\(m(s)\ne0\), however,

\[
  R_{d,n}(x)=0
  \quad\Longleftrightarrow\quad
  R_{d,n+1}(\mathcal W_{s,n}^{[d]}x)=0.
\]

Equivalently, after dividing by the accumulated nonzero frame factor, the
normalized readout commutes exactly with refinement.

For the Euler current, identify

\[
  \Xi_{n}(s)=R_{3,n}(b_n(s)),
  \qquad
  M_n(s)=R_{2,n}(c_n(s)).
\]

Then Xi closure is scale invariant and the Mellin witness carries degree two.

## Theorem 6 — positive zero-mode admission

Tensor powers inherit positive Hilbert energies.  Introduce the degree-two
occurrence lift, legal projection, and detail projection

\[
  J_{s,n}^{[2]},
  \qquad
  P_n^{[2]},
  \qquad
  D_n^{[2]}.
\]

The finite Pythagorean identity is

\[
  \|W_n^{[2]}J_{s,n}^{[2]}c\|^2
  =\|P_n^{[2]}W_n^{[2]}J_{s,n}^{[2]}c\|^2
   +\|D_n^{[2]}W_n^{[2]}J_{s,n}^{[2]}c\|^2.
\]

The originally proposed incidence theorem was

\[
  \Xi_n(s)=0
  \quad\Longrightarrow\quad
  D_n^{[2]}W_n^{[2]}J_{s,n}^{[2]}c_n(s)=0,
\]

together with

\[
  c_n(s)\ne0.
\]

The executed tensor construction proves something stronger but less useful:
this detail vanishes for every genuine occurrence lift, without any Xi-zero
hypothesis.  The unweighted witness therefore lies in an isometric positive
channel:

\[
  \|P_n^{[2]}W_n^{[2]}J_{s,n}^{[2]}c_n(s)\|
  =\|c_n(s)\|.
\]

That identity concerns `W`, not the parameter-weighted map `m(s)^2 W`.
The latter is contractive exactly in the desired half-plane.  The valid next
theorem must therefore construct a separate CAP projection/reservoir and
derive its parameter-weighted Green identity from primitive arithmetic
incidence.  It cannot use contractivity or critical-line admission as a
definition.

## Theorem 7 — refinement, telescoping, and completion

Prove that the graded carrier, tensor Folds, projections, and readouts commute
with every authenticated refinement step.  Internal CAP interfaces then
cancel in finite windows.  Uniform energy bounds supply the inverse/direct
limit and yield a completed operator on the global EEP Hilbert carrier.

The completed degree-two arithmetic scale operator has the form

\[
  T_s^{[2]}
  =m(s)^2 P^{[2]}W^{[2]}J_s^{[2]}.
\]

On a nonzero zero-mode witness, the connection gives the exact multiplier
law.  Completion preserves that law; it does not turn an expanding
multiplier into a contraction.  A separate arithmetic CAP
projection/reservoir theorem is therefore still required for passivity.

## Theorem 8 — critical-line consequence

For a zero with nonzero Mellin witness, forward passivity gives

\[
  m(s)^2\le1.
\]

Because \(m(s)>0\) and \(\eta>1\), this yields

\[
  \operatorname{Re}(s)\le\frac12.
\]

Critical reflection supplies the opposite inequality, hence

\[
  \operatorname{Re}(s)=\frac12.
\]

The existing final Mathlib bridge can then translate the native critical-line
law to `RiemannHypothesis`.

## Non-circular acceptance criteria

The construction is acceptable only if all of the following hold.

1. Tensor degrees and connection maps are defined before any zero is chosen.
2. Every Fold factor shares an authenticated CAP occurrence/junction label.
3. The commuting Fold/refinement identities are proved algebraically.
4. Readout preservation is proved as covariance and zero-set invariance, not
   asserted as equality of differently graded raw coordinates.
5. Positive zero-mode admission is derived from primitive CAP incidence.
6. No definition mentions centeredness, forward admission, a critical-line
   predicate, RH, or a square root of a desired energy deficit.

## Expected decision point

Theorems 1--5 are now complete.  The positive-detail part of Theorem 6 is
also complete, but it holds identically and therefore supplies no
parameter-weighted contraction.  Lean proves the exact boundary:

\[
  \|m(s)^2W^{[2]}c\|\le\|c\|
  \quad\Longleftrightarrow\quad
  \operatorname{Re}(s)\le\tfrac12
  \qquad(c\ne0).
\]

The graded connection therefore repairs the Fold mismatch and preserves the
Euler--Mellin zero set, but does not independently establish the RH-strength
admission theorem.  The remaining non-circular route is an arithmetic CAP
colligation with a genuine complementary reservoir whose local Green law is
proved before any zero or critical-line predicate is introduced.
