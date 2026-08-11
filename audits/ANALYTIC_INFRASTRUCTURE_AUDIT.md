# EEP → RH analytic infrastructure audit

Date: 2026-07-29  
Lean: `v4.33.0-rc1`  
Mathlib commit: `5eec30bc56ed5a23be2e27c544a949ba0bceddeb`

## 1. Scope and logical baseline

This audit maps the exact existing Lean/Mathlib infrastructure needed for a
new-math-first EEP-to-RH formalization. It does **not** add axioms, `sorry`,
an opaque RH premise, or a theorem claiming RH.

The current project already proves a substantial finite/combinatorial EEP
source core:

- `EEPRH.HatHull.hatVerifiedEEPSourceCore`
- `EEPRH.HatHull.hierarchySeriesArithmetic`
- `EEPRH.HatHull.hierarchyFold`
- `EEPRH.HatHull.decode_hierarchyFold`
- `EEPRH.HatHull.hierarchyFold_restrict`

It also contains the exact final Mathlib target and a conditional bridge:

- `EEPRH.IsNontrivialRiemannZero`
- `EEPRH.riemannHypothesis_iff`
- `EEPRH.riemannHypothesis_of_eep`
- `EEPRH.riemannHypothesis_of_hat_eep`

However, `EEPRH.exists_eulerEEPRealization_iff_riemannHypothesis` proves that
mere existence of the present abstract `EulerEEPRealization` interface is
logically equivalent to RH. Its reverse implication uses a one-state,
geometry-free model. Consequently that structure cannot be instantiated as a
black box: the analytic EEP carrier, Euler element, evolution, determinant,
and comparison with classical zeta must be independently constructed.

## 2. Recommended analytic carrier

### 2.1 Preferred construction: one fixed `L²` space

The most direct Mathlib route is to construct a probability measure `μ` on a
two-sided Hat hierarchy/hull and define

```lean
abbrev EEPHilbert := MeasureTheory.Lp ℂ 2 μ
```

Relevant declarations:

| Purpose | Declaration | Source |
|---|---|---|
| `L²` inner product | `MeasureTheory.L2.innerProductSpace` | `Mathlib/MeasureTheory/Function/L2Space.lean` |
| completeness of `Lp` | `MeasureTheory.Lp.instCompleteSpace` | `Mathlib/MeasureTheory/Function/LpSpace/Complete.lean` |
| compose with measure-preserving map | `MeasureTheory.Lp.compMeasurePreserving` | `Mathlib/MeasureTheory/Function/LpSpace/Basic.lean` |
| exact norm preservation | `MeasureTheory.Lp.norm_compMeasurePreserving` | same |
| isometry | `MeasureTheory.Lp.isometry_compMeasurePreserving` | same |
| linear isometry | `MeasureTheory.Lp.compMeasurePreservingₗᵢ` | same |
| composition law | `MeasureTheory.Lp.compMeasurePreserving_comp` | same |
| iteration law | `MeasureTheory.Lp.compMeasurePreserving_iterate` | same |
| continuous parameterized composition | `Filter.Tendsto.compMeasurePreservingLp`, `Continuous.compMeasurePreservingLp` | `Mathlib/MeasureTheory/Function/LpSpace/ContinuousCompMeasurePreserving.lean` |
| promote a surjective linear isometry | `LinearIsometryEquiv.ofSurjective` | `Mathlib/Analysis/Normed/Operator/LinearIsometry.lean` |
| convert unitary ↔ linear-isometry equivalence | `Unitary.linearIsometryEquiv` | `Mathlib/Analysis/InnerProductSpace/Adjoint.lean` |

If `σ` is an invertible, measure-preserving scale transformation, composition
with `σ` gives a linear isometry. Composition with `σ⁻¹` proves surjectivity,
so `LinearIsometryEquiv.ofSurjective` produces the unitary scale action.

### 2.2 Constructing the measure

Mathlib defines the projective-limit predicate and uniqueness:

- `MeasureTheory.IsProjectiveMeasureFamily`
- `MeasureTheory.IsProjectiveLimit`
- `MeasureTheory.IsProjectiveLimit.unique`

in `Mathlib/MeasureTheory/Constructions/Projective.lean`. It does **not**
provide a general projective-limit existence theorem for an arbitrary family.

For a finite-state Hat Bratteli/path presentation, the constructive route is
Ionescu–Tulcea:

- `ProbabilityTheory.Kernel.traj`
- `ProbabilityTheory.Kernel.trajFun`
- `ProbabilityTheory.Kernel.isProjectiveLimit_trajFun`
- `ProbabilityTheory.Kernel.trajMeasure`

in `Mathlib/Probability/Kernel/IonescuTulcea/Traj.lean`.

Required new mathematics:

1. derive a stationary transition kernel from the Hat substitution data,
   likely using positive Perron–Frobenius weights;
2. prove it is a Markov kernel;
3. construct the infinite path measure;
4. prove the two-sided scale map is measurable, invertible, and
   measure-preserving;
5. relate the path presentation to the EEP hierarchy/hull used by Fold.

The current `HierarchyPrefix`/`Branch` is one-sided and combinatorial; it
does not yet carry this measurable probability structure.

### 2.3 Alternative: a literal Hilbert direct limit

Available but incomplete infrastructure:

- algebraic module colimit: `_root_.DirectLimit`,
  `DirectLimit.of`, `DirectLimit.lift` in
  `Mathlib/Algebra/Colimit/Module.lean`;
- sequential metric inductive limit: `Metric.InductiveLimit`,
  `Metric.toInductiveLimit`, `Metric.toInductiveLimit_isometry`,
  `Metric.toInductiveLimit_commute`,
  `Metric.dense_iUnion_range_toInductiveLimit` in
  `Mathlib/Topology/MetricSpace/Gluing.lean`;
- inner-product completion:
  `UniformSpace.Completion.innerProductSpace` in
  `Mathlib/Analysis/InnerProductSpace/Completion.lean`;
- extending maps to completions:
  `ContinuousLinearMap.completion`,
  `ContinuousLinearMap.completion_apply_coe` in
  `Mathlib/Topology/Algebra/LinearMapCompletion.lean`.

There is no ready-made analytic Hilbert direct limit preserving vector-space
and inner-product structure. A literal direct-limit approach therefore must
prove from first principles that the inner product is well-defined on the
algebraic colimit, then complete it. The fixed-`L²` route is smaller.

## 3. Scale evolution and the generator

Mathlib supports bounded self-adjoint exponentials:

- `selfAdjoint.expUnitary`
- `selfAdjoint.continuous_expUnitary`
- `Commute.expUnitary_add`

in `Mathlib/Analysis/CStarAlgebra/Exponential.lean`.

Mathlib also has a type for unbounded partially defined operators and basic
self-adjoint facts:

- `IsSelfAdjoint`
- `isSelfAdjoint_def`
- `IsSelfAdjoint.dense_domain`
- `IsSelfAdjoint.isClosed`

in `Mathlib/Analysis/InnerProductSpace/LinearPMap.lean`.

No Stone theorem was found: there is no current theorem taking a strongly
continuous one-parameter unitary group and producing its possibly unbounded
self-adjoint generator.

Recommended proof architecture:

1. first construct the discrete unitary scale action induced by Hat
   inflation/deflation;
2. for finite approximants, construct Hermitian matrices directly;
3. do not make the RH chain depend initially on an unbounded Stone generator;
4. add a bounded generator only if the native EEP construction supplies one,
   using `selfAdjoint.expUnitary`;
5. formalize an unbounded Stone theorem only as a later, separately scoped
   contribution.

## 4. Finite spectral determinants

Mathlib has strong finite-dimensional Hermitian spectral infrastructure in
`Mathlib/Analysis/Matrix/Spectrum.lean`:

- `Matrix.IsHermitian.eigenvalues`
- `Matrix.IsHermitian.eigenvectorBasis`
- `Matrix.IsHermitian.mulVec_eigenvectorBasis`
- `Matrix.IsHermitian.spectral_theorem`
- `Matrix.IsHermitian.charpoly_eq`
- `Matrix.IsHermitian.roots_charpoly_eq_eigenvalues`
- `Matrix.IsHermitian.splits_charpoly`
- `Matrix.IsHermitian.det_eq_prod_eigenvalues`
- `Matrix.IsHermitian.spectrum_eq_image_range`
- `Matrix.IsHermitian.spectrum_real_eq_range_eigenvalues`

Matrix determinants are provided by `Matrix.det`, with the usual determinant
identities in `Mathlib/LinearAlgebra/Matrix/Determinant/Basic.lean`.

Thus, once an independently defined Hermitian EEP operator `H J` exists, one
can define a finite determinant

```lean
def eepDet (J : ℕ) (s : ℂ) : ℂ :=
  Matrix.det ((s - (1 / 2 : ℂ)) • 1 - Complex.I • H J)
```

and prove that every zero of `eepDet J` has real part `1/2` from
`Matrix.IsHermitian.charpoly_eq` or
`Matrix.IsHermitian.roots_charpoly_eq_eigenvalues`.

This step still requires:

1. a concrete finite state space at each scale;
2. a concrete matrix `H J` derived from native EEP rules;
3. a proof `Matrix.IsHermitian (H J)`;
4. a zero-free normalization factor, if one is included;
5. compatibility of `H J` under refinement.

## 5. Locally uniform limits and zero persistence

Mathlib has Weierstrass/local-uniform-limit infrastructure:

- `TendstoLocallyUniformlyOn.differentiableOn`
- `TendstoLocallyUniformlyOn.deriv`
- `Complex.logDeriv_tendsto`

in `Mathlib/Analysis/Complex/LocallyUniformLimit.lean`.

It also has isolated-zero and identity-principle results:

- `AnalyticAt.eventually_eq_zero_or_eventually_ne_zero`
- `AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq`
- `AnalyticOnNhd.eq_of_frequently_eq`

in `Mathlib/Analysis/Analytic/IsolatedZeros.lean`.

No Hurwitz theorem or Rouché theorem was found in this Mathlib revision.
Therefore the following zero-free form of Hurwitz must be proved:

> Let `f n` be holomorphic on a connected open domain and converge locally
> uniformly to a nonzero holomorphic `f`. If every `f n` is zero-free on the
> domain, then `f` is zero-free there.

For the RH chain it suffices to apply this theorem on a small disk around any
putative off-critical zero, or separately on the two open half-planes cut by
the critical line.

Likely first-principles route:

1. formalize the local factorization of an analytic function at a zero using
   existing power-series and isolated-zero results;
2. prove a small-circle lower bound for the limiting function;
3. prove a local Rouché theorem by the argument principle;
4. derive Hurwitz zero persistence.

This is a real Mathlib contribution, but it is independent of the EEP
specific definitions.

## 6. Classical zeta, completed zeta, and Xi

Mathlib already provides in
`Mathlib/NumberTheory/LSeries/RiemannZeta.lean`:

- `completedRiemannZeta₀`
- `completedRiemannZeta`
- `completedRiemannZeta_eq`
- `differentiable_completedZeta₀`
- `differentiableAt_completedZeta`
- `completedRiemannZeta₀_one_sub`
- `completedRiemannZeta_one_sub`
- `riemannZeta`
- `analyticOn_riemannZeta`
- `riemannZeta_def_of_ne_zero`
- `riemannZeta_eq_mul_completedRiemannZeta₀`
- `RiemannHypothesis`

Mathlib has no named `riemannXi` definition. A convenient entire definition
using the pole-removed completed zeta is

```lean
noncomputable def riemannXi (s : ℂ) : ℂ :=
  (1 / 2 : ℂ) * (s * (s - 1) * completedRiemannZeta₀ s + 1)
```

The correction `+ 1` follows from `completedRiemannZeta_eq`; it gives the
classical expression

```text
(1/2) * s * (s - 1) * completedRiemannZeta s
```

away from `0` and `1`. Entirety follows from
`differentiable_completedZeta₀`. The functional equation follows from
`completedRiemannZeta₀_one_sub`.

The Euler product on `1 < s.re` is already formalized in
`Mathlib/NumberTheory/EulerProduct/DirichletLSeries.lean`:

- `riemannZeta_eulerProduct_hasProd`
- `riemannZeta_eulerProduct_tprod`
- `riemannZeta_eulerProduct`
- `riemannZeta_eulerProduct_exp_log`

An equality between an entire EEP limit and `riemannXi` can be promoted from
an open subset of `1 < s.re` to all `ℂ` using
`AnalyticOnNhd.eq_of_frequently_eq`, once both sides are independently proved
entire.

Required new lemmas:

1. `riemannXi_differentiable`;
2. `riemannXi_one_sub`;
3. `riemannXi_eq_completedRiemannZeta` away from `0,1`;
4. `riemannXi_eq_zero_iff_nontrivialZetaZero` in the relevant region;
5. the EEP Euler-product expression equals `riemannXi` on `1 < s.re`;
6. global equality by the identity principle.

## 7. Concrete module plan

The following dependency order avoids assuming the target:

1. `EEPRH/Analytic/PathMeasure.lean`
   - construct the Hat path/hull probability measure;
   - prove finite-cylinder formulas and projective consistency.

2. `EEPRH/Analytic/EEPHilbert.lean`
   - define `EEPHilbert := Lp ℂ 2 μ`;
   - embed finite cylinder observables isometrically;
   - prove density of cylinder observables.

3. `EEPRH/Analytic/ScaleUnitary.lean`
   - define the invertible scale map;
   - prove measurable and measure-preserving;
   - construct its unitary pullback action.

4. `EEPRH/Analytic/EulerExpression.lean`
   - define a native EEP expression language using EEP addition, Fold,
     inflation, and completion;
   - define the completed Euler expression without referring to zeta zeros;
   - prove evaluation commutes with scale and completion.

5. `EEPRH/Analytic/FiniteEulerOperator.lean`
   - define finite EEP Hermitian matrices `H J`;
   - prove Hermiticity;
   - define finite spectral determinants;
   - prove all finite determinant zeros lie on `re = 1/2`.

6. `EEPRH/Analytic/DeterminantConvergence.lean`
   - choose and prove the normalization;
   - prove local-uniform convergence of finite determinants to an entire
     `eepXi`.

7. `EEPRH/Analytic/Hurwitz.lean`
   - prove the zero-free Hurwitz theorem from first principles.

8. `EEPRH/Analytic/ClassicalXi.lean`
   - define `riemannXi`;
   - prove entirety, functional equation, and the nontrivial-zero bridge.

9. `EEPRH/Analytic/EulerIdentification.lean`
   - identify `eepXi` with the classical Euler product on `1 < re`;
   - globalize to `eepXi = riemannXi` by analytic uniqueness.

10. `EEPRH/Analytic/Riemann.lean`
    - transfer the critical-line zero theorem to
      Mathlib's `RiemannHypothesis`.

11. `EEPRH/Analytic/AxiomAudit.lean`
    - `#print axioms` for every promoted theorem;
    - reject any dependency on `EulerEEPRealization`,
      `HatEulerEEPData`, RH, or an equivalent positivity premise.

## 8. Exact proof obligations not supplied by Mathlib or the current project

The irreducible new obligations are:

1. a two-sided measurable Hat/EEP carrier and invariant probability measure;
2. a native invertible scale action on that carrier;
3. an independently defined completed Euler expression inside EEP;
4. finite Hermitian operators derived from the same expression;
5. a proved normalization and locally uniform determinant convergence;
6. a Hurwitz/Rouché zero-persistence theorem;
7. equality of the EEP limit with classical Xi from the existing Euler
   product, followed by analytic continuation;
8. the final Xi-zero/nontrivial-zeta-zero translation.

These are proof-engineering obligations, not permission to insert an
assumption. Completing them would turn the present conditional RH interface
into a source-derived formal proof.

## 9. Recommended immediate implementation slice

The first independently checkable vertical slice is:

1. define `riemannXi` from `completedRiemannZeta₀`;
2. prove its entirety and functional equation;
3. define one finite Hermitian EEP matrix and its determinant;
4. prove the determinant's zeros lie on the critical line;
5. state the exact local-uniform convergence and Hurwitz interfaces without
   assuming either;
6. run `#print axioms`.

This slice exercises the exact Mathlib APIs and fixes the analytic interface
before the much larger Hat measure/operator construction.
