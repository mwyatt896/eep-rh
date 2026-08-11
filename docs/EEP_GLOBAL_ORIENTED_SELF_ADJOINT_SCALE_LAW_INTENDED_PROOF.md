# Intended proof of the global oriented/self-adjoint scale law

## Executive statement

The next theorem must not identify a nonnegative local detail square with a
signed strict-right flux.  Those are different objects:

- local detail energy is an unoriented quantity of the form
  \(\lVert d\psi\rVert^2\ge 0\);
- scale flux is an oriented boundary pairing, so its sign records whether
  current enters or leaves a finite hierarchy collar.

The correct construction uses the signed flux as the boundary form of a
global scale operator.  Internal CAP boundaries cancel in oppositely oriented
pairs.  Theta normalization removes the two exterior tails.  The resulting
operator pencil is symmetric on its natural closed domain.  A nonzero closed
Euler mode can then have only a real centered spectral parameter.

![From signed CAP flux to a global self-adjoint scale law](figures/eep-global-self-adjoint-scale-law-plan.png)

![Positive energy and signed scale flux play different roles](figures/eep-positive-energy-vs-signed-scale-flux.png)

## 1. What has already been constructed

The desired proof is not starting from zero.  Its ingredients already exist
in separate formal modules.

| Ingredient | Present status | Formal source |
|---|---|---|
| Positive chiral CAP fibre metric | Proved | `NativeChiralCAPPositiveMetric.lean` |
| CAP substitution self-adjoint in that metric | Proved | `NativeChiralCAPPositiveMetric.lean` |
| Theta-normalized hierarchy energy | Proved | `NativeThetaNormalizedGlobalCAPEnergy.lean` |
| Primitive-cell summability and inflation reindexing | Proved | `NativeThetaNormalizedCAPCompletion.lean` |
| Oriented local CAP boundary trace | Proved | `NativeEulerCAPAugmentedSignedGreen.lean` |
| Finite telescoping of oppositely oriented seams | Proved | `NativeEulerCAPAugmentedGreenTelescoping.lean` |
| Graded and centered scale differentials | Proved | `NativeEulerCAPGradedScaleConnection.lean`, `NativeEulerCAPCenteredScaleDifferential.lean` |
| Bilateral theta channels and Xi seam closure | Constructed; analytic laws partly packaged | `NativeBilateralThetaCAPSeam.lean`, `NativeHedenmalmThetaGaugeCandidate.lean` |
| Abstract symmetric-pencil critical-line theorem | Proved | `NativeCenteredThetaGaugePencil.lean` |
| Proposed full-scale completion interface | Specified, but final symmetry and mode equation remain fields | `NativeFullScaleEulerThetaPencil.lean` |

Thus the familiar part is real: local positivity, orientation, two-sided
theta completion, and the final spectral deduction have all been formalized.
The missing theorem is the construction that makes them statements about the
same completed state.

## 2. Physical picture

Think of one finite Hat hierarchy collar as a control volume in a flow
problem.

1. A local defect square measures how much unresolved motion remains inside
   the control volume.  It cannot be negative.
2. The Green boundary form measures oriented transport through the control
   surface.  It can be positive or negative because outward and inward flow
   have opposite signs.
3. Adjacent Hat collars share a boundary with opposite orientations.  When
   the collars are glued, that internal flux cancels.
4. After all finite collars are glued, only the two ends of logarithmic scale
   remain.  The centered theta factor is the envelope that makes these tails
   vanish.
5. What remains is a lossless, two-sided scale channel.  Its infinitesimal
   generator is symmetric—and, after closure, self-adjoint.

The earlier failed identity tried to say “positive eddy energy equals a
negative outward current.”  The corrected law says instead: “the difference
between the two operator pairings equals the oriented current through the
boundary.”  The current vanishes only after global gluing and tail control.

## 3. Common global carrier

Let \(x=\log t\) be logarithmic scale.  At each \(x\), let \(E_x\) be the
finite CAP current fibre equipped with the already-proved positive chiral
metric \(G_x\).  The completed carrier is the direct-integral Hilbert space

\[
  \mathcal H_{\mathrm{CAP}}
  =
  \int_{\mathbb R}^{\oplus} E_x\,d\mu_{\theta}(x),
\]

where \(d\mu_\theta\) is the theta-normalized scale measure obtained from the
primitive-cell completion.

Equivalently, choose the canonical positive square root \(G_x^{1/2}\) and
define the unitary trivialization

\[
  (\mathcal U f)(x)=G_x^{1/2}f(x).
\]

This is not an arbitrary new metric.  The finite-cell energy theorem already
proves that the metric is positive and that simultaneous Hat inflation, CAP
substitution, and contragredient weight transport preserve it.

The initial domain \(\mathcal D_0\) consists of finite-depth, compactly
supported, piecewise-smooth CAP profiles satisfying the authenticated seam
matching rules.  No zero of Xi and no critical-line condition appears in
this definition.

## 4. Gauge and covariant scale generator

Define the visible positive gauge

\[
  L:\mathcal D_0\longrightarrow\mathcal H_{\mathrm{CAP}}
\]

by the existing chiral CAP positive embedding, applied fibrewise.

The covariant logarithmic scale derivative is defined by transporting the
ordinary momentum through the native metric trivialization and adding the
finite centered CAP connection:

\[
  A_{\mathrm{CAP}}
  =
  \mathcal U^{-1}
  \left(-i\frac{d}{dx}+B_{\mathrm{CAP}}(x)\right)
  \mathcal U.
\]

Here \(B_{\mathrm{CAP}}(x)\) is not freely selected.  It is the continuous
completion of the already-constructed centered scale differential—the
difference between Fold-graded motion and uniform hierarchy motion.  Its
finite matrix is obtained from authenticated oriented CAP incidences and the
chiral involution.  The fibre metric theorem is used to prove that
\(B_{\mathrm{CAP}}(x)\) is self-adjoint in the trivialized fibre.

For the generalized pencil used in the existing critical-line theorem, set

\[
  Gf=L(A_{\mathrm{CAP}}f).
\]

If the gauge has a kernel, this definition is made on the full profile before
quotienting; the construction must prove kernel invariance rather than assume
that a scale operator descends through the quotient.

## 5. The finite oriented Green identity

For a finite logarithmic interval \([-N,N]\) and finite CAP depth \(n\), the
main symbolic identity is

\[
\begin{aligned}
 &\langle G_{N,n}f,L_{N,n}g\rangle
 -\langle L_{N,n}f,G_{N,n}g\rangle\\
 &\qquad =-i\,\mathfrak B_{N,n}(f,g),
\end{aligned}
\]

where \(\mathfrak B_{N,n}\) is the signed CAP boundary form.  It is a sum of
oriented pairings, not a norm square.

The proof is finite and local:

1. expand the derivative by summation/integration by parts;
2. expand the CAP connection occurrence by occurrence;
3. use self-adjointness of the chiral CAP companion in the positive metric to
   cancel the bulk connection terms;
4. pair every internal edge with the same edge in the adjacent cell carrying
   the opposite orientation;
5. retain only the two scale endpoints and the unmatched exterior CAP seam.

This is the precise point where the signed boundary form is used correctly.
At no stage is it equated with \(\lVert d f\rVert^2\).

## 6. Telescoping and analytic completion

Let first \(n\to\infty\).  Coherent Hat refinement and the primitive-cell
reindexing theorem make all internal hierarchy seams telescope.  Then let
\(N\to\infty\).  The centered theta estimates must prove

\[
  \lim_{N\to\infty}\mathfrak B_{N,\infty}(f,g)=0
\]

for every \(f,g\) in the completed operator domain \(\mathcal D\).

Consequently,

\[
  \langle Gf,Lg\rangle
  =
  \langle Lf,Gg\rangle,
  \qquad f,g\in\mathcal D.
\]

This is exactly `IsSymmetricCenteredPencil L G`.

For a full self-adjoint statement, the proof then uses the unitary
trivialization.  The free momentum \(-i\,d/dx\) on the bilateral Sobolev
domain is self-adjoint.  If the authenticated CAP connection is bounded
self-adjoint, its addition remains self-adjoint; otherwise the formalization
must prove the standard relative-bound estimate before invoking the same
conclusion.  Conjugating back by \(\mathcal U\) gives the global
self-adjoint scale generator.

Symmetry alone is enough for the real-eigenvalue calculation on an actual
nonzero mode, but self-adjointness supplies the stronger spectral
interpretation and rules out domain ambiguity.

## 7. Admit the intrinsic Euler mode

For the centered spectral parameter

\[
  \alpha(s)=\tau+i\left(\frac12-\sigma\right),
  \qquad s=\sigma+i\tau,
\]

use the already-defined bilateral theta primitive to construct the full CAP
profile \(\Psi_s\).

Three independent statements must be proved:

1. **Tail/domain theorem.**  If \(\Xi(s)=0\), the lower and upper theta
   primitives glue, their exterior seam vanishes, and \(\Psi_s\in\mathcal D\).
2. **Pencil equation.**  The local differentiated-theta identity and the
   centered CAP connection give
   \[
     G\Psi_s+\alpha(s)L\Psi_s=0.
   \]
3. **Visibility.**  The positive chiral embedding and nonzero theta profile
   give \(L\Psi_s\ne0\).

This is the genuinely load-bearing bridge.  It must be derived from the
explicit theta kernel, CAP routing, and tail estimates.  It cannot be a field
called `mode_equation`, and domain membership cannot be inferred merely from
the equation \(\Xi(s)=0\).

## 8. Spectral conclusion

Apply symmetry to \(\Psi_s\):

\[
\begin{aligned}
  G\Psi_s&=-\alpha(s)L\Psi_s,\\
  \langle G\Psi_s,L\Psi_s\rangle
   &=\langle L\Psi_s,G\Psi_s\rangle.
\end{aligned}
\]

Since \(L\Psi_s\ne0\), the two equations force

\[
  \alpha(s)=\overline{\alpha(s)},
\]

so

\[
  \operatorname{Im}\alpha(s)=\frac12-\sigma=0.
\]

Therefore \(\sigma=1/2\).  Once the already-defined EEP Xi response is
identified with Mathlib's completed zeta function, the existing reduction
proves `RiemannHypothesis`.

## 9. Why this is not already complete

The project contains both ends of this proof:

- the concrete finite geometry and its signed Green identities; and
- the abstract theorem that a nonzero mode in a positive symmetric centered
  pencil has real parameter.

It also contains structures named `CenteredThetaCAPPencil` and
`FullScaleEulerThetaHilbertCompletion`.  Those structures state the desired
interface, but their decisive `symmetric` and `mode_equation` members are
data supplied by an inhabitant.  No concrete inhabitant currently derives
both members from the primitive modules above.

Similarly, `CenteredThetaGaugeAnalyticLaws` packages the Mellin identity,
pencil equation, and upper-boundary theorem as fields.  It records the right
analytic target but is not itself their proof.

The intended construction above is therefore an integration theorem, not a
new analogy and not a repeat of the local CAP work.

## 10. Non-circular acceptance tests

The implementation passes only if all of the following hold.

1. The carrier, metric, gauge, connection, operator, and domain are defined
   before any Xi zero is assumed.
2. The connection matrix is computed from authenticated CAP incidence and
   chirality—not from \(\sigma\), the sign of \(1/2-\sigma\), or a desired
   norm defect.
3. The finite Green identity is proved by explicit local cancellation.
4. Theta tail limits are proved independently for the declared domain.
5. `symmetric` is a theorem about the constructed maps, not a structure
   field left to the caller.
6. The Euler mode is proved to inhabit the domain at a Xi zero.
7. The pencil equation is proved from the explicit differentiated-theta and
   CAP connection formulas.
8. Visibility is proved from injectivity/positivity of the native chiral
   embedding.
9. The final theorem has no premise equivalent to critical-line selection,
   universal admission, weighted completion, or RH.

## 11. Lean construction order

1. `NativeGlobalOrientedCAPHilbert.lean`
   - define finite profiles, theta/CAP inner product, completion, and unitary
     metric trivialization;
2. `NativeGlobalCenteredCAPConnection.lean`
   - lift the finite centered scale differential to a fibrewise connection
     and prove metric self-adjointness;
3. `NativeGlobalCAPGreenLaw.lean`
   - prove the finite Green identity and internal seam cancellation;
4. `NativeGlobalCAPScaleGenerator.lean`
   - define the bilateral domain and prove symmetry, closability, and the
     self-adjoint closure;
5. `NativeEulerThetaModeDomain.lean`
   - prove theta tail control, Xi seam gluing, domain membership, and
     visibility;
6. `NativeEulerCenteredPencilInhabitant.lean`
   - prove the concrete pencil equation and build the previously abstract
     `FullScaleEulerThetaHilbertCompletion` inhabitant;
7. `NativeEEPGlobalSpectralRH.lean`
   - invoke the already-proved centered-pencil theorem and the EEP/classical
     Xi comparison.

The most important checkpoint is after step 4: it should produce an
unconditional theorem of global operator symmetry.  The next checkpoint is
step 6: it should contain the mode equation and membership theorem with only
`Xi(s)=0` as a local hypothesis.  If either theorem requires critical-line
selection as an input, the construction has not closed the gap.
