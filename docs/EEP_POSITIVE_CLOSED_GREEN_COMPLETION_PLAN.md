# The positive closed Green completion

## Purpose

The continuous theta construction already supplies the explicit logarithmic
generator, lower and upper theta modes, the division-free gauge, the closed
Xi seam, and a nonzero visible gauge.  The remaining task is to put those
objects in one positive, parameter-independent Hilbert realization and prove
the Green symmetry needed by the centered-pencil theorem.

This is not another search for a theta mode.  It is the passage from a local
differential law to a global lossless energy law.

## Execution result: the first gate changes the plan

The local Green calculation has now been carried out exactly and checked in
Lean.  In normalized coordinates \(f=Kr\), put

\[
V=(K')^2-KK''.
\]

The natural \(K^{-2}\)-weighted Green defect is not purely a boundary
derivative.  It is

\[
\Delta(r,s)
=
\partial_x\!\left[
 i\left(K^2\overline{r'}s'-V\overline r s\right)
\right]
+iV'\overline r s,
\qquad
V'=K'K''-KK'''.
\tag{G}
\]

The existing positive four-channel CAP embedding multiplies the final bulk
term by its positive fibre pairing; it does not cancel it.  Thus Steps 2--6
below are conditional on first constructing an additional authenticated CAP
potential/reservoir channel with opposite bulk Green flux.

The most direct scalar repair was also audited.  If a multiplication
potential \(C\) is added to the visible generator, the bulk coefficient in
(G) becomes \(V'+C'\).  Hence local cancellation forces \(C'=-V'\).
However, the same correction changes the exact theta pencil by \(Cr\).  On a
nonzero mode, preserving the original pencil forces \(C=0\).  Therefore a
scalar correction cannot simultaneously provide Green symmetry and preserve
the explicit theta mode, except where \(V'=0\) already.

The corrected construction target is consequently:

\[
\boxed{
\begin{array}{c}
\text{construct a new CAP reservoir channel }R_K\text{ from authenticated}\\
\text{incidence/theta data with Green bulk }-iV'\overline r s,\\
\text{then prove its mode component closes without changing the visible pencil.}
\end{array}}
\tag{R}
\]

This requirement is independent of a zero or critical-line premise.  Once
(R) is proved, the original telescoping, graph completion, visibility, and
centered-pencil steps resume.  Until then, the raw positive closed Green
realization is not constructed.

![From the continuous theta mode to a positive closed CAP pencil](figures/continuous-theta-positive-green-completion-roadmap.png)

## What is already proved

For the logarithmic scale variable \(x=\log t\), let

\[
D=-i\frac{d}{dx}
\]

and let \(K(x)>0\) be the centered theta kernel.  The division-free gauge is

\[
L_K f=KDf-fDK=-iK^2\left(\frac fK\right)'.
\]

The explicit lower and upper modes satisfy

\[
(D+\alpha)u_\alpha^\pm=-iK
\]

and therefore

\[
L_K(Du_\alpha^\pm)+\alpha L_Ku_\alpha^\pm=0.
\tag{1}
\]

At a completed-Xi zero, the two modes have the same finite-scale trace and
form one bilateral closed state.  Their visible gauges are nonzero.

The finite chiral CAP fibre already has the positive embedding

\[
\mathcal E_P(a,b)=(a+b,a+b,a,b),
\]

and its authenticated companion incidence is symmetric in that positive
metric.  What has not yet been proved is the continuous Green law for
\(L_KD\) and \(L_K\) after integration over the entire logarithmic scale.

## The exact carrier to construct

Let

\[
E=\mathbb C^2,
\qquad
F=\mathbb C^4,
\qquad
\mathcal H=L^2(\mathbb R,F;dx).
\]

The four coordinates of \(F\) are the positive chiral CAP channels.  Its
inner product is the ordinary positive fibre metric, integrated over
logarithmic scale:

\[
\langle U,V\rangle_{\mathcal H}
=
\int_{\mathbb R}\langle U(x),V(x)\rangle_F\,dx.
\tag{2}
\]

Start with the parameter-independent compact core

\[
\mathcal C_c
=
\{f:\mathbb R\to E:
  f\text{ is smooth, compactly supported, and CAP-legal}\}.
\]

Define the two maps on that core by

\[
\mathcal L_0f(x)=\mathcal E_P\bigl(L_Kf(x)\bigr),
\qquad
\mathcal G_0f(x)=\mathcal E_P\bigl(L_KDf(x)\bigr).
\tag{3}
\]

No zero, spectral parameter, admission law, or passivity statement occurs in
these definitions.

## Step 1 — calculate the local Green defect (**complete**)

For a finite logarithmic interval \([a,b]\) and compact legal currents
\(f,g\), expand

\[
\Delta_{[a,b]}(f,g)
=
\langle \mathcal G_0f,\mathcal L_0g\rangle_{[a,b]}
-
\langle \mathcal L_0f,\mathcal G_0g\rangle_{[a,b]}.
\tag{4}
\]

The required one-cell Lagrange identity has the form

\[
\Delta_{[a,b]}(f,g)
=
\mathcal B_K(f,g)\big|_a^b
+
\sum_{e\in\operatorname{seams}([a,b])}
  \varepsilon_e\,\mathcal S_e(f,g).
\tag{5}
\]

Here \(\mathcal B_K\) is the explicit outer log-scale boundary form and each
\(\mathcal S_e\) is an authenticated CAP incidence pairing.  The signs
\(\varepsilon_e\) must come from edge orientation.

This acceptance gate has now been executed.  The uncancelled term is exactly
\(iV'\overline r s\), as recorded in (G).  The raw pair is therefore not
formally symmetric.  The scalar-correction audit proves that the repair must
be a separate CAP channel satisfying (R); it cannot be a multiplication
potential on the visible component.

## Step 2 — telescope over a finite Hat/CAP patch (**pending (R)**)

Sum (5) over every cell of a finite legal patch.  Every internal oriented
edge occurs twice with opposite signs, so

\[
\mathcal S_{e,+}(f,g)+\mathcal S_{e,-}(f,g)=0.
\tag{6}
\]

Therefore only the exterior logarithmic boundary remains:

\[
\Delta_{[a,b]}(f,g)
=
\mathcal B_K(f,g)\big|_a^b.
\tag{7}
\]

For compact support, both endpoint traces vanish.  Hence

\[
\langle \mathcal G_0f,\mathcal L_0g\rangle_{\mathcal H}
=
\langle \mathcal L_0f,\mathcal G_0g\rangle_{\mathcal H}
\qquad(f,g\in\mathcal C_c).
\tag{8}
\]

At the physical level, (6) is simply shared-edge conservation: whatever
leaves one tile enters its neighbour.  Equation (8) says that no positive
energy is manufactured by changing the order of scale motion and CAP
observation.

## Step 3 — close the graph without changing the theorem (**pending (R)**)

Give \(\mathcal C_c\) the positive graph norm

\[
\|f\|_\Gamma^2
=
\|f\|_{L^2(E)}^2
+\|\mathcal L_0f\|_{\mathcal H}^2
+\|\mathcal G_0f\|_{\mathcal H}^2.
\tag{9}
\]

The base \(L^2\) term makes this a genuine norm even before kernel questions
are settled.  Let \(\mathcal D_\Gamma\) be its completion.  By construction,
\(\mathcal L_0\) and \(\mathcal G_0\) extend continuously to

\[
\mathcal L,\mathcal G:\mathcal D_\Gamma\to\mathcal H.
\]

Taking graph-norm limits in (8) gives

\[
\langle \mathcal Gf,\mathcal Lg\rangle_{\mathcal H}
=
\langle \mathcal Lf,\mathcal Gg\rangle_{\mathcal H}
\qquad(f,g\in\mathcal D_\Gamma).
\tag{10}
\]

This proves the generalized pair symmetric.  Full self-adjointness of a
single descended operator is stronger and is not needed for the minimal
critical-line deduction; the symmetric pair (10) is enough.

## Step 4 — admit the explicit bilateral mode by estimates (**pending (R)**)

The domain is fixed before \(\alpha\) is mentioned.  For a completed-Xi zero,
choose smooth cutoffs \(\chi_R\) and prove

\[
\chi_R\Psi_\alpha\longrightarrow\Psi_\alpha
\quad\text{in }\|\cdot\|_\Gamma.
\tag{11}
\]

The estimates split into three pieces:

1. the lower primitive controls the \(x\to-\infty\) tail;
2. the upper primitive controls the \(x\to+\infty\) tail;
3. Xi-zero seam closure identifies the two finite traces.

The superexponential theta decay must dominate the exponential factor from
\(\alpha\), while the derivatives of \(\chi_R\) create annular error terms
that tend to zero.  This proves that the mode, its visible gauge, and its
gauged derivative all have finite positive energy.

Using a zero here is not circular: the carrier and its symmetry were already
constructed for every compact legal current.  The zero is used only to show
that one particular bilateral state belongs to that fixed carrier.

## Step 5 — prove visibility in the Hilbert carrier (**pending (R)**)

The existing theorem gives the functional nonvanishing

\[
L_K\Psi_\alpha\ne0.
\]

Continuity of the gauge profile gives a set of positive measure on which it
is nonzero.  Together with the finite-energy result from Step 4, this yields

\[
\|\mathcal L\Psi_\alpha\|_{\mathcal H}>0.
\tag{12}
\]

Thus the mode remains visible after completion; it does not disappear in a
null quotient.

## Step 6 — instantiate the centered pencil (**pending (R)**)

Equation (1), CAP embedding, and graph closure give

\[
\mathcal G\Psi_\alpha+\alpha\mathcal L\Psi_\alpha=0.
\tag{13}

Apply symmetry (10) with \(f=g=\Psi_\alpha\).  Then

\[
(\alpha-\overline\alpha)
\|\mathcal L\Psi_\alpha\|_{\mathcal H}^2=0.
\tag{14}

Visibility (12) forces \(\alpha=\overline\alpha\).  Since

\[
\operatorname{Im}\alpha(\sigma,\tau)=\frac12-\sigma,
\]

the zero lies on \(\sigma=1/2\).  The already-proved native/classical Xi
comparison then gives Mathlib's `RiemannHypothesis`.

## Why this is familiar but not yet duplicated

The project already proves all of the following separately:

- positivity of the finite chiral CAP metric;
- symmetry of the finite CAP companion substitution;
- theta-normalized global hierarchy energy and finite telescoping;
- a functorial positive CAP lift of any symmetric coefficient operator;
- the explicit continuous theta pencil equation; and
- nontrivial visibility of its lower and upper channels.

None of those theorems is exactly (5)--(11).  The missing bridge is to prove
that the *unbounded continuous theta gauge* has the required finite Green
identity and that the explicit bilateral mode is in its closed graph domain.
The finite/discrete results provide the metric and seam algebra; they do not
silently establish the continuous boundary estimate.

## Lean construction sequence

| Module | Required result |
|---|---|
| `NativeContinuousLogScaleCAPCarrier.lean` | \(L^2\) positive CAP carrier, compact legal core, and graph norm |
| `NativeContinuousThetaCAPGreen.lean` | local boundary form, CAP seam cancellation, and core symmetry |
| `NativeBilateralThetaModeDomain.lean` | cutoff estimates and graph-norm convergence of the zero mode |
| `NativeContinuousThetaCAPClosure.lean` | completion, extended maps, and symmetry on the closed domain |
| `NativeContinuousEulerThetaPencil.lean` | concrete inhabitant of `CenteredThetaCAPPencil` |
| `NativeContinuousEulerThetaRH.lean` | final theorem with no admission, passivity, weighted-completion, critical-line, or RH premise |

## Non-circular acceptance tests

1. The carrier, norm, core, \(\mathcal L\), and \(\mathcal G\) are defined
   before any zero or spectral parameter.
2. The local Green identity is a checked symbolic consequence of the
   differential definitions and authenticated CAP incidence.
3. Any connection term is derived from incidence and independently proved to
   preserve the explicit mode equation.
4. Positivity comes from the CAP fibre metric and Lebesgue integration, not
   from a desired sign of \(\operatorname{Re}(s)-1/2\).
5. Mode membership is proved by two-tail estimates and cutoff convergence.
6. The final theorem contains no hypothesis equivalent to mode selection or
   the critical-line law.
