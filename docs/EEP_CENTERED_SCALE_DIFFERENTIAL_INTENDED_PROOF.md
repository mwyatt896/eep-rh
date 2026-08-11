# From exact CAP transport to a positive centered scale differential

## Executive distinction

The completed work proves that the arithmetic current is routed exactly
through the authenticated Hat/CAP Fold complex.  The last attempted kernel
subtracted the source value from that exactly routed target value.  It
therefore measured the error in an ideal wire and obtained zero on every
wire.

The required operator must measure something different: the deformation
between two adjacent inflation levels, after comparing **uniform hierarchy
motion** with the **Fold-compatible graded motion** of the five arithmetic
roles.  Its positive energy must live in the interior of the hierarchy, while
the signed Mellin coefficient appears only in its Green boundary form.

![Transport versus energetic differential](figures/eep-transport-vs-positive-scale-differential.png)

## 1. What is already constructed

The following layers are separate and already machine checked.

| Layer | Exact object already available | Mathematical role |
|---|---|---|
| Hat/CAP carrier | authenticated CAP occurrences and parent/child slots | finite geometric incidence |
| Arithmetic current | prime, Archimedean, pole, collar and boundary roles | one tile-native Euler current |
| Fold | `collar = archimedean * prime`, `boundary = pole * collar` | nonlinear arithmetic composition |
| Fold tangent | the cross-role boundary operator | linearized compatibility of the five roles |
| Theta router | 66 authenticated source-to-target seams | routes the three primitive theta channels into the Fold |
| Scale grading | degrees `(1,1,1,2,3)` | multiplication forces collar degree two and boundary degree three |
| Signed scale coefficient | `(1-m_s)(1+m_s)=1-m_s^2` | exact Mellin hierarchy flux |
| Positive CAP metric | chirality-twisted matrix `P = [[3,2],[2,3]]` | positive local energy; CAP substitution is `P`-self-adjoint |
| Completion | collar telescoping and theta-tail limits | finite annuli converge to the completed hierarchy |
| Exterior readout | finite Euler boundary converging to `Xi(s)` | the boundary closed by a completed Xi zero |
| Reflection | `s -> 1-s` | converts the forward half-plane bound into equality |

These statements coexist, but they do not yet form one positive Green
identity for the canonical Euler--Mellin current.

## 2. What the failed attempt measured

For each authenticated theta seam `e`, the attempted differential was

\[
D_{\mathrm{seam}}(e)
=
u\bigl(t(e)\bigr)-\chi(e)u\bigl(o(e)\bigr).
\]

The router already proves

\[
u\bigl(t(e)\bigr)=\chi(e)u\bigl(o(e)\bigr)
\]

on all 66 seams.  Hence

\[
D_{\mathrm{seam}}(e)=0,
\qquad
\sum_e\|D_{\mathrm{seam}}(e)\|^2=0.
\]

That is a valid and useful result: it proves that the router commutes.  It is
not the desired detail energy.

For a nonzero Mellin readout, Lean additionally proves

\[
\sum_e\|D_{\mathrm{seam}}(e)\|^2
=
(1-m_s^2)\|\operatorname{read}(f_s)\|^2
\quad\Longleftrightarrow\quad
\operatorname{Re}(s)=\frac12.
\]

Thus declaring this equality would insert the centered-line statement.

### Physical picture

The 66 seams are ideal welded pipe joints.  Exact matching says the current
leaving one piece equals the current entering the next.  Measuring the
difference across such a joint must give zero.  Dissipative or stored energy
instead comes from how the whole pipe network changes diameter and routing
between scales, not from a perfectly welded joint inside one scale.

## 3. The proposed replacement object

Let the arithmetic roles have Fold degrees

\[
d=(1,1,1,2,3)
\]

for prime, Archimedean, pole, collar and boundary.  Let

\[
q_s=1-m_s,
\qquad
m_s=\eta^{\operatorname{Re}(s)-1/2}.
\]

There are two already-defined infinitesimal scale lifts of the same finite
Euler state.

The uniform lift moves every role with degree one:

\[
V_{\mathrm{unif}}
=q_s(p,a,o,c,b).
\]

The Fold-compatible lift is forced by multiplication:

\[
V_{\mathrm{graded}}
=q_s(p,a,o,2c,3b).
\]

Their difference is the centered scale connection

\[
\mathcal A_s
=V_{\mathrm{graded}}-V_{\mathrm{unif}}
=q_s(0,0,0,c,2b).
\]

This connection is nontrivial even though every within-level transport seam
commutes.  It records how the nonlinear Fold changes capacity under
inflation.

For every authenticated parent--child occurrence edge `e` between hierarchy
levels `n` and `n+1`, define the proposed covariant scale differential

\[
(\nabla_s u)_n(e)
=
u_{n+1}\bigl(t(e)\bigr)
-\chi(e)S_eu_n\bigl(o(e)\bigr)
+\mathcal A_s(e)u_n\bigl(o(e)\bigr),
\]

where:

- `S_e` is the authenticated CAP refinement transport;
- `chi(e)` is orientation/chirality transport;
- `A_s(e)` is obtained from the degree difference above; and
- no zero of Xi is used in the definition.

Let `mu_n(e)>0` be the positive theta heat-cell mass of that scale edge and
let `P` be the already-proved chiral CAP positive metric.  The actual detail
operator is

\[
D_{s,n}u(e)=\sqrt{\mu_n(e)}\,P^{1/2}(\nabla_su)_n(e).
\]

It has manifestly nonnegative energy

\[
\mathcal E_{s,n}(u)
=\sum_e\|D_{s,n}u(e)\|^2\ge0.
\]

The square root here is only of independently positive theta-cell masses and
the fixed positive CAP metric.  It is not the square root of the desired
Mellin defect.

![Centered scale differential proof roadmap](figures/eep-centered-scale-differential-proof-roadmap.png)

## 4. The exact finite theorem to prove

Let `u_(N,s,n)` be the already-constructed finite canonical Euler current.
The desired one-annulus Green identity is

\[
\boxed{
\begin{aligned}
(1-m_s^2)\|\operatorname{read}(u_{N,s,n})\|^2
={}&\|D_{s,n}u_{N,s,n}\|^2\\
&+\Delta_{N,s,n+1}-\Delta_{N,s,n}\\
&+2\operatorname{Re}
  \langle q_{N,s,n},\Xi_N(s)\rangle\\
&+\varepsilon_{N,s,n}.
\end{aligned}}
\]

The terms have fixed provenance:

- `||D u||^2` is positive interior scale-detail energy;
- `Delta_(n+1)-Delta_n` is the oriented collar-potential difference;
- the `Xi_N` pairing is the authenticated exterior Euler seam; and
- `epsilon` is the independently bounded arithmetic cutoff tail.

### Intended finite proof

1. Expand `||D u||^2` over authenticated parent--child incidences.
2. Pair opposite orientations of every internal geometric edge.
3. Use chirality and `P`-self-adjointness of CAP substitution to cancel the
   internal cross terms.
4. Use the Fold tangent equations to combine degrees `(1,1,1,2,3)`.
5. The scale connection contributes `1-m_s`; the endpoint Green companion
   contributes `1+m_s`; their product is exactly
   `1-m_s^2`.
6. Pair adjacent annulus faces to obtain
   `Delta_(n+1)-Delta_n`.
7. Use the already-proved same-current intertwining to identify the remaining
   exterior face with `Xi_N(s)`.
8. Isolate the finite prime cutoff remainder as `epsilon_(N,s,n)`.

Steps 3--7 are the load-bearing new theorem.  In particular, Step 5 must
emerge from the incidence expansion; it may not be stipulated as a weight.

## 5. Global completion

Sum the finite identity through a symmetric interval of hierarchy levels.
The collar potentials telescope:

\[
\sum_{n=-L}^{L}
(\Delta_{n+1}-\Delta_n)
=\Delta_{L+1}-\Delta_{-L}.
\]

The already-proved theta-tail limits remove the endpoints as `L -> infinity`.
The existing analytic cutoff theorem removes `epsilon` as `N -> infinity`,
and the finite exterior readout converges to completed `Xi(s)`.  The result
would be

\[
(1-m_s^2)\|\operatorname{read}(f_s)\|^2
=
\mathcal E_s
+2\operatorname{Re}\langle q_s,\Xi(s)\rangle,
\qquad
\mathcal E_s\ge0.
\]

## 6. Zero closure and reflection

At a completed Xi zero the exterior port closes:

\[
\Xi(s)=0
\quad\Longrightarrow\quad
(1-m_s^2)\|\operatorname{read}(f_s)\|^2
=\mathcal E_s\ge0.
\]

The existing nonzero-mode theorem gives

\[
\|\operatorname{read}(f_s)\|>0.
\]

Therefore `m_s<=1`, hence `Re(s)<=1/2`.  Apply the same result to the reflected
zero `1-s` to obtain `Re(s)>=1/2`, so `Re(s)=1/2`.

This final deduction is already formalized conditionally.  The missing work
is the independent construction and finite Green theorem above.

## 7. Lean implementation order

1. Define `AuthenticatedScaleCAPEdge` from existing parent/child occurrence
   slots and orientation/chirality data.
2. Define `foldRoleDegree : EulerCAPCellKind -> Nat` with values
   `(1,1,1,2,3)`.
3. Define `centeredScaleConnection` as graded motion minus uniform motion.
4. Prove Fold covariance of that connection occurrence by occurrence.
5. Define positive theta-cell masses and prove strict positivity without a
   zero or half-plane premise.
6. Define `arithmeticCAPScaleDifferential` and its positive energy.
7. Prove the finite integration-by-parts/Green identity by finite sums.
8. Identify the surviving source and exterior traces with the existing
   collar and `Xi_N` readouts.
9. Telescope and reuse the existing completion theorems.
10. Specialize only then at a zero, reflect, and invoke the existing exact RH
    reduction.

## 8. Non-circular acceptance tests

The construction succeeds only if:

- `D_s` is defined before any Xi-zero assumption;
- its positive metric comes only from theta-cell mass and the chiral CAP
  metric;
- the coefficient `1-m_s^2` emerges from finite Green expansion;
- no detail is defined as the square root of the desired signed flux;
- no theorem assumes passivity, centeredness, mode selection or RH;
- the canonical Euler current is proved to satisfy the local equation; and
- the final Lean theorem has no additional arithmetic-admission hypothesis.

This is an intended proof, not a completed theorem.  The finite identity is
the decisive falsifiable step: if its coefficient table differs from
`1-m_s^2` or leaves an indefinite internal term, this replacement also fails.
