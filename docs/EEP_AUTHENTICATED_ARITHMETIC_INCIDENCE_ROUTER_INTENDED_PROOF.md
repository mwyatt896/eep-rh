# The Authenticated Arithmetic Incidence Router

## Executed finite proof, physical interpretation, and remaining completion test

This note records the arithmetic/CAP routing construction executed after the
bilateral theta clock, Poisson annulus, discrete Leibniz law, finite hierarchy
telescoping, analytic tail estimates, primitive CAP reservoir, and finite
graded Green identity have been proved.

The finite router, its authenticated seam inventory, its relative boundary,
its collar telescoping law, and the required degree-two and degree-three Green
coefficients are now machine checked. The document also states the remaining
completion boundary precisely: the elementary collar potential produced by
this finite router has not been identified with the separately proved
centered-theta primitives whose two analytic tails vanish. Consequently this
is not, by itself, an independent proof of RH.

![Physical router picture](figures/authenticated_theta_cap_router.png)

![Proof roadmap](figures/authenticated_theta_cap_router_proof_roadmap.png)

## 1. The physical picture

Three arithmetic streams arrive at every scale:

1. the coarse theta stream;
2. the reflected fine theta stream;
3. the neutral Archimedean/pole compensation stream.

Poisson reciprocity proves that these form a closed signed annulus before any
zero of the completed Euler function is mentioned.  The primitive CAP
construction independently supplies:

- a visible scale channel;
- a positive detail reservoir;
- a collar trace; and
- an outer boundary trace.

The finite authenticated junction connecting the three arithmetic streams to
those CAP ports has now been constructed.

The crucial physical distinction is:

> The collar trace is an internal interface between adjacent scales.  It is
> allowed to be nonzero at one level because it is received with the opposite
> orientation at the next level.  The Euler boundary trace is external.  It is
> the term that closes when the completed Euler boundary vanishes.

Thus a zero does **not** erase the positive detail reservoir and does not make
every finite collar zero.  It closes only the completed exterior boundary.
The reservoir remains as the nonnegative energy that proves passivity.

In a river analogy, the collar is the pipe joining one chamber to the next;
water leaving one chamber through it enters the neighboring chamber.  The
Euler boundary is the outlet to the exterior.  Closing the exterior outlet
does not remove water stored in lawful side basins.

## 2. Why the old pointwise interface must be replaced

Let \(A_n\) be the three-channel theta annulus at hierarchy level \(n\).  It
has zero signed boundary:

\[
\partial_\theta A_n=0.
\]

The primitive CAP reservoir has a genuine scale trace. Two related but
different pairs must not be conflated. Its *side-face values* on the collar
and boundary roles are

\[
\bigl(q_s c_s,\;2q_s b_s\bigr),
\qquad
q_s=1-m_s,
\qquad
m_s=\eta^{\operatorname{Re}(s)-1/2}.
\]

After applying the authenticated Fold coboundary, the actual two-coordinate
boundary trace is

\[
\boxed{\bigl(q_s c_s,\;q_s b_s\bigr).}
\]

The factor two is therefore part of the boundary-role face current, not the
exterior coboundary readout.

The Lean theorem
`centered_of_closed_thetaCAP_router_intertwines` proves that a router which
both

1. sends every closed theta annulus to a closed CAP cocycle, and
2. identifies that output pointwise with the primitive reservoir,

forces \(\operatorname{Re}(s)=1/2\) whenever the boundary source vanishes and
the collar is nonzero.  Consequently that pointwise interface cannot be used
as an independent proof of center-line selection.

The correct replacement is not

\[
\mathsf{Route}(A_n)=R_s.
\]

It is a **relative scale identity**

\[
\boxed{
\partial_{\mathrm{CAP}}Q_{s,n}
=\iota_C\bigl(\Phi_{s,n+1}-\Phi_{s,n}\bigr)
 +\iota_B\mathcal B_{s,n}.}
\]

Here:

- \(Q_{s,n}\) is the finite routed current;
- \(\Phi_{s,n}\) is the internal collar potential;
- \(\mathcal B_{s,n}\) is the genuinely exterior Euler boundary;
- \(\iota_C\) and \(\iota_B\) place those terms on authenticated collar and
  boundary ports.

The first term telescopes across levels.  The second survives to the completed
outer boundary.

## 3. The finite authenticated incidence complex

### 3.1 Source cells

The finite source complex has generators labelled by

\[
(\text{theta role},\text{occurrence},\text{orientation},\text{chirality}).
\]

There are exactly \(3\times22=66\) authenticated seam edges. The theta roles
are coarse, reflected-fine, and neutral. Occurrence,
orientation, and chirality must be inherited from the authenticated Hat/CAP
occurrence data; they cannot be freely assigned to make a target equation
hold.

### 3.2 Target cells

The target is the existing five-role CAP complex:

\[
\{\text{prime},\text{Archimedean},\text{pole},
  \text{collar},\text{boundary}\}
\times\{\text{authenticated occurrences}\}.
\]

### 3.3 Cross-role seam edges

The construction uses only source-to-target seam edges supported by an authenticated
shared incidence.  Each nonzero entry is determined by:

- a shared cell, edge, or oriented occurrence;
- Fold compatibility;
- orientation sign;
- chirality sign; and
- the existing source-role assignment.

These edges define finite boundary data

\[
M_{\theta\to\mathrm{CAP}}.
\]

The matrix is fixed before choosing \(s\), before choosing a zero, and before
computing an energy deficit.  The spectral parameter appears only in the
arithmetic values carried by the source cells.

## 4. Construct the finite router

At level \(n\), let

\[
A_n=(U_n,-L_n,-N_n)
\]

be the Poisson-balanced theta annulus and let

\[
w_s(n)=\exp\!\left((s-\tfrac12)n\log\eta\right)
\]

be its Mellin hierarchy weight. The executed router is the sum of two
independently defined currents:

\[
\boxed{
Q_{s,n}
=F_{\theta}\bigl(w_s(n)A_n\bigr)
+w_s(n)R_s.}
\]

Here \(F_\theta\) is the authenticated Fold tangent generated by the three
theta source seams, and \(R_s\) is the independently constructed primitive
Fold-by-scale prism side. This is a public finite routing operation on the
authenticated occurrence carrier. It does not inspect whether \(\Xi(s)=0\).

Lean proves the finite relative chain law

\[
\partial_{\mathrm{CAP}}Q_{s,n}
=w_s(n)\,\partial_{\mathrm{CAP}}R_s,
\]

because the Fold-generated theta tangent is a cocycle. The right side splits
exactly into an internal collar seam and an explicit exterior Euler seam.

## 5. The coefficient calculation

The already-proved discrete Leibniz rule is

\[
\delta(w_sA)
=w_s\,\delta A+(\delta w_s)A.
\]

The first term is controlled by the exact Poisson annulus relation.  For the
second term,

\[
\delta w_s=(m_s-1)w_s.
\]

This is the real hierarchy magnitude used by the finite router. Its oriented
scale defect contains the primitive coefficient \(q_s=1-m_s\). The phase
transport remains in the already constructed phase-valued Mellin layer; it
is not silently inserted into this real coefficient calculation.

Expanding every term in the authenticated occurrence basis proves two
separate coefficient identities:

\[
\boxed{
\operatorname{collar}(\partial Q_{s,n})
=\Phi_{s,n}-\Phi_{s,n+1},}
\]

and

\[
\boxed{
\operatorname{boundary}(\partial Q_{s,n})
=\mathcal B_{s,n}.}
\]

The collar identity is the finite local-to-global gluing theorem. The boundary
identity retains the finite Euler/Mellin seam. Both are computed from the
primitive incidence current and previously defined hierarchy weight.

The finite symbolic comparison closes at every authenticated occurrence.
Endpoint pairing then proves the exact Green factors

\[
(1+m_s)(1-m_s)=1-m_s^2
\]

for the collar and

\[
\frac{1+m_s+m_s^2}{2}\;2(1-m_s)=1-m_s^3
\]

for the boundary-role side current. No desired energy deficit is used to
define either coefficient.

## 6. The one-cell positive Green identity

Lift the finite occurrence carrier into the fixed, parameter-independent
positive Hilbert metric already used by the CAP Green construction.  Split
the router output into

- a visible channel \(T_s\psi_{s,n}\);
- a positive detail channel \(D_{s,n}\);
- an internal collar potential \(\Phi_{s,n}\); and
- an exterior boundary channel \(\mathcal B_{s,n}\).

The existing authenticated degree-two Hilbert realization proves

\[
\boxed{
\|\psi_{s,n}\|^2-\|T_s\psi_{s,n}\|^2
=\|D_{s,n}\|^2
+\operatorname{Flux}\!\left(G_{m_s}(\psi_{s,n})\right).}
\]

The executed finite comparison establishes:

1. the authenticated signed Green law at each degree-two Fold junction;
2. the exact detail norm and signed Green flux;
3. the equality between the incidence-derived collar coefficient and the
   Green-port coefficient; and
4. the corresponding degree-three boundary-role coefficient.

The detail term is a genuine squared norm, not the square root of a desired
deficit.  That is what makes the argument capable of proving contractivity
rather than assuming it.

Two interfaces remain distinct. First, the current module proves coefficient
compatibility, but not yet that the Green port of the particular routed
arithmetic current decomposes as

\[
\Phi_{s,n}-\Phi_{s,n+1}+\mathcal B_{s,n}.
\]

Second, it does not identify the elementary collar potential \(w_s(n)c_s\)
with the separately constructed centered-theta analytic primitive. Those
identifications are required before the finite result can be completed
bilaterally.

## 7. Inflation telescoping and completion

At finite depth, summing the collar identity gives

\[
\begin{aligned}
\sum_{n=-N}^{N}
\bigl(\Phi_{s,n}-\Phi_{s,n+1}\bigr)
=\Phi_{s,-N}-\Phi_{s,N+1}.
\end{aligned}
\]

Every intermediate collar appears twice with opposite orientation, so it
cancels.  This is ordinary cellular telescoping across the Hat inflation
hierarchy, not a new analytic assumption.

The upper and lower *centered-theta primitive* tail limits are separately
proved. They do **not** automatically imply

\[
\Phi_{s,N+1}\to0,
\qquad
\Phi_{s,-N}\to0.
\]

The reason is exact: the finite router currently produces
\(\Phi_{s,n}=w_s(n)c_s\), while the vanishing-tail theorems concern the lower
and upper integral primitives of the centered-theta Mellin density. The
remaining analytic theorem must construct one CAP-compatible primitive whose
finite difference is the authenticated collar trace and prove that it agrees
with those integral primitives.

After that identification, the completed identity would become

\[
\boxed{
\|\psi_s\|^2-\|T_s\psi_s\|^2
=\sum_{n\in\mathbb Z}\|D_{s,n}\|^2+\mathcal B_s.}
\]

It must also show that \(\mathcal B_s\) is the native completed Euler/Xi outer
boundary already constructed by the Mellin representation. Both
identifications must hold for all parameters in their domain, not only at
zeros.

## 8. Final use of a zero and reflection

Only after the router, finite Green identity, telescoping, tail limits, and
boundary identification have been proved may one use

\[
\Xi(s)=0.
\]

At such a point, the completed exterior boundary closes:

\[
\mathcal B_s=0.
\]

Hence

\[
\|\psi_s\|^2-\|T_s\psi_s\|^2
=\sum_{n\in\mathbb Z}\|D_{s,n}\|^2\ge0.
\]

For a nonzero Mellin mode, forward passivity gives

\[
\eta^{\operatorname{Re}(s)-1/2}\le1,
\qquad
\operatorname{Re}(s)\le\tfrac12.
\]

Applying the independently proved reflection symmetry gives the reverse
inequality and therefore

\[
\operatorname{Re}(s)=\tfrac12.
\]

This last deduction is formal once the routed-current Green-port
identification and the analytic completion theorems are established. The
finite router itself is now proved; those remaining identifications carry the
RH-strength content.

## 9. Non-circular acceptance tests

The construction is accepted only if all of the following hold.

1. **No zero in the router.**  The incidence matrix is defined before and
   independently of any equation \(\Xi(s)=0\).
2. **Primitive incidence only.**  Every nonzero matrix entry has a certified
   role, occurrence, orientation, chirality, and Fold origin.
3. **Fixed positive metric.**  The Hilbert metric is fixed before choosing the
   spectral parameter.
4. **No reverse-engineered reservoir.**  The detail channel is an occurrence
   lift of a primitive CAP current, not a square root of the desired norm
   difference.
5. **The collar remains internal.**  It is proved to telescope; it is not set
   to zero at a finite level.
6. **The outer boundary remains explicit.**  It is not discarded before the
   completed Euler boundary is evaluated.
7. **Finite symbolic verification.**  The chain-map and Green identities are
   proved at every authenticated occurrence.
8. **Independent tails.**  The upper and lower tail estimates use theta
   decay and Poisson reciprocity, not a zero or critical-line premise.
9. **Only the final boundary uses the zero.**  \(\Xi(s)=0\) is invoked only to
   close \(\mathcal B_s\) after completion.

## 10. Lean execution record

The compiled module is

`EEPRH/AnalyticEEP/NativeEulerCAPAuthenticatedThetaRouter.lean`.

The formal sequence now implemented is:

1. define the three theta source roles and three authenticated seam kinds;
2. prove the seam inventory has cardinality 66;
3. route the seams through the canonical Fold tangent;
4. prove local Fold closedness at every occurrence;
5. construct the multiplicative arithmetic router and prove its collar and
   boundary laws under Poisson closure;
6. add the independently constructed weighted primitive prism side;
7. prove the relative router boundary theorem;
8. separate that boundary into internal collar potential and exterior Euler
   seam;
9. prove finite collar telescoping;
10. prove the degree-two collar and degree-three boundary Green factors;
11. compare the incidence coefficient with the authenticated Green flux; and
12. reuse the independently proved one-cell positive Green identity.

The focused audit is

`EEPRH/Tests/NativeEulerCAPAuthenticatedThetaRouterAudit.lean`.

The remaining formal sequence is:

13. construct a CAP-compatible centered-theta collar primitive;
14. prove its finite difference equals the router collar trace;
15. transport the already-proved upper and lower analytic tail limits to that
    primitive;
16. identify the exterior seam with the intrinsic Euler/Xi boundary;
17. complete the Green identity;
18. only then derive forward passivity at a zero and apply reflection.

The full intended proof and updated visual roadmap for steps 13--18 are:

- `docs/EEP_THETA_CAP_ANALYTIC_COMPLETION_INTENDED_PROOF.md`
- `docs/figures/theta_cap_analytic_completion_roadmap.png`

The old pointwise field
`ThetaCAPPrimitiveReservoirIntertwining` should remain as a documented no-go
control.  The new theorem must instantiate a relative boundary interface; it
must not assume that a closed theta annulus equals a closed primitive
reservoir at each level.

## 11. Exact current status

| Component | Status |
|---|---|
| Bilateral Hat hierarchy clock | Proved |
| Three-channel Poisson/theta annulus closure | Proved |
| Mellin hierarchy scale law | Proved |
| Discrete Leibniz law | Proved |
| Finite and symmetric annulus telescoping | Proved |
| Upper and lower analytic tail vanishing | Proved |
| Primitive positive CAP reservoir | Proved |
| Finite graded one-cell Green identity | Proved |
| No-go for closed pointwise theta-to-reservoir identification | Proved |
| Authenticated cross-role seam-edge list (66 seams) | Proved |
| Raw and multiplicative Fold routing | Proved |
| Relative router boundary theorem | Proved |
| Collar/exterior boundary separation | Proved |
| Finite collar telescoping | Proved |
| Degree-two collar Green factor | Proved |
| Degree-three boundary Green factor | Proved |
| Incidence coefficient equals authenticated Green flux | Proved |
| Router-compatible one-cell positive Green identity | Proved at the coefficient/Hilbert-law level |
| CAP-compatible centered-theta collar primitive | Not constructed |
| Identification with the two vanishing analytic tails | Not proved |
| Completed exterior boundary identification | Not proved |
| Completed Green identity | Not proved |
| Forward passivity and reflection consequence | Conditional on the three preceding completion results |

The formerly missing finite router is therefore complete. The remaining
object is analytic and equally precise: a CAP-compatible centered-theta
primitive whose finite difference is the proved collar trace, whose two tails
inherit the proved theta decay, and whose exterior seam is the already
constructed Euler/Xi boundary. Until that comparison is derived rather than
declared, the finite construction is a rigorous new sub-result rather than an
independent RH proof.
