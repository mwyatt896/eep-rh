# The inter-role Euler--CAP junction

## Scale-collar execution update (2026-08-04)

The next finite Green calculation has now been completed symbolically.  The
authenticated five-role occurrence route was first combined with the actual
parameter-weighted hierarchy multiplier.  A boundary-only detail does not
balance the closed state: after the ordinary Euler boundary closes, its exact
remaining defect is

\[
\bigl(1-m_s^2\bigr)\lVert\psi\rVert^2.
\]

The missing *signed interscale collar* is now constructed without a square
root and without a half-plane hypothesis:

\[
V_s\psi=m_s\psi,
\qquad
C_s\psi=(1-m_s)\psi,
\qquad
\Phi_s=2m_s(1-m_s)\lVert\psi\rVert^2.
\]

Lean proves on the entire parameter plane the exact one-cell identity

\[
\lVert\psi\rVert^2-\lVert V_s\psi\rVert^2
=\lVert C_s\psi\rVert^2+\Phi_s.
\]

The fixed carrier used for completion has also been corrected from the raw
finite-function supremum norm to the genuine Hilbert \(\ell^2\) direct sum.
In that carrier, detail, signed port, and signed flux commute with every
refinement step; every finite annular window telescopes to zero net flux; and
the completed ledger is independent of the chosen finite collar.

This completes the unconditional signed Green factorization and its
multiscale completion.  It also makes the final boundary exact: on a nonzero
Euler current,

\[
C_s\psi=0
\quad\Longleftrightarrow\quad
m_s=1
\quad\Longleftrightarrow\quad
\operatorname{Re}(s)=\tfrac12.
\]

Thus ordinary Euler-boundary closure does not by itself close the newly
identified scale collar.  A theorem gluing those two ports for every Xi zero
would already be the critical-line theorem.  It is not a consequence of the
currently authenticated incidence table, and it has not been inserted as an
axiom.

New and corrected verified modules:

- `NativeEulerCAPPrimitiveBalancedGreenRouting.lean`;
- `NativeEulerCAPScaleCollarGreenFactorization.lean`;
- `NativeFixedPositivePrimitiveEulerCAPCarrier.lean` (true \(\ell^2\) carrier);
- `Tests/NativeEulerCAPPrimitiveBalancedGreenRoutingAudit.lean`;
- `Tests/NativeEulerCAPScaleCollarGreenFactorizationAudit.lean`.

## Execution result (2026-08-04)

The source/Fold portion of this plan has now been implemented and audited in
Lean.  The result is a genuine advance over Wave 30, together with a precise
boundary on what it proves.

The implemented junction:

- constructs prime, Archimedean, and pole ports independently;
- derives the collar as the prime--Archimedean Fold;
- derives the outer boundary as the pole--collar Fold;
- makes the complete typed five-role source unique at every cutoff and
  parameter;
- realizes that source as a coherent closed CAP current at every refinement
  depth;
- rejects the Wave-30 arbitrary geometry-only current; and
- proves that the exterior port is the finite Euler response and converges to
  the native EEP Xi value on the independently justified domain
  \(\operatorname{Re}(s)>1\).

The energy audit then proves an equally important distinction.  This
nonlinear source coupling does **not** by itself give a bare positive
factorization

\[
T_s=P W J
\]

with \(J\) and \(W\) isometric and \(P\) contractive on the full parameter
plane.  At \(s=2\), the canonical typed junction has a nonzero pole mode, and
such a factorization would imply \(2\leq1/2\).  Therefore the signed
source/boundary feed-through term in (J) is not optional.  It is exactly what
can balance strict-right amplification away from a zero.

The boundary half of the required augmented Green theorem has now been
constructed directly from the Fold equations.  Differentiating the nonlinear
junction gives a unique legal tangent current.  Its exterior Dirichlet trace
is the boundary variation and its Neumann trace is the oriented CAP incidence

\[
\Gamma_1 v=v_{\mathrm{boundary}}-v_{\mathrm{collar}}.
\]

Incoming and outgoing boundary waves then satisfy the exact signed identity

\[
E_{\mathrm{out}}-E_{\mathrm{in}}
=2\langle\Gamma_0v,\Gamma_1v\rangle.
\]

Opposite orientations cancel at glued interfaces, finite chains telescope to
their two exterior ports, and normalized refinement preserves the entire
port.  The multiplicative Euler tangent has exterior trace exactly equal to
the finite Euler boundary response; at a zero, both traces close.

What remains load-bearing is narrower: prove that the *actual
parameter-weighted Mellin transfer* and a concrete CAP detail channel satisfy
the augmented conservative balance with this already-derived port.  The
boundary multiplier may not divide by Xi or be defined from the desired
energy deficit, because either construction would become singular at a zero
and encode the conclusion.

Verified modules:

- `EEPRH/AnalyticEEP/NativeEulerCAPInterRoleJunction.lean`;
- `EEPRH/AnalyticEEP/NativeEulerCAPInterRoleGreenAudit.lean`;
- `EEPRH/AnalyticEEP/NativeEulerCAPFoldTangent.lean`;
- `EEPRH/AnalyticEEP/NativeEulerCAPAugmentedSignedGreen.lean`;
- `EEPRH/AnalyticEEP/NativeEulerCAPAugmentedGreenTelescoping.lean`;
- `EEPRH/AnalyticEEP/NativeEulerCAPAugmentedColligationBoundary.lean`;
- `EEPRH/Tests/NativeEulerCAPInterRoleJunctionAudit.lean`.
- `EEPRH/Tests/NativeEulerCAPAugmentedGreenAudit.lean`.

The closed-port boundary is now exact as well: on a nonzero state, existence
of the canonical augmented colligation is equivalent to
\(\operatorname{Re}(s)\leq 1/2\).  The converse construction uses the old
square-root detail only after this inequality is given.  Therefore it cannot
be used to derive the inequality.  The remaining construction must produce
the detail and balance from primitive CAP incidence before inspecting the
parameter location.

### Source-facing orientation audit

The sign convention has now been settled symbolically.  On the actual
multiplicative Fold tangent, the exterior Dirichlet and Neumann traces are
the same finite Euler boundary mode.  The exterior signed flux is therefore
nonnegative.  This orientation cannot supply energy to a strict-right
amplifying channel.  Reversing the normal to view the interface from the
arithmetic source gives the required nonpositive sign.

The corrected source-facing feasibility object is implemented in
`NativeEulerCAPSourceFacingColligation.lean`.  If

\[
r_{N,s}(\psi)=
\lVert\psi\rVert^2-\lVert T_s\psi\rVert^2
-\operatorname{Flux}_{\mathrm{source}}(N,s),
\]

then Lean proves that a positive source-facing detail exists exactly when
\(r_{N,s}(\psi)\geq0\).  It constructs an explicit radial witness for this
classification.  At a finite Euler zero, the source port closes and the
criterion becomes exactly \(\operatorname{Re}(s)\leq1/2\) on a nonzero mode.

This completes the orientation and feasibility audit.  The radial witness is
not the final geometric detail: the genuine incidence-derived detail is the
orthogonal occurrence remainder already constructed in
`NativeEulerCAPStationaryOccurrenceHilbert.lean`.  The remaining one-cell
theorem must identify that occurrence remainder—not the radial witness—with
the complement of the Euler-weighted visible block.

## Purpose

The authenticated Hat/CAP occurrence table currently transports five roles

\[
\mathsf{prime},\quad \mathsf{infty},\quad \mathsf{pole},\quad
\mathsf{collar},\quad \mathsf{boundary}
\]

as five independent copies of the same geometric current.  This gives exact
refinement, closedness, recovery, and lossless parameter-free transport.  It
does not relate the five coefficients.  Consequently it admits the symbolic
strict-right counterexample formalized in Wave 30.

The proposed repair is a new **Euler--CAP junction**: a local, chiral chain
rule that couples the five roles before refinement.  The rule must be derived
from unconditional Euler/theta/Poisson identities and authenticated CAP
incidence.  It may not contain a critical-line inequality, Xi-zero
admission, or a residual defined from the desired norm deficit.

![Euler--CAP junction](visuals/EEP_INTERROLE_ARITHMETIC_CAP_JUNCTION.png)

## High-level picture

The existing system is five individually valid pipes.  Closing every pipe
does not determine how much flow must pass between them.  The missing object
is the valve plate at their junction:

- prime-power pulses are discrete incoming sources;
- the Archimedean channel is the continuous theta/gamma reservoir;
- the pole channel supplies the two exceptional compensators;
- collars store finite-cutoff and finite-depth mismatch;
- the boundary channel is the completed exterior response;
- chirality pairs opposite orientations and converts the signed CAP ledger
  into a positive internal energy.

Inflation repeats this same junction at every scale.  Internal ports then
cancel in oppositely oriented pairs.  Only positive detail energy and the
outer completed boundary survive.

## 1. Replace five independent complexes by one mapping-cone complex

Let \(C_{\mathrm{CAP},n}\) be the authenticated directed CAP cellular
complex at depth \(n\), with boundary \(\partial_{\mathrm{CAP}}\).  Let
\(C_{\mathrm{Eul},N}\) be the finite arithmetic source complex containing
prime powers up to cutoff \(N\), the Archimedean term, the pole terms, and a
cutoff collar.

Construct a source-to-CAP chain map

\[
F_{N,n}:C_{\mathrm{Eul},N}\longrightarrow C_{\mathrm{CAP},n}
\]

from the finite explicit-formula identities and the labelled CAP ports.  The
coupled carrier is the mapping cone

\[
\mathcal C_{N,n}=\operatorname{Cone}(F_{N,n}),
\qquad
d_{N,n}=
\begin{pmatrix}
\partial_{\mathrm{CAP}} & F_{N,n}\\
0 & -\partial_{\mathrm{Eul}}
\end{pmatrix}.
\]

The first required theorem is

\[
d_{N,n}^{,2}=0.
\]

Its only nontrivial block is

\[
\partial_{\mathrm{CAP}}F_{N,n}
=F_{N,n}\partial_{\mathrm{Eul}},
\]

which is the exact local arithmetic--geometry commuting law.  This equation
is what makes the roles inseparable.  The Wave 30 counterexample is excluded
because its isolated Mellin coefficient has no prime/gamma/pole/collar source
whose image closes it in the cone.

## 2. Derive the junction coefficients independently

The coefficients of \(F_{N,n}\) are not fitted to passivity.  They are read
from four unconditional finite identities:

1. repeated prime orbits produce the prime-power coefficients;
2. theta reciprocity produces the Archimedean scale-reversal coefficients;
3. the completed Euler factor supplies the pole compensators;
4. finite summation-by-parts defines the collar and exterior-boundary terms.

Thus, for a compactly supported Mellin test packet \(g\), the finite source
current is

\[
j_{N}(g)=j_{\mathrm{prime},N}(g)
+j_{\infty,N}(g)
+j_{\mathrm{pole}}(g)
+j_{\mathrm{collar},N}(g),
\]

and its exterior trace is a derived value

\[
B_{N}(g)=\operatorname{tr}_{\partial}
F_{N,n}j_N(g),
\]

not an independently supplied Xi scalar.  The analytic completion must later
prove \(B_N(g)\to B(g)\), with the point-evaluation specialization equal to
the native completed Xi boundary.

## 3. Build the positive chiral energy from the coupled differential

Use the authenticated CAP chirality \(J\) and Lorentz form \(G\).  The
existing theorem that

\[
P=JG>0
\]

supplies the positive cellular metric.  Define the adjoint with respect to
\(P\) and the Euler--CAP Dirac operator

\[
\mathcal D_{N,n}=d_{N,n}+d_{N,n}^{\dagger_P}.
\]

Because the cross-role coefficients are now part of \(d_{N,n}\), the energy
\(\|\mathcal D_{N,n}\Psi\|_P^2\) measures actual coupled-cell mismatch.  It
is not a scalar reservoir added after observing the desired inequality.

The local scattering operator may be taken as the Cayley transform

\[
W_{N,n}=(\mathcal D_{N,n}-iI)
        (\mathcal D_{N,n}+iI)^{-1}.
\]

Once the finite self-adjointness and invertibility obligations are proved,
\(W_{N,n}\) is unitary by construction.

## 4. Prove the one-cell Green factorization

Let \(T_{s,N,n}\) be the visible Mellin compression of \(W_{N,n}\),
\(D_{s,N,n}\) the orthogonal internal-detail compression, and
\(B_{s,N,n}\) the exterior trace.  Prove the finite matrix identity

\[
I-T_{s,N,n}^{*}T_{s,N,n}
=D_{s,N,n}^{*}D_{s,N,n}
+B_{s,N,n}^{*}\Lambda_{s,N,n}
+\Lambda_{s,N,n}^{*}B_{s,N,n}.
\tag{J}
\]

Every entry in (J) must reduce to:

- a primitive CAP incidence coefficient;
- a prime-orbit coefficient;
- a theta-reciprocity coefficient;
- a pole coefficient; or
- a collar summation-by-parts coefficient.

No entry may use \(\sigma\leq 1/2\), \(\Xi(s)=0\), RH, or
\(\sqrt{1-m_s^2}\).  This is the decisive finite theorem.  Evaluated on the
canonical current, it says

\[
\|\Psi\|_P^2-\|T_{s,N,n}\Psi\|_P^2
=\|D_{s,N,n}\Psi\|_P^2
+2\operatorname{Re}
  \langle\Lambda_{s,N,n}\Psi,B_{s,N,n}\Psi\rangle.
\]

The last term is signed.  Therefore the identity can hold away from the
critical line without contradicting the strict-right no-go theorem.

## 5. Authenticate refinement and telescope

Let \(S_n\) be exact Hat/CAP refinement.  Prove

\[
d_{N,n+1}S_n=S_nd_{N,n},
\qquad
W_{N,n+1}S_n=S_nW_{N,n},
\]

together with the corresponding detail and boundary identities.  Sum (J)
over a refined supertile.  Every internal boundary appears twice with
opposite orientation, hence cancels.  Structural induction gives

\[
\|\Psi_{N,n}\|_P^2-\|T_{s,N,n}\Psi_{N,n}\|_P^2
=\sum_{c\subseteq\mathcal P_n}\|D_{s,N,n,c}\Psi_{N,n}\|_P^2
+\mathsf{OuterFlux}_{s,N,n}.
\tag{G_n}
\]

This is the rigorous form of “local eddies remain as positive stored energy,
while internal interfaces disappear from the global ledger.”

## 6. Pass to hierarchy and arithmetic completion

Use the existing coherent Hat inverse limit and the proved Euler cutoff
convergence.  The new obligations are uniform bounds for the coupled detail
maps and convergence of the collar trace.  They must yield

\[
\|\psi_s\|_P^2-\|T_s\psi_s\|_P^2
=E_{\mathrm{detail}}(s)
+2\operatorname{Re}\langle\Lambda_s\psi_s,
\Xi_{\mathrm{EEP}}(s)\rangle,
\tag{G}
\]

where

\[
E_{\mathrm{detail}}(s)
=\lim_{N,n}\sum_c
  \|D_{s,N,n,c}\Psi_{N,n}\|_P^2\geq0.
\]

The equality of the exterior trace with \(\Xi_{\mathrm{EEP}}\) is a source
theorem derived from the prime, gamma, pole, and collar construction.  It may
not be inserted as a field of the completed state.

## 7. Close the zero and reflect

At a nontrivial native Xi zero, the boundary term in (G) vanishes.  The
already-proved nonzero Mellin-mode theorem gives \(\psi_s\ne0\).  Hence

\[
\|T_s\psi_s\|_P^2+E_{\mathrm{detail}}(s)
=\|\psi_s\|_P^2,
\]

so \(T_s\) is contractive on this nonzero mode and
\(\operatorname{Re}(s)\leq1/2\).  Apply the same construction to the chiral
reflection \(1-s\) to obtain the reverse inequality.  Therefore

\[
\operatorname{Re}(s)=1/2.
\]

The existing native-to-Mathlib bridge then concludes `RiemannHypothesis`.

## What each piece contributes

| Piece | Mathematical role | Physical picture |
|---|---|---|
| Authenticated CAP incidence | Legal local plumbing | Shape and orientation of every pipe |
| Euler source complex | Arithmetic input | Prime pulses, gamma reservoir, pole compensation |
| Mapping-cone coupling \(F\) | Inter-role legality | Valve plate joining the five pipes |
| Chirality \(J\) and metric \(P=JG\) | Positive energy | Pair forward/reverse eddies without losing energy |
| One-cell factorization (J) | Local conservation | Every junction balances input, detail, and boundary flux |
| Inflation naturality | Same law at all scales | The valve repeats inside every supertile |
| Telescoping | Cancels internal seams | Neighboring pipes share equal and opposite interfaces |
| Collar completion | Controls cutoffs | Temporary buffer that disappears in the infinite limit |
| Xi boundary | Exterior response | Net flow through the outer wall |
| Reflection | Opposite inequality | Run the same network in the opposite chiral orientation |

## Decisive acceptance tests

The construction succeeds only if all of the following hold:

1. the Wave 30 counterexample is rejected by the new chain-map legality rule;
2. the genuine finite Euler current is admitted for every parameter before
   any zero is inspected;
3. (J) is proved by finite symbolic algebra from source and incidence tables;
4. the detail term is a sum of actual squared CAP-cell norms;
5. the boundary trace converges to native Xi rather than being defined as Xi;
6. no constructor or theorem premise contains a critical-line inequality,
   universal admission, RH, or a norm-deficit square root; and
7. the final Lean dependency audit contains only standard foundational
   axioms.

The load-bearing research problem is item 3.  The mapping-cone and Dirac
framework specifies exactly where the missing coupling must live, but it does
not make the required factorization automatic.  If the finite source-derived
matrix is not positive-factorable modulo its boundary block, this route fails.
If it is, refinement and completion use machinery that is already present.

## Implemented source/occurrence reduction

The finite Green target above has now been reduced to a smaller typed block
that avoids postulating a Dirac matrix before its incidence entries are
known.  The actual legal Hat occurrence is retained, rather than immediately
compressed to a scalar detail.

For PF-normalized occurrence refinement (W_n), define

\[
P_n=W_n^*,\qquad V_n=W_nP_n,\qquad D_n=I-V_n.
\]

These are now executable Lean definitions on the full Mellin/Hat coefficient
carrier.  Primitive incidence proves

\[
\lVert x\rVert^2=\lVert V_nx\rVert^2+\lVert D_nx\rVert^2.
\]

The independently derived source-facing Euler port has

\[
w_{\rm in}=2B_{N,s},\qquad w_{\rm out}=0,
\qquad \operatorname{Flux}_{\rm source}=-2\lVert B_{N,s}\rVert^2.
\]

Hence the exact remaining constructor is an occurrence state (x_{N,s,n})
such that

\[
P_nx_{N,s,n}=J_nT_s\psi,
\]

and

\[
\lVert x_{N,s,n}\rVert^2
=\lVert J_n\psi\rVert^2-
  \operatorname{Flux}_{\rm source}(N,s).
\tag{SO}
\]

Once `(SO)` is constructed from the five-role source and CAP incidence, the
one-cell Green identity follows formally from the occurrence Pythagorean
theorem.  Internal refinement interfaces can then telescope using the
already-proved oriented boundary cancellation.

This reduction also supplies a strict regression guard.  Taking
(x=W_nJ_n\psi), the bare primitive lift, gives (D_nx=0) and
(P_nx=J_n\psi).  It realizes the weighted output only when the hierarchy
multiplier is one, hence—on a nonzero state—only at
\(\operatorname{Re}(s)=1/2\).  Ordinary legal refinement therefore cannot
be relabelled as the missing arithmetic incidence rule.

The next admissible proof must write (x_{N,s,n}) as a finite expression in
the prime, Archimedean, pole, collar, boundary, chirality, and legal child
occurrence data and prove both equations in `(SO)` by symbolic CAP algebra.
It may not define (x_{N,s,n})'s detail coefficient from a square root of
the desired norm deficit.  At a closed nonzero Euler port, existence of
`(SO)` already implies the forward half-plane bound; reflection would then
finish the critical-line deduction.

That finite expression has now been instantiated for the first source-first
candidate.  Let (q_{N,s,n}) place the sum of the five typed Euler source
ports at an authenticated legal child occurrence and define

\[
d_{N,s,n}=(I-W_nP_n)q_{N,s,n},
\]

\[
x_{N,s,n}=W_nJ_n(T_s\psi)+d_{N,s,n}.
\]

Lean proves

\[
P_n d_{N,s,n}=0,
\qquad
P_n x_{N,s,n}=J_n(T_s\psi),
\]

and

\[
\lVert x_{N,s,n}\rVert^2
=\lVert T_s\psi\rVert^2+\lVert d_{N,s,n}\rVert^2.
\]

Thus this candidate is a full source/occurrence realization if and only if

\[
\lVert d_{N,s,n}\rVert^2
=\lVert\psi\rVert^2+2\lVert B_{N,s}\rVert^2
-\lVert T_s\psi\rVert^2.
\tag{SOE}
\]

`(SOE)` is now the exact symbolic test, with both sides concretely defined.
At a closed boundary it reduces to the positive weighted Mellin defect and
therefore implies the forward half-plane inequality on a nonzero mode.  The
next calculation is to expand the left side using the source roles and PF
slot probabilities and compare it with the right side.  A failure of that
finite identity rejects this particular source insertion; a proof would
unlock refinement telescoping and completion.

## Authenticated occurrence correction

The provisional ten-child route above has now been superseded as a proposed
construction. Its variance theorem remains valid, but its row-major
role/channel-to-child assignment is not authenticated by the published CAP
labels.

The genuine construction uses all twenty-two labelled occurrences for each
of the five typed Euler roles. The nonlinear Fold junction supplies the
coupled role values, while the published CAP occurrence table supplies the
legal parent, slot, child type, orientation, and displacement. Lean now
proves that this route commutes with refinement and preserves the typed Fold
junction at every depth.

The same carrier has been Hilbertized without changing its geometry. Public
sixth-root orientations are undone before conditional expectation; the
native `A₂` coefficient energy is realized in six Euclidean coordinates; and
reciprocal child-count weights make the resulting occurrence map an
isometry. Its adjoint gives the canonical visible parent current and its
orthogonal complement gives the exact detail current.

For the primitive authenticated Fold route the detail is proved to be zero.
Thus ordinary legal incidence, even when combined correctly with the
nonlinear Fold equations, does not supply the missing weighted arithmetic
energy. The next admissible object is an additional typed inter-role
occurrence current, derived from the prime, Archimedean, pole, collar, and
boundary source rules, whose visible conditional expectation is the
Euler–Mellin output and whose detail energy satisfies the source-facing
signed Green identity. This conclusion is now a theorem about the actual
carrier rather than an inference from the diagnostic ten-child model.

### First authenticated source correction and its exact boundary

The first such correction has now been constructed without leaving the
published occurrence carrier. Each of the five typed roles and each parent
face uses its first authenticated child slot. Removing the conditional
expectation gives a genuine kernel detail. Its energy is not postulated: Lean
computes it as selected-child energy minus reciprocal-child-count coarse
energy.

Adding this detail to the legal lift of the weighted visible state gives the
correct readout and an exact positive Pythagorean ledger. The remaining Green
condition is a concrete equality between that finite source variance and the
independently defined Euler–Mellin/source-boundary residual.

This calculation also rejects the candidate in its generic form. On a
centered parameter with a closed Euler boundary, the required residual is
zero. Therefore a strictly positive first-child variance cannot be the final
detail. The successful current must use signed or chiral inter-role
cancellation so that the occurrence detail itself vanishes on a centered
closed port. This is stronger than merely choosing legal source occurrences,
and it is now the precise next finite incidence identity.

### Balanced boundary-controlled occurrence current

That next cancellation mechanism is now explicit.  For each genuine CAP
parent, a two-slot signed pattern routes the Fold-generated boundary
coefficient through actual authenticated occurrences.  Its signed sum is
zero for `H`, `P`, and `F`; `T` has no detail direction and is assigned zero.
The authenticated conditional expectation therefore annihilates the current
exactly.

Writing this current as \(d_{\partial,N,s,n}\), Lean proves

\[
P_{\rm auth}d_{\partial,N,s,n}=0
\]

and

\[
\lVert W_{\rm auth}y+d_{\partial,N,s,n}\rVert^2
=\lVert y\rVert^2+\lVert d_{\partial,N,s,n}\rVert^2,
\]

where the last norm is a literal finite sum over authenticated child slots.
Moreover, if the nonlinear Euler boundary is zero, reciprocal refinement
keeps the boundary role zero and hence

\[
d_{\partial,N,s,n}=0
\]

at every finite depth.  This supplies the correct geometric behavior at a
centered closed port and proves the Green comparison there.

What remains is the parameter-dependent magnitude theorem away from that
locus:

\[
\lVert d_{\partial,N,s,n}\rVert^2
=\lVert\psi_{N,s,n}\rVert^2
-\lVert T_s\psi_{N,s,n}\rVert^2
-\operatorname{Flux}_{\rm source}(N,s).
\]

The left side is now an independently constructed CAP occurrence energy; the
right side is the independently constructed Euler--Mellin/source residual.
Their equality cannot be obtained merely from zero-mean pairing, because
zero-mean pairing fixes visibility but not the parameter-dependent energy.
Indeed Lean proves that, for a nonzero closed finite Euler state, this exact
equality holds if and only if the parameter is centered.  The remaining
problem is therefore not an ambiguity in the carrier: it is precisely the
arithmetic admission theorem needed to show that every closed Euler state
obeys the concrete CAP Green law.
