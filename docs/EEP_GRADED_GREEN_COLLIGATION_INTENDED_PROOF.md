# The Graded Arithmetic CAP Green Colligation

## Exact intended proof of the remaining passivity bridge

![Proof roadmap](figures/graded_green_colligation_proof_roadmap.png)

## 0. Implementation result

The graded scale-collar half of this plan is now complete in Lean.  For every
real hierarchy multiplier (m) and every degree-two Hat state (psi), the
implementation constructs

\[
T_m\psi=m^2W^{[2]}\psi,
\qquad
D_m\psi=(1-m^2)W^{[2]}\psi,
\]

together with the signed Green port

\[
\Gamma_m\psi=(T_m\psi,D_m\psi).
\]

The finite identity

\[
\boxed{
\|\psi\|^2-\|T_m\psi\|^2
=\|D_m\psi\|^2+\Phi(\Gamma_m\psi)}
\tag{G0}
\]

has been proved without a zero, half-plane, critical-line, or RH premise.
Its exact flux is

\[
\Phi(\Gamma_m\psi)
=2m^2(1-m^2)\|\psi\|^2.
\]

This completes the signed reservoir required by the graded scale connection.
It does **not** yet identify that scale port with the independently
constructed arithmetic Euler source port.  Lean proves the exact boundary:
for a nonzero state at a closed Euler boundary,

\[
\boxed{
\Phi(\Gamma_{m(s)}\psi)
=\Phi(\Gamma_{\mathrm{Euler}}(s))
\quad\Longleftrightarrow\quad
\operatorname{Re}(s)=\frac12.}
\tag{G*}
\]

Therefore the local scale colligation is proved, while the cross-role
arithmetic gluing law remains the RH-strength step.  The already-constructed
raw five-role occurrence variance cannot supply that law: when its variance
is positive it overcounts the ledger even at a centered closed boundary.

Primary implementation:

- `EEPRH/AnalyticEEP/NativeEulerCAPGradedGreenColligation.lean`

Focused dependency audit:

- `EEPRH/Tests/NativeEulerCAPGradedGreenColligationAudit.lean`

## 1. What the preceding scale-connection theorem accomplished

The graded Hat scale connection retains the native Fold degrees

\[
(1,1,1,2,3)
\]

for the prime, Archimedean, pole, collar, and boundary roles.  It proves that
authenticated refinement, coarsening, and both Fold products commute with the
parameter-dependent hierarchy action.  On the degree-two collar, the exact
norm law is

\[
\lVert T_s\psi\rVert
=m(s)^2\lVert\psi\rVert,
\qquad
m(s)=\eta^{\operatorname{Re}(s)-1/2}.
\]

This identifies the arithmetic scale factor exactly.  It does **not** prove
that the observed channel is passive.  A commuting gearbox tells us the gear
ratio; it does not by itself provide an energy ledger.

The remaining theorem must exhibit the other channels through which the
primitive CAP junction routes energy.

## 2. Physical picture

![Physical intuition](figures/closed_hat_reservoir_physical_intuition.png)

Think of a finite Hat/CAP junction as a lossless tiled manifold with three
outputs:

1. the visible Euler--Mellin channel \(T_s\psi\);
2. an internal signed/chiral detail channel \(D_s\psi\);
3. an exterior Green boundary port \(\Gamma_s\psi\).

For a generic parameter, the exterior port may exchange signed flux with the
rest of the hierarchy.  At a zero of the intrinsic Xi boundary, that exterior
port closes.  Once it is closed, no energy can enter from outside.  If the
internal detail energy is a genuine positive norm, losslessness reduces to

\[
\lVert\psi\rVert^2
=\lVert T_s\psi\rVert^2+\lVert D_s\psi\rVert^2,
\]

and therefore

\[
\lVert T_s\psi\rVert\leq\lVert\psi\rVert.
\]

The word **reservoir** does not mean that an arbitrary sink may be invented to
remove a desired deficit.  It means that primitive CAP incidences must already
contain an orthogonal internal current that becomes visible when the full
five-role junction is represented rather than only its scalar collar readout.

## 3. Finite carriers and maps

At hierarchy depth \(n\), define:

- \(H_{2,n}\): the authenticated degree-two collar carrier;
- \(K_n\): the cross-role signed/chiral detail carrier;
- \(B_n\): the exterior Green-port carrier;
- \(W_{2,n}:H_{2,n}\to H_{2,n+1}\): authenticated degree-two refinement;
- \(P_{2,n}:H_{2,n+1}\to H_{2,n}\): authenticated coarsening;
- \(J_{s,n}\): the intrinsic Euler-current insertion into the finite CAP
  junction;
- \(T_{s,n}\): its visible degree-two Euler--Mellin output;
- \(D_{s,n}\): its internal cross-role detail output;
- \(\Gamma_{\mathrm{in},s,n}\) and
  \(\Gamma_{\mathrm{out},s,n}\): its incoming and outgoing boundary waves.

The already-proved graded connection supplies

\[
T_{s,n}=m(s)^2W_{2,n}
\]

on the native collar carrier, together with Fold/refinement covariance.

The new map \(D_{s,n}\) must be constructed directly as follows:

1. form the five primitive Euler currents before any zero is assumed;
2. apply the authenticated cross-role CAP incidence map;
3. orient the paired incidences using chirality and face orientation;
4. send cancellable internal pairs to opposite signed coordinates;
5. retain the uncancelled orthogonal current in \(K_n\).

Schematically,

\[
D_{s,n}=R_nQ_{s,n},
\]

where \(Q_{s,n}\) is the primitive five-role CAP current and \(R_n\) is a
fixed incidence-derived routing map.  Neither definition may mention a Xi
zero, the critical line, contractivity, or a square root of a desired norm
defect.

## 4. The one-cell theorem

Package the visible, detail, and boundary outputs as the finite colligation

\[
U_{s,n}
\begin{pmatrix}
\psi\\
\Gamma_{\mathrm{in},s,n}\psi
\end{pmatrix}
=
\begin{pmatrix}
T_{s,n}\psi\\
D_{s,n}\psi\\
\Gamma_{\mathrm{out},s,n}\psi
\end{pmatrix}.
\]

The load-bearing finite theorem is

\[
\boxed{
\lVert\psi\rVert^2
+\lVert\Gamma_{\mathrm{in},s,n}\psi\rVert^2
=
\lVert T_{s,n}\psi\rVert^2
+\lVert D_{s,n}\psi\rVert^2
+\lVert\Gamma_{\mathrm{out},s,n}\psi\rVert^2.}
\tag{G1}
\]

Equivalently, in signed Green form,

\[
\boxed{
\lVert\psi\rVert^2-\lVert T_{s,n}\psi\rVert^2
=\lVert D_{s,n}\psi\rVert^2
+\Phi_{s,n+1}-\Phi_{s,n}.}
\tag{G2}
\]

Here \(\Phi\) is the oriented exterior flux.  The proof is not an abstract
existence argument.  It is a finite matrix identity obtained by expanding the
authenticated CAP incidence table, pairing oppositely oriented internal
faces, and applying the Fold chain rule.

In Lean, the decisive local statement should have the form

```lean
theorem gradedEulerCAP_oneCellGreen
    (cutoff : EulerCutoff) (point : SpectralPoint)
    (depth : Nat) :
    ‖inputCurrent cutoff point depth‖ ^ 2 +
        ‖incomingBoundaryWave cutoff point depth‖ ^ 2 =
      ‖gradedVisibleCurrent cutoff point depth‖ ^ 2 +
        ‖gradedDetailCurrent cutoff point depth‖ ^ 2 +
        ‖outgoingBoundaryWave cutoff point depth‖ ^ 2 := by
  -- finite authenticated CAP-incidence calculation only
```

## 5. Why this theorem is non-circular

The following acceptance tests are mandatory:

1. \(D_{s,n}\) is defined before any Xi-zero hypothesis.
2. Its definition contains no `sqrt`, positive part, norm deficit, half-plane
   predicate, admitted fibre, or critical-line condition.
3. The source coefficients are the independently defined prime,
   Archimedean, and pole coefficients.
4. The routing matrix is obtained from authenticated CAP occurrences,
   orientation, chirality, Fold, and refinement.
5. Equation (G1) is verified by finite symbolic algebra, not made true by a
   definition of \(D_{s,n}\).
6. The detail form is positive because it is an ordinary Hilbert norm on
   explicit coordinates, not because the desired residual was assumed
   nonnegative.

An especially useful audit is the local defect matrix

\[
K_{s,n}
=I-T_{s,n}^{*}T_{s,n}
-\Gamma_{\mathrm{out},s,n}^{*}\Gamma_{\mathrm{out},s,n}
+\Gamma_{\mathrm{in},s,n}^{*}\Gamma_{\mathrm{in},s,n}.
\]

The construction must prove, from the explicit incidence-derived map,

\[
K_{s,n}=D_{s,n}^{*}D_{s,n}.
\]

It is not acceptable to start with \(K_{s,n}\) and define
\(D_{s,n}=\sqrt{K_{s,n}}\), because positivity of that operator is the very
fact the proof needs to derive.

## 6. Inflation, gluing, and telescoping

Prove that the detail and boundary maps commute with authenticated refinement:

\[
D_{s,n+1}W_{2,n}=V_nD_{s,n},
\qquad
\Gamma_{s,n+1}W_{2,n}=G_n\Gamma_{s,n},
\]

for the induced detail and boundary refinements \(V_n,G_n\).

Sum (G2) over all cells in a finite inflated patch.  Every internal face
appears twice with opposite orientation, so its Green flux cancels.  The
result is

\[
\lVert\psi_n\rVert^2-\lVert T_{s,n}\psi_n\rVert^2
=\lVert D_{s,n}\psi_n\rVert^2
+\Phi^{\mathrm{outer}}_{s,n}.
\tag{G3}
\]

This is the precise mathematical form of the physical claim that internal
eddies may retain energy, but they cannot create net energy across the global
boundary.

## 7. Completion

Use the already-established coherent hierarchy and isometric graded
refinement to prove:

1. the finite currents form compatible inverse/direct-limit families;
2. the visible and detail norms have well-defined limits;
3. internal flux cancellation is stable under the limit;
4. the outer Green trace converges to the completed intrinsic Xi boundary.

The completed identity is

\[
\lVert\psi\rVert^2-\lVert T_s\psi\rVert^2
=\lVert D_s\psi\rVert^2+\Phi_s^{\mathrm{outer}}.
\tag{G4}
\]

## 8. Closing the Xi boundary

The intrinsic Euler construction already identifies its outer scalar boundary
with \(\Xi_{\mathrm{EEP}}(s)\).  The boundary theorem required here is the
state-level statement

\[
\Xi_{\mathrm{EEP}}(s)=0
\Longrightarrow
\Gamma_{\mathrm{in},s}\psi_s
=\Gamma_{\mathrm{out},s}\psi_s
=0.
\tag{G5}
\]

Substituting (G5) into (G4) yields

\[
\lVert\psi_s\rVert^2
=\lVert T_s\psi_s\rVert^2+\lVert D_s\psi_s\rVert^2,
\]

and hence

\[
\lVert T_s\psi_s\rVert\leq\lVert\psi_s\rVert.
\tag{G6}
\]

This is the desired passivity theorem.  It is a consequence of a closed
lossless tiled junction, not a field inserted into the definition of a legal
completion.

## 9. From passivity to the critical line

For the nonzero intrinsic Mellin witness, the graded scale theorem gives

\[
\lVert T_s\psi_s\rVert
=m(s)^2\lVert\psi_s\rVert.
\]

Together with (G6), nonzeroness gives

\[
m(s)^2\leq1,
\qquad
\operatorname{Re}(s)\leq\frac12.
\]

Apply the intrinsic reflection involution to obtain the reverse inequality

\[
\operatorname{Re}(s)\geq\frac12.
\]

Therefore

\[
\operatorname{Re}(s)=\frac12.
\]

If the local construction, telescoping, completion, and boundary-closing
theorems above are completed without any hidden admission or critical-line
hypothesis, they discharge the current parameter-weighted passivity gap and
feed directly into the existing reflection/RH reduction.

## 10. Executed implementation sequence

The implementation proceeded in this order:

1. constructed the canonical degree-two visible, detail, and signed port;
2. proved the one-cell identity (G0) for every real multiplier;
3. proved its wave-polarized augmented lossless form;
4. proved that the detail closes exactly at unit squared multiplier, hence at
   the center for the positive Hat hierarchy multiplier;
5. connected the independently constructed Euler source port and proved that
   its signed flux is zero whenever the Euler boundary is closed;
6. defined the precise arithmetic/scale flux-match proposition;
7. proved that, at a closed nonzero boundary, this match is equivalent to the
   center-line equation;
8. audited the existing raw five-role source occurrence reservoir and proved
   that positive source variance rejects it as the missing ledger;
9. added a focused axiom audit;
10. built the implementation and audit successfully.

The remaining implementation is no longer an unspecified positive
reservoir.  It is one concrete theorem: derive the arithmetic/scale flux
match from a new authenticated cross-role incidence law that is independent
of the critical-line statement.  The present CAP occurrence table does not
contain that law.

## 11. Decisive outcome

The execution produced a mixed but exact result:

- **Pass:** the graded Hat scale connection has a canonical, positive-detail,
  all-plane signed Green colligation.  Its local identity is proved and its
  construction is non-circular.
- **Obstruction:** the currently authenticated five-role CAP incidence table
  does not derive the arithmetic/scale port match.  At a closed nonzero Euler
  boundary, that match is equivalent to the center-line statement.  The raw
  source occurrence detail is also ruled out by an explicit positive-variance
  countercondition.

Thus the missing object is not another scale normalizer or a manufactured
norm residual.  It is an independently authenticated arithmetic cross-role
incidence law whose two boundary traces are the Euler source port and the
graded scale port.  Until such a law is constructed and proved, the present
result is an exact colligation theorem and an exact RH-strength reduction,
not an independent proof of RH.
