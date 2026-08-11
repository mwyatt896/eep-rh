# The CAP potential reservoir: exact proof plan

![The CAP potential reservoir proof roadmap](figures/cap-potential-reservoir-proof-roadmap.png)

## 1. Where this fits

The visible continuous theta channel is already exact. In normalized
coordinates \(f=Kr\),

\[
Lr=-iK^2r',
\qquad
Gr=-K^2r''-KK'r'+Vr,
\qquad
V=(K')^2-KK''.
\]

The local Green calculation is

\[
\Delta_{\mathrm{vis}}(r,s)
=
\partial_x B_{\mathrm{vis}}(r,s)
+iV'\overline r s.
\tag{1}
\]

The final term is distributed work performed by the changing theta
potential. Ordinary shared-edge CAP cancellation sees only boundary flux and
therefore cannot remove it.

The proposed repair is not to change \(G\). That was ruled out because a
scalar correction changes the exact theta-mode equation. Instead, enlarge
the positive carrier by a separately derived reservoir:

\[
\mathcal H_{\mathrm{tot}}
=
\mathcal H_{\mathrm{vis}}\oplus\mathcal H_{\mathrm{res}}.
\]

Its Green defect must be

\[
\Delta_{\mathrm{res}}(r,s)
=
\partial_x B_{\mathrm{res}}(r,s)
-iV'\overline r s.
\tag{2}
\]

Adding (1) and (2) then gives a pure boundary law.

## 2. Why the construction sounds familiar

Three earlier constructions provide most of the language:

1. The augmented signed-Green module constructs oriented CAP boundary ports
   and proves that opposite orientations cancel on glued cells.
2. The graded-Green colligation constructs positive incoming/outgoing waves
   and an independently defined signed reservoir at a finite Fold collar.
3. The theta-normalized CAP completion resolves a global positive energy
   into summable primitive Hat-frequency cells and proves exact inflation
   reindexing.

What none of them proves is the continuous differential bridge

\[
\text{primitive theta/CAP incidence}
\Longrightarrow
-i(K'K''-KK''')\overline r s.
\]

That bridge is the new theorem. Once it exists, the previous gluing,
telescoping, and completion machinery can be reused.

## 3. Step A — obtain a third-order primitive theta ledger

Write the centered logarithmic theta kernel as a sum of authenticated
frequency atoms:

\[
K(x)=\sum_{\nu}k_\nu(x).
\]

Prove:

1. every \(k_\nu\) is \(C^3\);
2. the derivative families \(k_\nu^{(j)}\), \(0\le j\le3\), are normally
   summable on compact logarithmic intervals;
3. the required globally weighted sums are integrable;
4. termwise differentiation is valid:

\[
K^{(j)}=\sum_\nu k_\nu^{(j)}
\qquad(0\le j\le3).
\tag{3}
\]

This extends the existing theta-cell ledger from energy values to the jets
actually appearing in (1).

## 4. Step B — construct the oriented pair potential

For every ordered pair of theta atoms define

\[
P_{\mu\nu}
=
k'_\mu k'_\nu-k_\mu k''_\nu.
\tag{4}
\]

The pair is ordered because orientation matters. Prove:

\[
\sum_{\mu,\nu}P_{\mu\nu}
=(K')^2-KK''
=V,
\tag{5}
\]

and

\[
P'_{\mu\nu}
=
k''_\mu k'_\nu-k_\mu k'''_\nu,
\qquad
\sum_{\mu,\nu}P'_{\mu\nu}=V'.
\tag{6}
\]

Equations (4)--(6) are derived before a spectral parameter or zero is
introduced. They authenticate the reservoir coefficient as a primitive
theta-pair current rather than defining it from the desired Green deficit.

## 5. Step C — realize each pair as a chiral CAP port

Create a finite typed cell for

\[
(\mu,\nu,\chi),
\qquad
\chi\in\{+,-\},
\]

where \(\chi\) is the CAP orientation/chirality. Its state consists of the
two theta jets needed by (4), its boundary row is taken from the authenticated
oriented CAP incidence, and reversing \(\chi\) reverses its signed normal
flux.

The local port-Hamiltonian matrix has the form

\[
J=
\begin{pmatrix}
0&-1\\
1&0
\end{pmatrix},
\tag{7}
\]

while its positive storage metric \(H_{\mu\nu}(x)\) is built from the
positive Gaussian theta-atom weights. The decisive finite matrix identity is

\[
H'_{\mu\nu}
+A_{\mu\nu}^{*}H_{\mu\nu}
+H_{\mu\nu}A_{\mu\nu}
=
-P'_{\mu\nu}\,\Pi_{\mathrm{vis}}
+\partial_{\mathrm{CAP}}C_{\mu\nu}.
\tag{8}
\]

Here \(A_{\mu\nu}\) is the local scale-transport matrix,
\(\Pi_{\mathrm{vis}}\) couples to \(\overline r s\), and
\(\partial_{\mathrm{CAP}}C_{\mu\nu}\) is a signed cellular boundary.

Equation (8) is the primary acceptance gate. Every entry must come from the
theta-atom formulas and the CAP incidence table. No square root of a desired
defect, zero location, or passivity assumption is allowed.

## 6. Step D — prove the one-cell reservoir Green identity

Let \(Q_{\mu\nu,\chi}(r)\) be the pair current obtained by coupling the
visible normalized state \(r\) to the cell of Step C. Define reservoir gauge
and generator maps from the port-Hamiltonian incidence:

\[
L_{\mathrm{res}}Q,
\qquad
G_{\mathrm{res}}Q.
\]

Polarizing (8) must give

\[
\begin{aligned}
&
\langle G_{\mathrm{res}}Q(r),
        L_{\mathrm{res}}Q(s)\rangle
-
\langle L_{\mathrm{res}}Q(r),
        G_{\mathrm{res}}Q(s)\rangle\\
&\qquad
=
-iP'_{\mu\nu}\overline r s
+\partial_x B_{\mu\nu}(r,s)
+\partial_{\mathrm{CAP}}S_{\mu\nu}(r,s).
\end{aligned}
\tag{9}
\]

Summing (9) over \((\mu,\nu,\chi)\), using (6), gives (2).

## 7. Step E — prove the reservoir is dark to the visible mode

Cancellation of the Green defect is not enough. The added channel must not
change the already-proved equation

\[
Gr+\alpha Lr=0.
\]

Construct a reservoir lift \(Q_\alpha(r)\) from the same primitive cell
transport, with no feedback into the visible component, and prove

\[
G_{\mathrm{res}}Q_\alpha(r)
+\alpha L_{\mathrm{res}}Q_\alpha(r)
=0.
\tag{10}
\]

The two chiral boundary outputs must cancel:

\[
\operatorname{out}_{+}(Q_\alpha)
+\operatorname{out}_{-}(Q_\alpha)=0.
\tag{11}
\]

Physically, the reservoir stores and returns the potential work while
remaining a balanced or dark side channel. If (10) or (11) requires
\(\operatorname{Re}(s)=1/2\) as an input, the construction is circular and
must be rejected.

## 8. Step F — telescope and complete

After (8)--(11):

1. glue opposite CAP orientations so all internal cellular seams cancel;
2. sum the primitive theta-pair ledger using normal convergence;
3. let finite logarithmic cutoffs tend to infinity using Gaussian tail
   estimates;
4. obtain the global positive identity

\[
\langle \mathbb Gf,\mathbb Lg\rangle
=
\langle \mathbb Lf,\mathbb Gg\rangle;
\tag{12}
\]

5. close the compact legal core in the positive graph norm;
6. admit the explicit bilateral theta mode and retain its nonzero visible
   gauge;
7. apply the already-proved centered-pencil theorem.

Only after these steps would the construction supply the missing positive
closed pencil used by the conditional RH reduction.

## 9. Physical picture

The visible theta channel is a pipe whose effective cross-section changes
with logarithmic scale. The term \(V'\) is distributed pressure work caused
by that changing cross-section. Closing the pipe’s endpoints does not erase
that interior work.

The reservoir is the tiling analogue of a lossless elastic side wall. Each
oriented theta-frequency pair stores a small amount of the work; the
opposite chirality stores the complementary orientation. Shared Hat edges
cancel internally, inflation reorganizes rather than creates energy, and
the two chiral outputs cancel so the main current remains unchanged.

## 10. Acceptance and failure conditions

The route passes only if all of the following are proved independently:

- third-order theta-atom summability;
- the pair identities (5) and (6);
- positivity of \(H_{\mu\nu}\);
- the incidence-derived Lyapunov/Green identity (8);
- the dark-mode intertwining (10) and (11);
- tail vanishing and graph closure.

The route fails if the only possible \(H_{\mu\nu}\) is indefinite, if the
reservoir feeds back into the visible pencil, or if its closure is equivalent
to assuming the spectral parameter real. Those are explicit theorem tests,
not matters of interpretation.

## 11. Execution result

The finite primitive-pair and positive-reservoir construction has now been
executed symbolically.

First, the genuine logarithmic theta atoms are proved smooth through every
finite order. Lean differentiates every finite cutoff termwise and constructs

\[
V_N=(K_N')^2-K_NK_N'',
\qquad
V_N'=K_N'K_N''-K_NK_N'''.
\]

Both are exactly the sums of the ordered primitive-pair cells
$P_{\mu\nu}$ and $P'_{\mu\nu}$. This completes the finite form of Steps A
and B without a spectral parameter or zero hypothesis.

Second, each real pair coefficient $p'=P'_{\mu\nu}$ has a positive scalar
reservoir with energy ‖q‖² and differential generator

\[
G_{\rm res}q=-iq'+\frac{i p'}2q,
\qquad L_{\rm res}q=q.
\]

Its exact Green law is

\[
\Delta_{\rm res}
=\partial_x(i\bar q t)-ip'\bar q t.
\]

It also has, for every complex $\alpha$, the explicit homogeneous mode

\[
q_\alpha(x)=
\exp\!\left(\frac{P_{\mu\nu}(x)}2-i\alpha x\right),
\qquad
(G_{\rm res}+\alpha L_{\rm res})q_\alpha=0.
\]

The same statement is instantiated with the actual finite theta-cutoff
potential, so the reservoir coefficient is derived from primitive atoms
rather than entered as a desired norm defect.

Finally, the cross-carrier acceptance test is exact. A diagonal lift $q=r$
preserves the visible polarization and cancels the Green bulk term, but it
closes the reservoir pencil exactly when

\[
r'=\left(\frac{p'}2-i\alpha\right)r.
\]

For the concrete centered theta mode $u_\alpha$, whose independently proved
transport is $u_\alpha'=-i\alpha u_\alpha+K$, this becomes

\[
K=\frac{p'}2u_\alpha.
\]

Lean proves this equivalence; it does not assume it. Thus the scalar
reservoir combines positivity, primitive Green cancellation, and
arbitrary-parameter homogeneous transport, but its closed mode is not yet
proved to be the same carrier as the visible theta mode. The remaining
construction is a genuinely coupled multi-channel CAP port whose positive
metric and transport simultaneously preserve visible polarization, realize
the affine theta source, retain the reservoir flux, and close for every
$\alpha$ without inserting centeredness or passivity.
