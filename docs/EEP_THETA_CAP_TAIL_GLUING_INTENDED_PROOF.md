# The Theta/Archimedean CAP Tail-Gluing Theorem

## Intended proof, physical interpretation, and formal acceptance tests

This note specifies the theta/CAP tail-gluing route and records its present
formal status.  The bilateral clock, Poisson annuli, discrete product rule,
finite telescoping, analytic tails, and local Green identity are now proved
in `NativeEulerCAPThetaTailGluing.lean`.  The execution also proved a sharp
interface theorem: a closedness-preserving router cannot identify a closed
theta annulus with the primitive reservoir away from the center line.  A
genuine external Euler/theta seam is therefore necessary.

The key correction is:

> The positive primitive reservoir should not disappear at a completed Euler zero. It should remain as the nonnegative CAP-detail energy that absorbs the scale mismatch. What must disappear is the **outer Euler boundary flux**, while the two infinite theta tails must vanish by estimates proved independently of any zero or critical-line premise.

That distinction converts the desired conclusion from a circular assertion,

\[
\Xi(s)=0 \Longrightarrow \mathcal E_{\mathrm{res}}(s)=0,
\]

which is already equivalent to center-line selection for the present nonzero collar, into a genuine Green identity,

\[
\|\psi_s\|^2-\|T_s\psi_s\|^2
=\mathcal E_{\mathrm{res}}(s)\ge 0.
\]

The zero closes the external boundary; it does not erase the interior detail energy.

![Physical theta/CAP tail-gluing picture](figures/theta_cap_tail_gluing_physical.png)

## 1. Where this fits in the complete argument

The intended chain is

\[
\begin{aligned}
&\text{primitive Hat/CAP incidence}\\
&\Longrightarrow \text{positive scale-mismatch reservoir}\\
&\Longrightarrow \text{theta/Archimedean bilateral annular current}\\
&\Longrightarrow \text{one-annulus signed Green identity}\\
&\Longrightarrow \text{finite telescoping identity}\\
&\Longrightarrow \text{vanishing upper and lower tails}\\
&\Longrightarrow \text{completed positive Green identity}\\
&\Longrightarrow \text{forward passivity at a completed Euler zero}\\
&\Longrightarrow \Re(s)\le \tfrac12\\
&\overset{\text{reflection}}{\Longrightarrow}\Re(s)=\tfrac12.
\end{aligned}
\]

The first line already exists. The final reflection implication already exists. The missing bridge is the middle: the arithmetic theta current must be shown to use the same CAP boundary ledger as the primitive scale reservoir.

In the river picture, the primitive incidence construction has already built a lawful side basin. Theta reciprocity tells us how water entering at very fine scales reappears at coarse scales, together with a neutral compensation stream. The theorem to construct says that these streams are connected to the side basin by the same authenticated tile junctions. At a zero, the external outlet is closed; conservation then says that any loss from the visible channel is stored as nonnegative detail energy rather than amplified.

## 2. What is already proved

### 2.1 Primitive CAP reservoir

The current formalization constructs the scale mismatch directly from incidence:

\[
q_s=1-m_s,
\qquad
m_s=\eta^{\sigma-1/2}.
\]

It proves that the primitive side current is supported only on the collar and boundary roles, that its coboundary is the authenticated trace, and that the occurrence lift has a positive squared norm. It also proves, for a nonzero collar,

\[
\mathcal E_{\mathrm{res}}(s)=0
\iff \sigma=\tfrac12.
\]

This is why asking the reservoir itself to vanish at every Euler zero is not an independent route: it asks for the critical-line conclusion in another form.

### 2.2 Theta reciprocity

The arithmetic theta module already proves the exact Poisson relation

\[
\Theta(\pi a)=a^{-1/2}\Theta(\pi/a)
\]

and the renormalized three-channel balance

\[
\theta_0(\pi a)
=a^{-1/2}\theta_0(\pi/a)+(a^{-1/2}-1).
\]

The last summand is the neutral/pole reservoir required to prevent the small-scale tail from diverging.

### 2.3 Existing finite Green machinery

The graded collar already satisfies an all-plane one-cell identity of the form

\[
\|u\|^2-\|V_m u\|^2
=\|D_m u\|^2+\operatorname{Flux}(B_m u).
\]

Both the detail current and the signed port are constructed before a zero is mentioned. The remaining task is not to invent positivity; it is to identify the theta/Euler arithmetic boundary with this already-authenticated geometric port.

## 3. Exact construction

### Step A — Bilateral hierarchy clock

Let \(\eta>1\) be the normalized Hat inflation scale and let \(n\in\mathbb Z\). Define

\[
x_n=n\log\eta,
\qquad
a_n=\eta^{2n},
\qquad
t_n=\pi a_n.
\]

Then

\[
t_{-n}=\frac{\pi^2}{t_n}.
\]

This is the exact scale involution needed by theta reciprocity. Geometrically, \(n\mapsto n+1\) inflates the Hat hierarchy, while \(n\mapsto-n\) exchanges the fine and coarse tails.

### Step B — Native three-channel theta annulus

At every level define the signed channel data

\[
\begin{aligned}
U_n&=\theta_0(t_n),\\
L_n&=a_n^{-1/2}\theta_0(t_{-n}),\\
N_n&=a_n^{-1/2}-1.
\end{aligned}
\]

Poisson reciprocity gives, before imposing \(\Xi(s)=0\),

\[
U_n-L_n-N_n=0.
\]

These three terms are placed on authenticated CAP roles:

- \(U_n\): outward/coarse theta current;
- \(L_n\): inward/fine reflected theta current;
- \(N_n\): neutral Archimedean/pole compensation current.

The construction must use the existing orientation, chirality, occurrence, and Fold data. It may not introduce a freely chosen scalar reservoir.

### Step C — Mellin weight and discrete Leibniz law

For \(s=\sigma+i\tau\), define the hierarchy weight

\[
w_s(n)=\exp\!\left((s-\tfrac12)x_n\right).
\]

The transition from level \(n\) to \(n+1\) multiplies its magnitude by

\[
m_s=\eta^{\sigma-1/2}
\]

and rotates its phase by a unit complex factor determined by \(\tau\). Thus the phase is energy-neutral and the real part controls expansion or contraction.

For the CAP difference operator \(\delta\), prove the finite identity

\[
\delta(w_s\Theta)
=w_s\,\delta\Theta+(\delta w_s)\Theta.
\]

Because \(w_s(n+1)=m_s e^{i\tau\log\eta}w_s(n)\), the second term contains exactly the scale defect \(q_s=1-m_s\). The target theorem is

\[
\boxed{
\text{the boundary of }(\delta w_s)\Theta
=\text{the boundary of the primitive CAP reservoir}.}
\]

This is the central arithmetic–geometry intertwining identity. It must be established by expanding both sides into the finite authenticated occurrence basis and comparing coefficients.

### Step D — One-annulus positive Green identity

Let \(\psi_{s,n}\) be the visible Mellin channel, \(R_{s,n}\) the occurrence lift of the primitive reservoir, and \(\Phi_{s,n}\) the oriented theta/CAP boundary potential. Prove

\[
\boxed{
\|\psi_{s,n}\|^2-\|T_s\psi_{s,n}\|^2
=\|R_{s,n}\|^2
+\Phi_{s,n+1}-\Phi_{s,n}
+\mathcal B_{s,n}.}
\]

Here \(\mathcal B_{s,n}\) is the external Euler/Mellin seam. It is not discarded at finite depth. The proof should be a finite symbolic identity over the authenticated CAP incidence table:

1. expand the visible, detail, and boundary channels;
2. use the signed local Green identity on each occurrence;
3. pair opposite internal orientations;
4. use the discrete Leibniz identity to identify the remaining scale collar;
5. collect the genuinely external Euler boundary in \(\mathcal B_{s,n}\).

No infinite argument and no RH premise occurs in this step.

### Step E — Finite symmetric telescoping

Sum from \(-N\) to \(N\). Internal CAP boundaries cancel:

\[
\begin{aligned}
\sum_{n=-N}^{N}
\bigl(\|\psi_{s,n}\|^2-\|T_s\psi_{s,n}\|^2\bigr)
&=\sum_{n=-N}^{N}\|R_{s,n}\|^2\\
&\quad+\Phi_{s,N+1}-\Phi_{s,-N}\\
&\quad+\sum_{n=-N}^{N}\mathcal B_{s,n}.
\end{aligned}
\]

The last sum is the finite Euler boundary observable. In the completed limit it is the Xi boundary, but that identification must be proved by the Mellin transform calculation rather than stipulated.

### Step F — Independent two-tail estimates

Both estimates must hold before assuming that \(s\) is a zero.

#### Upper tail: \(n\to+\infty\)

The theta remainder has Gaussian decay. Prove, uniformly for \(s\) in every compact vertical substrip,

\[
|w_s(n)\theta_0(\pi\eta^{2n})|
\le C_K\eta^{A_Kn}e^{-\pi\eta^{2n}}
\longrightarrow0.
\]

The super-exponential theta decay dominates every Mellin exponential allowed on a compact strip.

#### Lower tail: \(n\to-\infty\)

Direct estimation fails because the unrenormalized theta function grows. Apply exact Poisson reciprocity first. The neutral channel \(N_n=a_n^{-1/2}-1\) cancels the nondecaying term, leaving a reflected upper-tail theta remainder. Hence

\[
\Phi_{s,-N}\longrightarrow0.
\]

This is why the Archimedean/pole channel is structural rather than decorative.

### Step G — Completion and center-line consequence

After the two tails vanish, pass to the limit:

\[
\|\psi_s\|^2-\|T_s\psi_s\|^2
=\sum_{n\in\mathbb Z}\|R_{s,n}\|^2
+\mathcal B_s.
\]

The right-hand reservoir term is nonnegative. If the independently proved Mellin boundary identification gives

\[
\Xi(s)=0 \Longrightarrow \mathcal B_s=0,
\]

then

\[
\|T_s\psi_s\|\le\|\psi_s\|.
\]

For a nonzero Mellin mode with scale multiplier \(m_s=\eta^{\sigma-1/2}\), this implies \(m_s\le1\), hence

\[
\sigma\le\tfrac12.
\]

Apply the functional-equation reflection \(s\mapsto1-\bar s\) to obtain \(\sigma\ge\tfrac12\), and therefore

\[
\sigma=\tfrac12.
\]

This last deduction is formal once the theta/CAP gluing theorem, the tail estimates, and the Mellin boundary identification are proved.

![Theta/CAP proof roadmap](figures/theta_cap_tail_gluing_proof_roadmap.png)

## 4. Lean implementation plan

Create `EEPRH/AnalyticEEP/NativeEulerCAPThetaTailGluing.lean` with the following objects and theorem sequence:

1. `thetaHierarchyTime : ℤ → ℝ`
2. `thetaHierarchyTime_neg`
3. `thetaCAPAnnulusCurrent`
4. `thetaCAPAnnulus_closed`
5. `mellinHierarchyWeight`
6. `mellinHierarchyWeight_succ`
7. `thetaCAP_discreteLeibniz`
8. `thetaCAP_boundary_eq_primitiveReservoir`
9. `thetaCAP_oneAnnulus_green`
10. `finiteThetaCAP_green_telescopes`
11. `thetaCAP_upperTail_tendsto_zero`
12. `thetaCAP_lowerTail_tendsto_zero`
13. `completedThetaCAP_green`
14. `forwardPassivity_of_nativeXi_zero`
15. connect to the existing reflection/RH reduction.

The implementation should reuse:

- `NativeArithmeticThetaReciprocity.lean` for Poisson reciprocity and theta decay;
- `NativeEulerCAPPrimitiveReservoirIncidence.lean` for the primitive scale reservoir;
- `NativeEulerCAPGradedGreenColligation.lean` for the finite positive Green identity;
- the bilateral seam work for the Mellin boundary, after replacing any packaged analytic-law premise with the exact theorem actually proved from the theta integral.

## 5. Non-circular acceptance tests

The construction passes only if all of the following hold:

1. The theta annular current is defined for general \(s\), before any zero is assumed.
2. The positive reservoir is the occurrence lift of primitive incidence, not the square root of a desired deficit.
3. The one-annulus identity is a finite coefficient calculation.
4. The metric is fixed before the spectral parameter or zero is selected.
5. Both tail estimates hold on parameter regions, not only at critical-line points.
6. The only use of \(\Xi(s)=0\) is to close the final external Mellin boundary.
7. Neither `Re(s) = 1/2`, forward admission, passivity, nor an RH-equivalent fibre hypothesis appears as an input.

## 6. Status ledger

| Component | Status |
|---|---|
| Primitive incidence reservoir and positive occurrence energy | Proved |
| Exact theta/Poisson reciprocity with neutral reservoir | Proved |
| Existing finite graded Green identity | Proved |
| Bilateral scale clock and exact three-channel theta annulus | Proved |
| Exact Poisson closure at every integral scale | Proved |
| Mellin hierarchy multiplier and discrete Leibniz law | Proved |
| One-annulus graded CAP Green identity | Proved independently and reused |
| Finite and symmetric annular telescoping | Proved |
| Upper and lower centered-theta integral tails | Proved as improper-integral limits |
| Closed theta-only router to primitive reservoir off center | Ruled out; an external seam is necessary |
| Discrete Leibniz-to-primitive-reservoir identity with that external seam | Still to derive from authenticated arithmetic incidence |
| Unconditional Mellin boundary identification with Xi | Partially packaged; exact premise-free theorem still required |
| Completed passivity at an Euler zero | Consequence of the preceding items |
| RH | Consequence only after every preceding proof obligation passes |

## 7. Bottom line

The exact fix is not to force the positive reservoir to vanish. It is to prove that theta reciprocity glues the arithmetic Euler current to the same signed CAP boundary ledger that already produces the positive reservoir. The formal execution now proves why the external seam cannot be omitted: closed theta input alone has zero cellular boundary, whereas the primitive reservoir has a nonzero collar trace away from the center. Once a genuinely incidence-derived external Euler seam supplies that trace, its internal interfaces telescope and its independently controlled upper and lower tails disappear; the reservoir can then be the nonnegative term in a passivity proof.

This route uses the special features motivating EEP—bilateral inflation/deflation, chirality, local incidence, global completion, and theta-scale reciprocity—while preserving a clear non-circular verification boundary.
