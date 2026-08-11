# The positive arithmetic–geometric CAP kernel

## Purpose

The remaining theorem is not another construction of the Euler current, its
outer Xi boundary, the CAP router, or the hierarchy completion.  Those
objects already exist.  It is the one identity that must make their
arithmetic weighting and their positive geometric energy belong to the same
current.

![Proof roadmap](figures/noncircular_positive_cap_kernel_plan.png)

## 1. What is already proved

For the canonical weighted Euler–Mellin current \(f_s\), let

\[
m_s=\eta^{\operatorname{Re}(s)-1/2}
\]

be the Hat hierarchy multiplier.  Lean already proves the signed scale
ledger

\[
\|f_s\|^2-\|m_sP f_s\|^2
=
\|f_s-Pf_s\|^2+
\underbrace{(1-m_s^2)\|\operatorname{read}(f_s)\|^2}_{\mathcal F_s}.
\]

It also proves, for the authenticated five-role by twenty-two-occurrence CAP
router \(U_{N,s,n}\), the positive occurrence decomposition

\[
\|U_{N,s,n}\|^2
=
\|P_{\mathrm{occ}}U_{N,s,n}\|^2
+
\|(I-P_{\mathrm{occ}})U_{N,s,n}\|^2.
\]

These are not yet the same identity.  The first contains the required
parameter multiplier but has a signed final term.  The second is genuinely
positive but its visible map is the geometry-only occurrence projection.

The exterior arithmetic seam is already identified with the finite
Euler/Xi boundary, the internal collars telescope, the centered-theta tails
vanish, and the finite readouts converge to the completed native Xi
boundary.

## 2. The object to construct

For each arithmetic cutoff \(N\), hierarchy level \(n\), and spectral
parameter \(s\), construct a local CAP differential

\[
D_{N,s,n}\colon \mathcal H_{N,n}^{\mathrm{Euler}}
\longrightarrow \mathcal K_{N,n}^{\mathrm{detail}}.
\]

It must be assembled only from:

1. authenticated Hat/CAP oriented incidence;
2. the five existing arithmetic source roles;
3. chirality and orientation reversal;
4. positive theta-cell masses on each scale annulus; and
5. the already proved Fold/refinement maps.

Concretely, the intended definition is a vector of local mismatches

\[
(D_{N,s,n}u)(e)
=
\sqrt{w_{N,s,n}(e)}
\bigl(u(t(e))-\chi(e)u(o(e))\bigr),
\]

where \(o(e)\) and \(t(e)\) are the oriented source and target cells,
\(\chi(e)\) is the authenticated chiral transport, and each
\(w_{N,s,n}(e)\ge 0\) is proved from an explicit theta heat-cell integral.
Prime, pole, and orientation signs must remain in the source/boundary
incidence; they may not be hidden inside a supposedly positive weight.

The differential must be defined before assuming that Xi vanishes and
without using \(\sqrt{\mathcal F_s}\), \(|1-m_s^2|\), division by Xi, or a
critical-line premise.

## 3. The finite theorem

The load-bearing theorem is the following identity for the canonical finite
Euler current \(u_{N,s,n}\):

\[
\boxed{
\mathcal F_{N,s,n}
=
\|D_{N,s,n}u_{N,s,n}\|^2
+\Delta_{N,s,n+1}-\Delta_{N,s,n}
+2\operatorname{Re}\langle q_{N,s,n},\Xi_N(s)\rangle
+\varepsilon_{N,s,n}.
}
\]

Here:

- \(\mathcal F_{N,s,n}\) is the existing parameter-weighted visible scale
  flux;
- \(\|D_{N,s,n}u_{N,s,n}\|^2\) is a genuine positive CAP detail energy;
- \(\Delta_{N,s,n+1}-\Delta_{N,s,n}\) is the oriented internal collar
  potential difference;
- \(q_{N,s,n}\) is an independently constructed boundary normal current;
- \(\Xi_N(s)\) is the existing finite Euler boundary readout; and
- \(\varepsilon_{N,s,n}\) is the already-controlled cutoff tail.

### Finite proof

Expand the squared norm:

\[
\|D_{N,s,n}u\|^2
=
\sum_e w_e
\|u(t(e))-\chi(e)u(o(e))\|^2.
\]

For every internal unoriented CAP edge, pair its two orientations.  The two
cross terms cancel by chirality and the authenticated incidence signs.
Group the remaining diagonal terms by the five arithmetic roles.  The Fold
product and its tangent rule supply the collar coefficient.  The paired
interior faces give the difference of adjacent collar potentials.  Only the
external source/collar faces remain; the existing arithmetic router must
identify their pairing with the finite Xi boundary term.  This is a finite
symbolic calculation over the authenticated occurrence and role indices.

The proof succeeds only if this expansion produces the existing coefficient
\(1-m_s^2\) exactly.  If it produces a different coefficient or an
indefinite uncancelled term, the proposed kernel fails.

## 4. Telescoping and completion

Sum the finite identity over hierarchy annuli.  Oppositely oriented internal
collars cancel:

\[
\sum_{n=-L}^{L}
(\Delta_{n+1}-\Delta_n)
=
\Delta_{L+1}-\Delta_{-L}.
\]

Use the already proved theta-tail limits to send \(L\to\infty\), and the
existing finite-Euler convergence to send \(N\to\infty\).  The endpoint
potentials and \(\varepsilon_{N,s,n}\) vanish, while the exterior readout
converges to \(\Xi(s)\).  This gives

\[
\mathcal F_s
=
\mathcal E_s
+2\operatorname{Re}\langle q_s,\Xi(s)\rangle,
\qquad
\mathcal E_s\ge0.
\]

No sign has been asserted for \(\mathcal F_s\) away from a zero.  A negative
off-line flux is allowed there because the exterior boundary feed-through is
still present.

## 5. Zero closure, reflection, and RH reduction

At a completed Xi zero the exterior port closes:

\[
\Xi(s)=0
\quad\Longrightarrow\quad
\mathcal F_s=\mathcal E_s\ge0.
\]

The canonical Mellin readout is already proved nonzero at a native Xi zero,
so

\[
(1-m_s^2)\|a_s\|^2\ge0
\quad\Longrightarrow\quad
m_s\le1
\quad\Longrightarrow\quad
\operatorname{Re}(s)\le\frac12.
\]

Apply the already proved Xi reflection law to the reflected zero.  The same
forward inequality then gives

\[
1-\operatorname{Re}(s)\le\frac12,
\]

hence \(\operatorname{Re}(s)\ge1/2\).  Therefore

\[
\operatorname{Re}(s)=\frac12.
\]

The existing native-to-classical comparison then yields Mathlib's exact
`RiemannHypothesis` proposition.

## 6. Lean construction order

1. Define `ArithmeticCAPPositiveEdge` with authenticated endpoints,
   orientation, chirality, role, and theta-cell weight.
2. Define `arithmeticCAPDifferential` as the vector of weighted local
   mismatches.
3. Prove every edge weight is nonnegative directly from the theta-cell
   integral.
4. Prove the local norm expansion and orientation-pair cancellation.
5. Prove the five-role coefficient table equals the existing Fold/collar
   coefficient.
6. Package the surviving exterior terms as the existing finite Xi boundary
   and cutoff error.
7. Prove the boxed finite positive Green identity.
8. Telescope over levels using the existing collar theorem.
9. Reuse the existing analytic completion and tail limits.
10. Specialize at a native Xi zero, derive forward passivity, reflect, and
    invoke the existing RH reduction.

## 7. Acceptance tests

The construction is non-circular only if all of the following hold:

- the differential and weights are defined before any zero hypothesis;
- weight positivity is proved locally and does not use the sign of
  \(1-m_s^2\);
- no detail is defined as the square root of the desired scale defect;
- no step divides by Xi or assumes a nonempty admitted fibre;
- the finite identity is proved by expansion over primitive CAP cells;
- the zero hypothesis is used only to remove the exterior boundary term;
- the final RH theorem has no mode-selection, passivity, critical-line,
  weighted-completion, symmetry, or spectral-convergence hypothesis.

This is the exact construction to attempt.  It is also a falsifiable plan:
the first failed coefficient or uncancelled indefinite role term identifies
the precise obstruction rather than being absorbed into a new assumption.
