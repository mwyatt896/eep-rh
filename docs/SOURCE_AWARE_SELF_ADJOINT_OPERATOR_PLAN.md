# Source-aware self-adjoint Hat/CAP operator: corrected construction plan

## 1. Why the previous Cayley step did not finish the construction

Two different operators had been conflated.

1. The finite Hat/CAP source router defines a parameter-independent local
   action `G_sep`.  On the canonical bilateral theta current it satisfies the
   exact source-separated equation

   \[
   G_{\mathrm{sep}}u_\alpha=-\alpha u_\alpha.
   \]

2. The previously closed operator `G_CAP` is a derivative-plus-companion
   realization on a positive continuous CAP Hilbert carrier.  It is
   self-adjoint, but its local action is not `G_sep`.  At the central scale it
   retains the proved source residual

   \[
   -5iK(0)\ne0.
   \]

The Cayley transform correctly packages `G_CAP`, but a unitary package cannot
change the operator being packaged.  Therefore the repair is not to modify
the Cayley algebra or project the multichannel state to a scalar.  The repair
is to construct the closed operator whose primitive action is the already
proved source-aware action.

## 2. Guiding geometric picture

The old operator modeled motion along the logarithmic hierarchy but treated
the affine theta source as an exterior forcing term.  The finite Hat/CAP
router instead sends that source through an authenticated Hat-detail port.
The new Hilbert carrier must retain that port as part of the state.

In the fluid analogy, `G_CAP` describes the main channel while leaving a pump
inside the pipe.  `G_sep` accounts for the pump by routing its flow into a
side reservoir.  The correct conservative operator is the whole pipe-plus-
pump-plus-reservoir system, not the main channel with the pump discarded.

## 3. The carrier to construct

Let

\[
\mathcal H_{\mathrm{src}}
=
\mathcal H_{\mathrm{vis}}
\oplus
\mathcal H_{\mathrm{source}}
\oplus
\mathcal H_{\mathrm{res}}
\oplus
\mathcal H_{\chi}
\oplus
\mathcal H_{\mathrm{detail}}.
\]

Each summand remains a continuous logarithmic-scale profile.  The chiral
factor retains both lower and upper CAP channels.  The detail factor is not
an arbitrary auxiliary coordinate: it is the orthogonal complement of the
legal Hat-refinement range, constructed from the already proved refinement
isometry `W_n`, its adjoint coarsening `P_n`, and

\[
D_n=I-W_nP_n.
\]

The occurrence source map is normalized by its exact incidence energy so
that the source-to-detail embedding is an isometry.

## 4. The operator to construct

The operator is a first-order scale generator plus a bounded incidence
coupling:

\[
\mathcal G_{\mathrm{src}}
=
\mathcal D_{\log}
+
\mathcal B_{\mathrm{CAP}}.
\]

Here:

- `D_log` is the unbounded logarithmic derivative on every retained profile
  channel, with a common Sobolev/Fourier graph domain;
- `B_CAP` is a fixed, bounded, parameter-independent block operator derived
  from the authenticated source occurrence, the Hat scale-memory
  colligation, chirality, and the visible/detail projections;
- every off-diagonal incidence map appears together with its Hilbert adjoint;
  hence `B_CAP` is symmetric by construction.

Schematically,

\[
\mathcal B_{\mathrm{CAP}}
=
\begin{pmatrix}
A_{vv} & C_{vs}^{*} & C_{vr}^{*} & C_{v\chi}^{*} & C_{vd}^{*}\\
C_{vs} & A_{ss} & C_{sr}^{*} & C_{s\chi}^{*} & C_{sd}^{*}\\
C_{vr} & C_{sr} & A_{rr} & C_{r\chi}^{*} & C_{rd}^{*}\\
C_{v\chi} & C_{s\chi} & C_{r\chi} & A_{\chi\chi} & C_{\chi d}^{*}\\
C_{vd} & C_{sd} & C_{rd} & C_{\chi d} & A_{dd}
\end{pmatrix}.
\]

The entries are not chosen by solving the desired eigenvalue equation.  They
must be the existing Fold/refinement/source-detail maps and their adjoints.

## 5. Finite-depth intertwining theorem

For a smooth cutoff `rho_n` and the canonical finite source-aware theta
current `u_{alpha,n}`, define a full-carrier synthesis

\[
J_nu_{\alpha,n}\in\mathcal H_{\mathrm{src}}
\]

that retains the visible, source, reservoir, chirality, and normalized detail
coordinates.  The decisive finite theorem is

\[
\mathcal G_{\mathrm{src}}J_nu_{\alpha,n}
=
J_nG_{\mathrm{sep}}u_{\alpha,n}+b_{\alpha,n},
\]

where `b_{alpha,n}` is supported only in the two cutoff collars.  Since

\[
G_{\mathrm{sep}}u_{\alpha,n}=-\alpha u_{\alpha,n}
\]

away from those collars,

\[
\bigl(\mathcal G_{\mathrm{src}}+\alpha I\bigr)
J_nu_{\alpha,n}=b_{\alpha,n}.
\]

This identity must be proved by expanding the primitive CAP/Fold incidence
maps.  It is the first decisive acceptance test.  If it fails for the
authenticated block operator, the proposed source-aware realization does
not exist in this form.

Smooth cutoffs are required here.  Sharp interval indicators are valid in
`L^2` but generally do not lie in the first-order operator domain.

## 6. Green identity and self-adjoint completion

First prove on the compactly supported core

\[
\langle\mathcal G_{\mathrm{src}}x,y\rangle
=
\langle x,\mathcal G_{\mathrm{src}}y\rangle.
\]

The derivative boundary term vanishes on the core.  The source cross-term is
canceled by the authenticated detail/reservoir port, and all internal Hat
seams cancel in adjoint pairs.  Positivity is the ordinary direct-sum Hilbert
norm; no indefinite energy is converted into a positive square.

Then prove:

1. `D_log` is self-adjoint on the product Fourier/Sobolev domain;
2. `B_CAP` is bounded and self-adjoint;
3. `G_src = D_log + B_CAP` is closed and self-adjoint by the bounded
   self-adjoint perturbation theorem (or an equivalent resolvent proof).

Only after this theorem is proved should the Cayley unitary be defined:

\[
U_{\mathrm{src}}
=
(\mathcal G_{\mathrm{src}}+iI)
(\mathcal G_{\mathrm{src}}-iI)^{-1}.
\]

## 7. Completion of the canonical zero mode

Prove from theta decay and the smooth cutoff construction that

\[
J_nu_{\alpha,n}\longrightarrow\Psi_\alpha,
\qquad
b_{\alpha,n}\longrightarrow0.
\]

At `Xi_EEP(alpha)=0`, the lower and upper chiral outer seams agree, so the
limit is a single closed full-carrier state.  Nontriviality follows from the
already proved positivity `K(0)>0`.

Closedness then gives

\[
\Psi_\alpha\in\operatorname{Dom}(\mathcal G_{\mathrm{src}}),
\qquad
\mathcal G_{\mathrm{src}}\Psi_\alpha=-\alpha\Psi_\alpha.
\]

Self-adjointness implies `alpha` is real.  The existing centered-coordinate
and reflection bridge then gives `Re(s)=1/2`.

## 8. Non-circular acceptance conditions

The construction is acceptable only if all of the following hold.

1. The carrier, domain, and operator contain no `alpha`, Xi-zero predicate,
   critical-line condition, graph-admission predicate, or RH statement.
2. The source coordinate is retained and routed; it is not erased before the
   Green calculation.
3. Every coupling block is derived from an authenticated Hat/CAP incidence,
   refinement, Fold, chirality, or adjoint map.
4. The finite intertwining theorem is proved before assuming a Xi zero.
5. Xi-zero is used only to glue the two already-constructed chiral boundary
   traces.
6. Smooth-cutoff tail convergence is proved independently.
7. The final graph equation follows from closedness, not from a new admission
   assumption.

## 9. Formal implementation order

1. Package the normalized source-detail isometry.
2. Define the full source-aware continuous Hilbert carrier.
3. Define the common logarithmic derivative domain.
4. Build the bounded CAP coupling block from incidence maps and adjoints.
5. Prove the finite Green identity and block symmetry.
6. Define `G_src` and prove closedness/self-adjointness.
7. Replace sharp cutoffs with smooth operator-domain cutoffs.
8. Define the finite synthesis `J_n` and prove the intertwining-with-tail
   identity.
9. Prove state convergence, residual convergence, and nontriviality.
10. Derive graph admission at a native Xi zero.
11. Package the full-carrier Cayley transform.
12. Apply spectral reality and the existing reflection deduction.

The mathematical risk is concentrated in steps 4, 5, and 8.  The existing
files prove the needed source routing and lossless detail decomposition, but
they do not yet prove that those exact incidence blocks yield the required
source-aware symmetric differential action.  This is the theorem to test,
not something to assume.

