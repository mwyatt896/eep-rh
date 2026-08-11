# The canonical Euler--theta occurrence intertwiner

## Purpose

The current formalization contains both sides of the intended comparison:

1. a finite, authenticated Hat/CAP Euler source with ten role-labelled
   occurrences and an exact positive occurrence-detail energy; and
2. the canonical weighted theta--Mellin state, its paired Hat mode, its finite
   visible/boundary split, and its convergent completion.

Placing these objects in one typed record proves that they refer to the same
spectral parameter.  It does not prove that local Hat incidence transports
the first object into the second.  The required repair is one incidence-built
current whose cells already carry the theta scale profile.

![From shared carrier to intrinsic intertwiner](assets/eep-intrinsic-intertwiner-exact-repair-v1.png)

## What is already proved

- The canonical finite Euler role values and source-addressed ten-occurrence
  Hat seed exist.
- Occurrence coarsening has an exact orthogonal visible/detail decomposition.
- The resulting PF detail has a genuine nonnegative squared norm.
- The weighted paired theta state exists in the completed `L²` carrier.
- `weightedMellinHatSynthesis` sends that state exactly to
  `pairedMellinHatMode`.
- Every finite paired Mellin mode splits exactly into visible and boundary
  pieces, and the boundary tails converge in the proved analytic range.
- The proposed finite Green--Mellin identification is exactly residual zero.
- A generic state-independent occurrence identification is impossible away
  from the center line.

The current candidate is assembled as

\[
  \mathsf{primitiveUnweightedOccurrence}
    (\mathsf{spectralForwardHierarchyTransfer}(s,\psi))
  +D^{\mathrm{source}}_{s,n}.
\]

Its coarsening equals the weighted Mellin transfer because that transfer was
inserted as the first summand.  This is a valid diagnostic carrier, but it is
not the missing local intertwining theorem.

## The new atomic object

For every authenticated occurrence `o` at hierarchy level `n`, construct a
theta-profile source cell

\[
  \Theta_{s,n,o}(t)
  =c_{n,o}(t)\,e_o,
\]

where:

- `o` fixes the primitive Hat/CAP address, arithmetic role, orientation, and
  chirality;
- `e_o` is the authenticated occurrence basis vector;
- `c_{n,o}` is derived from the intrinsic prime, Archimedean, pole, collar,
  or boundary source formula at logarithmic scale `t`;
- no zero, critical-line statement, desired energy defect, or arbitrary
  reservoir enters the definition.

The finite current is

\[
  \Theta_{s,n}=\sum_o \Theta_{s,n,o}.
\]

In Lean, the intended carrier is an occurrence Hilbert space whose coefficient
space is the existing weighted theta `L²` space, rather than an occurrence
space of scalar phase values.

## The fixed incidence operator

Define a parameter-independent coarsening operator

\[
  Q_n:\mathcal H^{\mathrm{occ}}_{n+1}
      \longrightarrow \mathcal H^{\mathrm{parent}}_n
\]

from only:

- authenticated child-to-parent CAP incidence;
- Fold orientation and chirality signs;
- the normalized logarithmic-scale translation associated with one Hat
  inflation step; and
- the already proved PF/conditional-expectation normalization.

The spectral parameter belongs to the canonical vector
`Theta_(s,n)`, not to `Q_n`.  This is the same distinction as a fixed
translation operator having a family of exponential generalized modes.

The first finite theorem must be proved occurrence by occurrence:

\[
  Q_n\Theta_{s,n+1}
  =m_s\,J_n\Psi_{s,n}+E_{s,n+1}-J_nE_{s,n},
  \qquad
  m_s=\eta^{\operatorname{Re}(s)-1/2}.
\]

Here `J_n` is the authenticated parent inclusion and `E_(s,n)` is the
explicit finite collar/boundary term already supplied by the theta cutoff.
The equation is a source decomposition plus a change-of-scale identity; it
must not be defined by the desired conclusion.

Equivalent Lean-facing obligations are:

1. `thetaOccurrenceCurrent` is defined from primitive source cells;
2. `thetaOccurrenceCurrent_sourceReadout` recovers the existing finite Euler
   source values;
3. `thetaOccurrenceCurrent_mellinReadout` recovers the existing finite visible
   Mellin mode;
4. `thetaOccurrenceCoarsening_commutes` proves the displayed one-step law.

## The finite Green identity

Let

\[
  D_{s,n}=(I-J_nQ_n)\Theta_{s,n+1}.
\]

Because `Q_n` is the authenticated orthogonal coarsening and `J_n` its
isometric inclusion, prove the Pythagorean identity

\[
  \|\Theta_{s,n+1}\|^2
  =\|Q_n\Theta_{s,n+1}\|^2+\|D_{s,n}\|^2.
\]

Substituting the occurrence-level intertwining law and simplifying the
explicit collar term must give

\[
  \boxed{
  \|D_{s,n}\|^2
  =(1-m_s^2)\|\Psi_{s,n}\|^2+B_{s,n+1}-B_{s,n}.}
\]

This is the decisive local theorem.  It is acceptable only if derived before
assuming a Xi zero and without using an RH-equivalent admission predicate.

## Telescoping and completion

Sum the finite Green identity through depth `N`.  Internal collar terms cancel:

\[
  \sum_{n<N}\|D_{s,n}\|^2
  =(1-m_s^2)\sum_{n<N}\|\Psi_{s,n}\|^2
   +B_{s,N}-B_{s,0}.
\]

Use the already proved hierarchy coherence and analytic tail estimates to
pass to the completed Euler current.  At a completed Xi zero, the exterior
Euler boundary closes and the remaining tail must vanish by the independently
proved cutoff estimate.  This yields

\[
  (1-m_s^2)\|\Psi_s\|^2\ge0.
\]

The already proved nonvanishing of the paired Mellin Hat mode at a native Xi
zero then gives `m_s <= 1`, hence

\[
  \operatorname{Re}(s)\le\tfrac12.
\]

Critical reflection gives the reverse inequality, and therefore

\[
  \operatorname{Re}(s)=\tfrac12.
\]

## Why this is different from earlier work

Earlier work separately proved:

- the source-cell occurrence variance;
- the weighted Mellin multiplier;
- the analytic synthesis;
- the finite boundary split; and
- the conditional implication from their equality.

The new theorem must prove that one primitive, profile-valued incidence
current produces all of them.  The difference is therefore not another norm,
carrier, normalization, or limit.  It is the missing local commuting square:

\[
\begin{array}{ccc}
\text{enriched child source cells} & \xrightarrow{\text{legal CAP Fold}}
  & \text{enriched parent source cell}\\
\downarrow\text{Mellin readout} && \downarrow\text{Mellin readout}\\
\text{child theta profile} & \xrightarrow{\text{scale transport}}
  & m_s\,\text{parent theta profile}.
\end{array}
\]

## Non-circular acceptance tests

The construction passes only if:

1. `Q_n` and every local source-cell rule are defined before mentioning Xi
   zeros;
2. the one-step identity is proved for each authenticated occurrence, not
   postulated for the completed state;
3. `m_s` emerges from the fixed scale translation acting on the canonical
   theta profile;
4. the detail term is the norm of an explicitly constructed orthogonal
   current;
5. all finite collar terms are explicit and telescope algebraically;
6. analytic tail convergence is invoked only after the finite theorem;
7. no `ForwardAdmission`, weighted-completion, critical-line, or RH premise
   appears in the final theorem's dependencies.

If the local commuting identity fails for the canonical source formula, this
route stops: common packaging alone cannot repair it.  If it succeeds, the
remaining telescoping, completion, nonvanishing, and reflection steps already
have formal infrastructure in the project.

## Execution result

The proposed enriched carrier was already present in the formal project:

- `ThetaProfileOccurrenceHilbert` stores a complete continuous theta/CAP
  coefficient profile at every authenticated Hat occurrence;
- `thetaProfileOccurrenceW` is the parameter-independent isometric
  refinement;
- `thetaProfileOccurrenceP` is its adjoint coarsening;
- `thetaKernelSourceCutoffProfile` is the actual centered-theta source at a
  finite logarithmic cutoff; and
- `canonicalThetaSourceSystemNodeOutput` routes that source through the fixed
  positive scale-memory colligation.

The decisive local test has therefore been carried out on the intended
objects, rather than on a scalar surrogate.  Lean proves

\[
 Q_0\bigl(\mathsf{canonicalThetaSourceOutput}(R,p)\bigr)=p.
\]

The canonical theta source enters the orthogonal Hat-detail channel; it does
not modify the coarsened parent profile.  Consequently, for every nonzero
parent `p`,

\[
 Q_0\bigl(\mathsf{canonicalThetaSourceOutput}(R,p)\bigr)
   =m_s p
 \quad\Longleftrightarrow\quad
 \operatorname{Re}(s)=\tfrac12.
\]

Lean also proves the stronger full-occurrence no-go: off the center line, the
visible source-routed output cannot equal `m_s` times the coherently refined
parent.

This settles the intended proof's first finite gate negatively.  The profile
carrier, source formula, source readout, isometric refinement, orthogonal
detail, and positive lossless node are all genuine.  What fails is the claimed
emergence of the Mellin multiplier from this primitive coarsening law.  The
multiplier identity is already equivalent to centeredness on a nonzero
parent.  Telescoping and completion are therefore deliberately not applied to
it.

Primary formal module:

- `EEPRH/AnalyticEEP/NativeEEPCanonicalEulerThetaOccurrenceIntertwinerAudit.lean`

Focused audit:

- `EEPRH/Tests/NativeEEPCanonicalEulerThetaOccurrenceIntertwinerAudit.lean`
