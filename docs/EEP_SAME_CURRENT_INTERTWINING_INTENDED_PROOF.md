# The missing same-current intertwining theorem

![Same-current intertwining roadmap](figures/eep-same-current-intertwining-proof-plan.png)

## 1. Exact status

The project now has all four mathematical objects needed for the proposed
positive passivity argument, but the two sides are not yet connected by one
incidence-derived commuting theorem.

Already proved:

1. the authenticated Euler--theta--CAP router
   \(\Psi_{N,n}(s)\) on the genuine five-role by twenty-two-occurrence
   carrier;
2. its positive conditional-expectation split
   \[
   \|\Psi_{N,n}(s)\|^2
   =\|P\Psi_{N,n}(s)\|^2+\|D\Psi_{N,n}(s)\|^2;
   \]
3. the parameter-weighted Mellin transfer
   \[
   T_s=\eta^{\operatorname{Re}(s)-1/2}U;
   \]
4. the analytic identification of the completed exterior seam with
   \(\Xi_{\mathrm{EEP}}(s)\).

What is not yet proved is that the input and visible parts of the *actual
router current* are the finite CAP realizations of \(\psi_s\) and
\(T_s\psi_s\).  This is the same-current intertwining theorem.

## 2. Why this sounds as though it was already done

Earlier files prove three closely related statements.

- `primitive_crossCarrier_factorization` proves the geometry-only identity
  \(P_nW_nJ_n=U\).  It gives the unitary Hat scale shift, without the Mellin
  multiplier.
- The source- and role-separated occurrence candidates have visible part
  \(T_s\psi\), but insert that desired visible part into the candidate by
  construction.  They therefore do not identify the visible part of the
  independently constructed theta router.
- `authenticatedThetaCAPRouter_positiveLedger` proves positivity for the
  actual router, but its visible term remains an
  `AuthenticatedEulerParentHilbert` state; it is not yet identified with
  the `SpectralHatHilbert` state \(T_s\psi_s\).

Thus the ingredients and even the desired formulas are familiar.  The
missing result is the naturality square connecting them without defining
one side from the other.

## 3. The correct finite statement

Construct two geometry-derived isometries

\[
J^{\mathrm{in}}_{N,n},J^{\mathrm{out}}_{N,n}:
\mathcal H_{\mathrm{Mellin}}\longrightarrow
\mathcal H_{\mathrm{CAP,parent}}
\]

and a fixed arithmetic readout

\[
R_{N,n}:\mathcal H_{\mathrm{CAP,parent}}longrightarrow
\mathcal H_{\mathrm{Mellin}}.
\]

Their coefficients must be obtained only from:

- the five authenticated Euler roles;
- the twenty-two CAP occurrences;
- occurrence probabilities and orientation signs;
- chirality/conjugation;
- the Fold tangent and its product rule; and
- the theta annulus and hierarchy scale laws.

They may not depend on a zero of \(\Xi\), a half-plane inequality, a desired
norm deficit, or a square root of such a deficit.

The incoming theorem is

\[
\boxed{
\Psi_{N,n}(s)=J^{\mathrm{in}}_{N,n}\psi_{N,n}(s)
              +E^{\mathrm{in}}_{N,n}(s),
}
\tag{I1}
\]

where the error consists only of explicitly authenticated cutoff and collar
seams.  The outgoing theorem is

\[
\boxed{
P\Psi_{N,n}(s)=
J^{\mathrm{out}}_{N,n}\bigl(T_s\psi_{N,n}(s)\bigr)
 +E^{\mathrm{out}}_{N,n}(s).
}
\tag{I2}

Equivalently, after applying the arithmetic readout,

\[
\boxed{
R_{N,n}\bigl(P\Psi_{N,n}(s)\bigr)
=T_s\psi_{N,n}(s)+
  \Phi_{N,n+1}(s)-\Phi_{N,n}(s)+\varepsilon_N(s).
}
\tag{I3}

The point of the seam terms is essential.  A naked equality with the
parameter-weighted transfer for every nonzero state would contradict the
proved theorem that primitive lossless scale transport equals \(T_s\) only
on the center line.  The authenticated boundary and collar terms are what
allow an all-parameter finite identity without assuming RH.

## 4. Constructing the readout from primitive incidence

For a parent state \(x=(x_p,x_a,x_o,x_c,x_b)\), define the readout by the
oriented Fold boundary row

\[
R_{N,n}(x)=
\sum_{r\in\{p,a,o,c,b\}}
\epsilon_r A_{r,N,n}x_r.
\tag{R}
\]

Here the signs \(\epsilon_r\) and maps \(A_{r,N,n}\) are not new free
parameters.  They are extracted from the existing authenticated
source/collar/boundary incidence matrix, with the square-root occurrence
weights used by the positive conditional expectation.  The proposed Lean
construction should therefore be a continuous linear map assembled from
finite sums over `EulerCAPCellKind` and `CAPOccurrence`.

The proof obligations are:

1. `R Jout = id` on the canonical routed subspace;
2. `Jout` and `Jin` preserve the relevant positive norm;
3. `R` commutes with chirality and the two-channel Hat scale shift;
4. the Fold tangent converts the three source roles into the collar and
   exterior boundary coordinates; and
5. the hierarchy law
   \(h_{n+1}(s)=\eta^{\operatorname{Re}(s)-1/2}h_n(s)\)
   supplies the Mellin multiplier rather than inserting it into the
   readout definition.

## 5. The one-cell coefficient proof

Unfold the actual router at one occurrence.  Its three primitive inputs are
the coarse prime, reflected-fine Archimedean, and neutral pole channels.
Use the following existing identities:

1. theta annulus closure;
2. the multiplicative Fold tangent product rule;
3. the collar identity forced by the Fold;
4. the exterior boundary identity;
5. `mellinHierarchyMagnitude_succ`; and
6. opposite-orientation and chiral-pair cancellation.

The required local result is

\[
R(P\Psi_{N,n+1})-T_sR(P\Psi_{N,n})
=\partial_{\mathrm{collar}}\Phi_{N,n}
 +\partial_{\mathrm{cutoff}}\varepsilon_N.
\tag{L}

This is a finite symbolic identity over the authenticated incidence
coefficients.  It should reduce to finite sums, ring identities, and the
existing Fold/annulus lemmas.  No large frontier enumeration is required.

## 6. Turning the local theorem into the positive Green ledger

Insert (I1)--(I2) into the already-proved router Pythagorean identity.  Since
the two embeddings are isometric, the finite result becomes

\[
\begin{aligned}
\|\psi_{N,n}(s)\|^2-
\|T_s\psi_{N,n}(s)\|^2
={}&\|D\Psi_{N,n}(s)\|^2\\
&+2\operatorname{Re}\langle q_{N,n}(s),B_{N,n}(s)\rangle\\
&+\Phi_{N,n+1}(s)-\Phi_{N,n}(s)
+\varepsilon_N(s).
\end{aligned}
\tag{G1}
\]

The positive detail is the actual orthogonal occurrence detail.  It is not
manufactured from the left side.

## 7. Telescoping and completion

Sum (G1) across hierarchy levels.  Adjacent collar potentials have opposite
orientations and telescope.  Then use the already-proved analytic facts:

- both theta tails vanish;
- finite Mellin modes converge;
- the normalized theta transform is the completed Euler function; and
- the surviving exterior CAP seam is \(\Xi_{\mathrm{EEP}}(s)\).

The global theorem is

\[
\boxed{
\|\psi_s\|^2-\|T_s\psi_s\|^2
=\|D_s\|^2+
2\operatorname{Re}\langle q_s,
  \operatorname{trace}(\Xi_{\mathrm{EEP}}(s))\rangle.
}
\tag{G2}
\]

At a zero, the exterior term vanishes, leaving

\[
\|T_s\psi_s\|^2+\|D_s\|^2=\|\psi_s\|^2.
\]

The existing nonvanishing theorem for \(\psi_s\) and the scale norm law then
give \(\operatorname{Re}(s)\leq1/2\).  Reflection gives the opposite
inequality and hence \(\operatorname{Re}(s)=1/2\).

## 8. Non-circular acceptance tests

The construction passes only if all of the following hold.

1. The router, readout, and embeddings are defined before a zero is assumed.
2. Their definitions contain no `NativeXiMellinModeSelection`, forward
   admission, passivity, centeredness, or RH premise.
3. No detail is defined using `sqrt (inputEnergy - outputEnergy)`.
4. The finite intertwining theorem is proved by unfolding authenticated
   incidence coefficients.
5. On a strict-right nonzero control state, the all-parameter formula retains
   a nonzero boundary or seam term; it must not falsely claim contraction.
6. Only after imposing the independently constructed Xi-zero boundary may
   the exterior term vanish.
7. The final axiom audit contains only Lean's standard foundational axioms.

## 9. Proposed Lean sequence

1. `NativeEulerCAPMellinIncidenceReadout.lean`
   - define `routerParentEmbedding`, `routerParentReadout`, and prove their
     adjoint/isometry laws;
2. `NativeEulerCAPSameCurrentIntertwining.lean`
   - prove the one-occurrence and one-cell identity (L);
3. `NativeEulerCAPSameCurrentGreenTelescoping.lean`
   - sum the local identities and cancel internal collars;
4. `NativeEulerCAPSameCurrentGreenCompletion.lean`
   - pass to the analytic and hierarchy limits and prove (G2);
5. `NativeEulerCAPSameCurrentGreenReduction.lean`
   - derive mode selection, reflection, and the existing conditional RH
     conclusion; and
6. matching audit files that print the axioms of every load-bearing theorem.

The decisive theorem is not merely that an appropriate current exists.  It
is that the independently constructed authenticated router, when read by
the incidence-derived arithmetic map, obeys the Mellin scale law with only
the already-authenticated collar and Xi boundary terms.
