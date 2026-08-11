# Audited multiport CAP Weyl determinant test

## Corrected review and execution plan

**Status:** paused pending the prior-route audit; if resumed, it is only a
finite diagnostic and is not asserted to be a completed construction or a
guaranteed RH proof.

See `EEP_RH_PRIOR_ROUTE_CROSSWALK.md`.  The source-aware block/Schur/Weyl
architecture was already proposed in several earlier forms, and its scalar
specialization was implemented through the theta-realization boundary.  The
only potentially new composition is to extract the matrix coupling from the
later source-addressed conditional-Fold covariance two-cell.  That branch has
itself already been followed to an Euler--Mellin energy-identification gate.
Consequently this plan must not be described as a new conceptual route.

**Audit correction:** the role-labelled carrier, ten authenticated Hat
occurrences, reversible Fold memory, cross-role Green forms, and several
self-adjoint/energy-preserving colligations already exist.  They must be
reused rather than rebuilt.  The genuinely unproved step is whether a fixed
matrix Weyl response extracted from those objects has a determinant equal to
the native theta counterterm, up to a separately proved nonvanishing factor.

The previous version incorrectly presented most of this supporting machinery
as waves M1--M4 of a new construction.  This version begins with the finite
determinant audit.

## 1. Confidence assessment

There are two different confidence questions.

| Question | Assessment |
|---|---|
| Is this the correct next *test* of the multichannel idea? | High, about 85--90%. It is finite, symbolic, falsifiable, and preserves the complete role/channel state. |
| Will the currently authenticated incidence data already satisfy the required theta determinant identity? | Low to moderate, about 20--35%. Earlier finite obstruction theorems show that several natural colligations close exactly when centered, rather than forcing centeredness independently. |
| Could a genuinely authenticated extra boundary coordinate revealed by the residual make the route work? | Plausible but unknown. This must be decided by the residual; it should not be assumed in advance. |

The multichannel approach fixes the earlier **information-loss problem**:
one scalar Weyl function cannot retain all arithmetic roles, phase,
chirality, occurrence detail, and hierarchy memory.  It does **not** by
itself fix the **arithmetic--scale identification problem**.  A larger matrix
only helps if its off-diagonal coefficients are forced by independently
authenticated Hat/CAP incidence.

## 2. What is already proved and must be reused

| Existing object | Status | Reusable source |
|---|---|---|
| Five native Euler roles: prime, Archimedean, pole, collar, boundary | Complete | `NativeEEPRoleLabelledHyperseam.lean` |
| Chirality-indexed typed ports and legal Fold atoms | Complete | `NativeEEPRoleLabelledHyperseam.lean`; `HatChirality.lean` |
| Ten authenticated stationary-Hat child occurrences | Complete | `NativeEulerCAPRoleSeparatedOccurrenceCandidate.lean` |
| Exact `5 x 2 = 10` role/channel address dictionary | Complete | `NativeEulerCAPRoleSeparatedOccurrenceCandidate.lean`; `NativeEEPSourceAddressedConditionalFold.lean` |
| Authenticated role occurrences, coarsening, and refinement | Complete | `NativeEulerCAPAuthenticatedRoleOccurrenceRouting.lean`; `NativeEulerCAPFiniteColligation.lean` |
| Reversible five-role Fold with collar/boundary memory | Complete | `NativeEulerAPReversibleRoleScaleTransfer.lean` |
| Positive visible/detail and scale-memory colligations | Complete | `NativeEulerCAPScaleMemoryColligation.lean`; `NativeProfileFaithfulHatThetaScaleMemoryColligation.lean` |
| Cross-role boundary traces and Green forms | Complete | `NativeContinuousThetaCrossRoleBoundaryPort.lean` |
| Oriented/Krein common-colligation audit | Complete diagnostic | `NativeEulerCAPOrientedCommonColligationExecution.lean` |
| Finite cotangent/Weil energy-preserving operators | Complete | `NativeEulerAPFiniteCotangentWeilRealization.lean` |
| Infinite prime-log operator and self-adjoint perturbation framework | Complete | `NativeEulerAPInfinitePrimeLogOperator.lean`; `NativeEulerAPBoundedSelfAdjointPerturbation.lean` |
| Scalar fixed-source Weyl/Herglotz realization | Complete diagnostic | `NativeEulerAPFixedSourceWeylResponse.lean`; `NativeEulerAPInfiniteFixedSourceWeylResponse.lean` |
| Native theta counterterm and its zero equivalence with native Xi | Complete | `NativeEulerAPThetaRelativeDeterminantCompletion.lean`; `NativeEulerAPThetaCountertermSpectralBoundary.lean` |
| Reflection-to-RH deduction, conditional on the missing realization | Complete consequence | `NativeEulerAPFixedSourceThetaRealizationBoundary.lean` |

### Important indexing distinction

The existing `Fin 5 x Fin 2` carrier is role by
**reciprocal/boundary channel**.  Chirality is also already an authenticated
type index, but the two notions must not be silently identified.  The finite
audit must determine whether the matrix port is:

1. the existing ten role/channel coordinates;
2. ten role/chirality coordinates; or
3. a controlled product retaining both indices.

The choice must be induced by the existing typed maps.  It cannot be made by
choosing whichever indexing makes the desired determinant work.

## 3. Prior results that constrain the new test

The following are not implementation gaps; they are proved warnings.

1. The ten-role occurrence carrier has an exact primitive energy law, but
   identifying that energy with the weighted Mellin defect remains a separate
   equality.  At a closed nonzero state, that equality already implies the
   forward critical half-plane bound.
2. The authenticated oriented common colligation closes its independent
   scale collar exactly at centeredness.  Its legality does not independently
   force closure.
3. The simplest positive chiral-swap domain can reject the canonical theta
   state even when the scalar Xi seam closes.
4. Existing determinant products built from positive local scale blocks are
   not the completed Xi function.

Therefore a matrix made only by repackaging one of these constructions is
not a new route.  Its determinant must first be calculated and compared.

## 3A. The earlier six-versus-five coordinate obstruction

An earlier audit found exactly the coordinate issue which must precede the
matrix construction.  Three different finite carriers occur in the current
formalization:

\[
\underbrace{\mathbb C^{10}}_{\text{five roles x two reciprocal channels}}
\longrightarrow
\underbrace{\mathbb C^{6}}_{\substack{\text{parent, gamma, coarse, detail,}\\
\text{ordering, boundary}}}
\longrightarrow
\underbrace{\mathbb C^{5}}_{\text{rank-four Hat }H^1\text{ plus Xi seam}}.
\]

The following facts are already proved.

1. Every vector in the six-port endpoint carrier embeds in a coherent
   primitive-legal ten-root CAP current.
2. No complex-linear five-coordinate observation is injective on the entire
   six-port carrier.  The project contains an explicit nonzero detail eddy
   invisible to the scalar exterior seam.
3. Therefore no nonzero universal linear balance cutting the primitive
   six-port carrier down to five dimensions follows from the presently
   admitted CAP occurrence/refinement rules alone.
4. The canonical differentiated Euler Fold endpoints form a proper
   **three-dimensional** subspace of the six-port carrier: three primitive
   source variations determine collar, boundary, and exterior flux through
   the two Fold chain rules and orientation.
5. The four Hat-cohomology coordinates plus exterior seam do separate that
   canonical three-dimensional sector.
6. The exterior scalar Xi seam alone still does not separate the canonical
   sector; there are nonzero Fold-legal canonical endpoints with zero scalar
   seam.

The matrix plan must therefore choose and prove one of two architectures.

### Full-endpoint architecture

The external Weyl port retains all six endpoint coordinates (and any
additional authenticated root/chirality coordinates).  The response must not
factor through only the five old observations.  Its restriction to the
six-port endpoint image must be proved injective off the real axis.

### Canonical-sector architecture

The Weyl port is restricted to the three primitive Euler variations, and the
six endpoint coordinates are synthesized by the already-proved Fold tangent.
One must then prove that the finite theta/Euler current and its completed
limit genuinely inhabit this canonical sector.  This restriction cannot be
declared merely to remove the hidden kernel.

The first finite audit should implement both as equivalent views when the
canonical-sector membership theorem is available.  If that membership does
not commute with the theta source and refinement maps, the full six-port
architecture is mandatory.

## 4. The sole new finite target

Reuse the existing finite internal carrier and expose its authenticated
external coordinates as a finite-dimensional port `P`.  Extract, rather than
freely choose,

\[
A_{0,F,n},\qquad
\Gamma_{F,n}:P\to H_{F,n},\qquad
D_{F,n}:P\to P,
\]

where every nonzero coefficient has a named source in a primitive Hat/CAP
constructor, occurrence, Fold signature, chirality/orientation map, or
reversible memory map.

The block operator is

\[
\mathcal A_{F,n}
=
\begin{pmatrix}
A_{0,F,n} & \Gamma_{F,n}\\
\Gamma_{F,n}^{*} & D_{F,n}
\end{pmatrix}.
\]

For nonreal `z`, its finite Weyl response is

\[
W_{F,n}(z)
=
D_{F,n}-zI
-\Gamma_{F,n}^{*}(A_{0,F,n}-zI)^{-1}\Gamma_{F,n}.
\]

Self-adjointness and the matrix Herglotz identity should then be derived from
the already proved finite Green machinery.  These are consistency checks,
not the decisive theorem.

The decisive identity is

\[
\boxed{
\det W_{F,n}(\alpha(s))
=U_{F,n}(s)\,C_{\theta,F,n}(s),
\qquad U_{F,n}(s)\ne0.
}
\]

It must be proved by finite block elimination and coefficient comparison.  It
may not use a Xi-zero premise, critical-line premise, admission predicate,
desired energy defect, or matrix coefficients chosen after inspecting `s`.

## 5. Corrected execution sequence

### A-1 -- Coordinate census and kernel audit

Before constructing a Weyl matrix, reuse the existing maps among:

1. the ten primitive role/channel root coordinates;
2. the six complete endpoint-defect coordinates;
3. the three primitive canonical Euler variations; and
4. the five Hat-cohomology-plus-seam observations.

Prove one commuting diagram recording which coordinates are retained by the
candidate port.  Re-run the explicit hidden-detail vector through that
diagram.

**Mandatory rejection rule:** if the proposed matrix response factors
through the five-coordinate observation on the full six-port carrier, reject
it before calculating a determinant.  The existing dimension theorem already
proves that such a response has a nontrivial hidden kernel.

**Exit condition:** either all six endpoint coordinates remain visible, or
canonical three-sector membership is independently proved and preserved by
theta routing and refinement.

### A0 -- Dependency extraction, not reconstruction

Create adapters exposing the existing role/channel/chirality carriers in one
finite basis.  Prove that the adapters are equivalences or isometries.  No new
mathematics should be introduced here.

**Exit condition:** every coordinate is traced to an existing authenticated
object, and the channel/chirality distinction is explicit.

### A1 -- Extract the existing finite block matrices

Define `A0`, `Gamma`, and `D` from the existing maps.  Produce a coefficient
provenance table:

\[
(i,j)\longmapsto
\text{the exact Hat/CAP theorem or constructor producing the coefficient}.
\]

**Exit condition:** parameter independence and Hermitian symmetry compile.

### A2 -- Calculate the Weyl determinant immediately

Compute the finite Schur response and determinant before performing any new
completion work.  Expand the residual

\[
R_{F,n}(s)
=
\det W_{F,n}(\alpha(s))
-U_{F,n}(s)C_{\theta,F,n}(s)
\]

by arithmetic role, channel/chirality, occurrence, and hierarchy depth.

`U` may only remove an independently proved nonvanishing normalization.  It
may not be selected to divide away the residual.

### A3 -- Mandatory stop/go decision

There are only three acceptable outcomes.

1. **Exact pass.** `R = 0` and `U != 0` are proved.  Proceed to refinement and
   completion.
2. **Authenticated missing coordinate.** The residual is exactly the trace of
   a named, already authenticated boundary/occurrence coordinate omitted by
   the first adapter.  Enlarge the port minimally and repeat A1--A2.
3. **Unauthenticated mismatch.** Eliminating the residual would require a new
   coefficient justified only by the desired theta/Xi identity.  Stop and
   record that the present Hat/CAP incidence does not realize the determinant.

No fourth outcome is allowed.  In particular, the determinant identity must
not be promoted to a field, axiom, legality clause, or admission hypothesis.

### A4 -- Completion only after an exact finite pass

Reuse the existing refinement, theta-tail, prime-log, and resolvent machinery
to prove:

1. covariance of the extracted block operator;
2. cancellation of internal seams;
3. strong or norm-resolvent convergence;
4. locally uniform convergence of the finite Weyl response;
5. convergence and nonvanishing of `U`; and
6. convergence of the finite theta counterterm.

The target is

\[
\det W(\alpha(s))=U(s)C_\theta(s),
\qquad U(s)\ne0.
\]

### A5 -- Existing spectral consequence

Only after A4, combine:

\[
C_\theta(s)=0
\iff
\Xi_{\mathrm{EEP}}(s)=0,
\]

the nonreal kernel exclusion for the self-adjoint Weyl response, reflection,
and the existing comparison with Mathlib's `RiemannHypothesis`.

## 6. Lean deliverables

The implementation should be small until the stop/go gate passes.

1. `NativeEulerAPEndpointCoordinateCensus.lean`
   - imports the existing ten-root, six-endpoint, three-source, and
     five-observation maps;
   - proves the commuting diagram;
   - proves the selected port has no hidden-detail kernel on its declared
     domain.
2. `NativeEulerAPExistingMultiportAdapter.lean`
   - adapters only;
   - no duplicate carrier or Fold construction.
3. `NativeEulerAPExtractedFiniteWeylMatrix.lean`
   - extracted `A0`, `Gamma`, and `D`;
   - coefficient provenance;
   - finite self-adjointness and Herglotz checks.
4. `NativeEulerAPFiniteThetaDeterminantAudit.lean`
   - literal determinant;
   - residual decomposition;
   - exact pass or formal obstruction theorem.

No infinite multiport module should be created before item 4 proves the exact
finite factorization.

## 7. Non-circular acceptance tests

1. `A0`, `Gamma`, and `D` are independent of `s`, `alpha(s)`, Xi zeros, and
   desired passivity.
2. Every nonzero coefficient has an authenticated geometric provenance.
3. The complete multichannel state is retained; no scalar readout replaces
   the state.
4. Channel and chirality indices are not conflated.
5. The full six-endpoint carrier is not compressed into only five linear
   observations unless independently proved canonical-sector membership has
   already removed the kernel.
6. The explicit hidden-detail eddy is detected by the selected full-carrier
   response.
7. The determinant is calculated before analytic completion.
8. `U` is independently defined and proved nonzero.
9. Any port enlargement is forced by a named residual coordinate.
10. The final dependency audit contains no custom axiom, `sorry`, admission
   premise, passivity premise, or critical-line premise.

## 8. Scientific interpretation

This is the correct next diagnostic because it tests the strongest remaining
version of the multichannel intuition without repeating the prior work or
hiding the missing identity in a definition.

It is not yet justified to call it the correct *fix*.  The earlier finite
obstruction theorems make it entirely possible that the current authenticated
Hat/CAP incidence lacks the required arithmetic--scale coupling.  If so, the
finite determinant residual will say exactly what is missing and prevent
another long completion run around an unproved gate.

The two existing illustrations
`figures/multiport-cap-operator-status.png` and
`figures/multiport-cap-weyl-proof-plan.png` are retained as conceptual target
sketches only.  Their old wave/status labels are superseded by the audited
A-1--A5 sequence in this document.
