# Euler–theta spectral-state execution: generalized mode and exact boundary

## Executive result

The primitive three-role theta-source connection has now been realized on
the actual finite positive CAP Hilbert fibre and proved Hermitian.  The
explicit bilateral theta source state is also proved to lie in the closed
equal-channel seam whenever the centered EEP Xi boundary vanishes.

The subsequent full-vector calculation is now complete.  It proves that the
two theta completions are genuine visible generalized modes of the native
division-free pencil

\[
\mathcal L_K(Du)+\alpha\mathcal L_K(u)=0,
\]

and that a centered Xi zero glues them into one bilateral generalized mode.
It also proves a decisive limitation: the same nonzero generalized mode
exists for every complex parameter, including \(\alpha=i\).  Therefore the
pointwise generalized equation and seam closure alone cannot imply spectral
reality.  A positive self-adjoint admission theorem must contain additional
domain information that rejects the nonreal modes for reasons independent of
the desired critical-line conclusion.

The execution uncovered and resolved one assembly error in the intended
operator.  The raw CAP companion

\[
S_{\rm CAP}=\begin{pmatrix}0&-1\\1&3\end{pmatrix}
\]

does not preserve a nonzero diagonal state \((u,u)\).  Therefore the closed
bilateral mode cannot be an eigenmode of the unmodified Wave-55 operator.
The correct closed-system action is the orthogonal compression of
\(S_{\rm CAP}\) to the seam.  In the positive chiral CAP metric, the
diagonal and anti-diagonal polarizations are orthogonal, so this compression
is canonical.  It acts on the seam by

\[
P_{\rm seam}S_{\rm CAP}P_{\rm seam}(u,u)
=\frac32(u,u).
\]

This is a real spectral shift.  It leaves the imaginary part of the centered
spectral parameter unchanged and therefore preserves the intended
critical-line deduction once a genuine nonzero spectral state has been
constructed.

## Completed Lean construction

`NativeContinuousThetaSourceCouplingLift.lean` proves:

- the exact complex-linear three-role source map on the `PiLp` fibre;
- coordinate agreement with the earlier record-valued primitive port;
- Hermitian symmetry in the positive three-role metric;
- the two-CAP-channel lift and compatibility with the positive chiral
  embedding;
- the exact obstruction showing that Xi-zero seam closure does not make the
  bare CAP companion equation hold.

`NativeContinuousThetaSeamCompression.lean` proves:

- the equal-channel seam embedding and averaging seam projection;
- idempotence and positive-metric self-adjointness of that projection;
- orthogonality of the discarded open-return polarization;
- the exact compressed companion action `3/2` on the seam;
- preservation of the seam by the primitive source connection;
- symmetry of the finite compressed source generator;
- coordinatewise membership of the explicit bilateral theta source state in
  the seam at a centered Xi zero;
- the closed-seam centered pencil for an arbitrary symmetric three-role
  scale operator;
- the real-shifted mode theorem; and
- spectral reality for the original parameter whenever the underlying
  three-role mode is a nonzero mode of a genuinely symmetric scale operator.

`NativeContinuousThetaThreeRoleAssembly.lean` proves:

- the exact rolewise differential/source residual on the diagonal theta
  state;
- closure of the reservoir row under the authenticated affine theta law;
- equality of the complete lower and upper residuals at every centered Xi
  zero; and
- nonvanishing of each open three-role residual, so the natural state is a
  closed port relation rather than an ordinary vector eigenmode.

`NativeContinuousThetaGeneralizedSpectralMode.lean` proves:

- both theta completions are nonzero generalized division-free modes for
  every complex parameter;
- a centered Xi zero produces the closed bilateral generalized mode;
- an explicit nonreal generalized mode exists at \(\alpha=i\); and
- the exact remaining interface is positive closed-mode admission, not
  existence of the bare generalized mode.

## What is now isolated

The CAP closure problem, affine theta transport, and generalized-mode
existence are no longer the remaining obstructions.  The exact remaining
construction is a **positive self-adjoint admission mechanism** for the
closed bilateral generalized mode.  It must be defined without a zero or
spectral parameter and must independently prove that admitted generalized
modes have real parameter.  The bare pointwise pencil cannot serve as that
mechanism because it demonstrably admits \(\alpha=i\).

The previous proposal to use the unmodified operator
`-i d/dt + S_CAP + V_theta` is formally rejected.  The corrected chain is

\[
\text{primitive theta source}
\to \text{positive fibre lift}
\to \text{bilateral seam}
\to \text{orthogonal CAP compression}
\to \text{three-role closed port relation}
\to \text{visible generalized mode}
\to \text{positive self-adjoint admission}
\to \text{spectral reality}.
\]

## Scientific boundary

This wave does not prove RH.  It removes two concrete false promotions:

1. a closed bilateral port is not automatically an ordinary vector
   eigenmode; and
2. a nonzero pointwise generalized mode of this pencil does not automatically
   have real parameter.

No critical-line, passivity, universal-admission, or RH premise occurs in
the lift, compression, assembly, or generalized-mode existence theorems.  A
zero premise is used only to glue the two already-constructed chiral modes.
