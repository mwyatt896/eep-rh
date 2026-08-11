# Intrinsic theta-profile scale connection: execution report

## Outcome

The fixed carrier-first translation route is now implemented in Lean through
its decisive finite Green gate.  It succeeds in retaining the complete
multichannel theta/CAP state and in deriving the Mellin multiplier at readout,
but it does not produce a positive Hat-detail defect from the existing
refinement projector.

## What is proved

Let `S_a` translate the full logarithmic profile by

\[
  (S_af)(t)=f(t-a).
\]

Lean proves that `S_a` is a parameter-independent linear isometry, that
`S_{-a}` is its inverse, and that the shifts compose additively.  Its
coordinatewise lift to every authenticated Hat occurrence commutes with legal
refinement `W_n` and adjoint coarsening `P_n`:

\[
  W_nS_a=\widehat S_aW_n,
  \qquad
  P_n\widehat S_a=S_aP_n.
\]

For the vector-valued finite Mellin port,

\[
  M_{R,z}(f)=\int_{-R}^{R}e^{zt}f(t)\,dt,
\]

the change of variables is formalized exactly:

\[
  M_{R,z}(S_af)
  =e^{za}\bigl(C^-_{R,a,z}(f)+M_{R,z}(f)+C^+_{R,a,z}(f)\bigr).
\]

For the native centered parameter `alpha`, the correct character is
`z = i alpha`.  This keeps the scale operator independent of the spectral
parameter and places `exp(i alpha a)` only in the Mellin readout.

## Decisive finite audit

Set

\[
  \Delta_{n,a,\lambda}(p)
   =\widehat S_aW_np-\lambda W_np.
\]

The commuting refinement theorem gives

\[
  \Delta_{n,a,\lambda}(p)=W_n(S_ap-\lambda p).
\]

Therefore the primitive Hat visible/detail decomposition proves

\[
  D_n\Delta_{n,a,\lambda}(p)=0
\]

and

\[
  P_n\Delta_{n,a,\lambda}(p)=S_ap-\lambda p.
\]

The first identity means that the mismatch is not a new eddy or hidden collar
created by Hat refinement.  The second means that coarsening returns the
entire unresolved parent mismatch.  These statements are also specialized
and proved for the canonical finite Euler--theta current.

## Why exact eigen-transport is not a repair

Since `S_a` is unitary, any nonzero state satisfying

\[
  S_ap=e^{i\alpha a}p
\]

must obey

\[
  |e^{i\alpha a}|=1.
\]

For nonzero `a`, this forces `Im(alpha)=0`; under the centered spectral
coordinate it is exactly `Re(s)=1/2`.  Thus declaring exact eigen-transport
for all Xi-zero states would insert the remaining critical-line theorem.

## Verification boundary

The execution completes the fixed translation, occurrence lift, canonical
finite current, and exact Mellin covariance.  It refutes the proposed use of
the existing occurrence-detail energy as the positive Green term.  The next
valid construction must supply a new arithmetic/scale connection derived
independently from authenticated local rules.  No telescoping or RH conclusion
is licensed by the present finite identities.
