# The arithmetic--scale incidence connection

## Exact intended proof and non-circular acceptance tests

![Exact finite theorem](assets/eep-arithmetic-scale-incidence-exact-finite-theorem-v1.png)

![Physical intuition](assets/eep-arithmetic-scale-side-basin-physical-intuition-v1.png)

## 1. Why the existing detail channel cannot work

At hierarchy depth `n`, let `H_n` be the complete role-labelled theta/CAP
profile Hilbert space, let

\[
  W_n:H_n\longrightarrow H_{n+1}
\]

be normalized legal Hat refinement, let `P_n=W_n^*`, and let

\[
  D_n=I-W_nP_n
\]

be the authenticated occurrence-detail projection.  The fixed logarithmic
translation `S_a` acts on the complete profile and commutes with refinement.
Consequently, for any scalar `lambda`,

\[
\begin{aligned}
  \Delta_{n,a,\lambda}(p)
    &:=\widehat S_aW_np-\lambda W_np \\
    &=W_n(S_ap-\lambda p), \\
  D_n\Delta_{n,a,\lambda}(p)&=0, \\
  P_n\Delta_{n,a,\lambda}(p)&=S_ap-\lambda p.
\end{aligned}
\]

The current projector is therefore behaving correctly.  It detects detail
created by choosing different legal children of the same parent.  The present
scale mismatch is not such a child-detail fluctuation; it is a difference in
the complete parent profile.  Renaming `D_n Delta` as a reservoir cannot fix
this because that quantity is identically zero.

## 2. The new primitive that is actually required

The proposed repair is a role-labelled arithmetic--scale incidence complex.
Its primitive generator is not a new scalar weight.  It is an authenticated
oriented 2-cell whose boundary simultaneously touches:

1. a prime, gamma, pole, collar, source, or exterior arithmetic seam;
2. a parent/child logarithmic-scale seam;
3. an internal reservoir seam; and
4. a scale-memory seam passed to the next collar.

Write the finite chain spaces as

\[
  C^{\mathrm{as}}_{2,n}
  \xrightarrow{\partial^{\mathrm{as}}_{2,n}}
  C^{\mathrm{vis}}_{1,n}\oplus
  C^{\mathrm{res}}_{1,n}\oplus
  C^{\mathrm{mem}}_{1,n}\oplus
  C^{\mathrm{ext}}_{1,n}.
\]

Every column of `partial_as` must come from one legal collared Hat/CAP cell,
with coefficients fixed by orientation, chirality, Fold, and the authenticated
source label.  The first finite theorem is

\[
  \partial^{\mathrm{as}}_{1,n}
  \partial^{\mathrm{as}}_{2,n}=0.
\]

This is the local conservation statement: a cell boundary has no boundary.
It must be proved from the finite incidence table, before any spectral
parameter or Xi zero is introduced.

## 3. From incidence to a fixed lossless colligation

Normalize the incidence map using the already authenticated PF/CAP weights.
The resulting block operator has the form

\[
  U_n:
  H_n\oplus M_n
  \longrightarrow
  H_{n+1}\oplus R_n\oplus M_{n+1}\oplus E_n,
\]

where `R_n` is the new cross-role reservoir, `M_n` is scale memory, and `E_n`
is the exterior collar.  The required local metric theorem is

\[
  U_n^*J_{n+1}U_n=J_n.
\]

If the cell orientation admits an ordinary positive metric, `J` is the
identity.  If orientation requires a Krein metric, the canonical chiral
Euler sector must subsequently be proved positive.  In either case, the
metric and `U_n` are fixed before `alpha`, `s`, a Xi zero, or a desired norm
defect is known.

This is the physical side basin.  Unlike the old detail port, it has an
actual incidence edge connecting arithmetic current to scale flow.

## 4. Insert the canonical Euler current without changing the connection

Let `Theta_{alpha,n}` be the already constructed canonical finite
Euler--theta current.  It carries the prime, Archimedean, pole, collar,
boundary, and chiral profiles as one tile-native state.  Apply the fixed
colligation:

\[
  U_n(\Theta_{\alpha,n},m_{\alpha,n})
   = (v_{\alpha,n+1},r_{\alpha,n},m_{\alpha,n+1},e_{\alpha,n}).
\]

The reservoir is therefore defined by incidence,

\[
  r_{\alpha,n}
  :=\pi_R U_n(\Theta_{\alpha,n},m_{\alpha,n}),
\]

not by taking the square root of a desired inequality.  The required
nondegeneracy theorem is that the canonical source/collar input genuinely
couples to this port; the new connection may not collapse back to `W_n` plus
an unused coordinate.

## 5. Prove one finite polarized Green identity

For two centered parameters `alpha` and `beta`, let

\[
  \lambda_\alpha=e^{i\alpha a},
  \qquad
  \lambda_\beta=e^{i\beta a},
\]

and let `K_n(alpha,beta)` be the canonical visible Euler--Mellin kernel.  The
single load-bearing finite theorem is

\[
\boxed{
  (1-\lambda_\alpha\overline{\lambda_\beta})
    K_n(\alpha,\beta)
  =
  \langle r_{\alpha,n},r_{\beta,n}\rangle_R
  +\Phi_{n+1}(\alpha,\beta)-\Phi_n(\alpha,\beta)
  +B_n(\alpha,\beta).
}
\]

Here:

- the first term is a genuine Gram kernel obtained from the new reservoir;
- `Phi_{n+1}-Phi_n` is energy stored between adjacent scale collars; and
- `B_n` contains only the two oriented finite-cutoff endpoint collars already
  exposed by exact Mellin covariance.

The proof route is local:

1. expand `U_n^* J U_n = J` on two canonical inputs;
2. identify visible, reservoir, memory, and exterior blocks by their incidence
   projections;
3. use the exact finite Mellin change-of-variables theorem to obtain the two
   multipliers;
4. cancel internal cell edges using `partial * partial = 0`; and
5. collect only the memory difference and the two exterior collars.

No completion, reflection, zero admission, or critical-line fact belongs in
this proof.

## 6. Positivity is a separate finite theorem

At `beta=alpha`, the Gram term is

\[
  \|r_{\alpha,n}\|_R^2\ge 0.
\]

If `J` is indefinite, this inequality must be proved on the canonical paired
chiral sector from the cell orientation and sector involution.  It cannot be
declared merely because the final application needs a sign.

The visible kernel must also be nonzero at a canonical zero mode:

\[
  K_n(\alpha,\alpha)>0
\]

for some cofinal scale, or in the completed limit.  This is what prevents the
entire argument from collapsing to `0=0`.

## 7. Telescope and complete only after the finite theorem

Sum the finite identity from scale `0` through `N`.  The internal memories
telescope:

\[
  \sum_{n=0}^{N}
    (\Phi_{n+1}-\Phi_n)=\Phi_{N+1}-\Phi_0.
\]

Use the existing analytic tail estimates to prove the outer memory and
endpoint collars vanish in the completed Euler state.  At a Xi zero the
exterior Euler boundary closes.  The diagonal identity then gives

\[
  (1-|\lambda_\alpha|^2)K(\alpha,\alpha)
  =\sum_{n\ge0}\|r_{\alpha,n}\|^2\ge0.
\]

Since the visible mode is nonzero,

\[
  |\lambda_\alpha|\le1.
\]

Apply the same independently proved statement to the reflected parameter.
Reflection inverts the multiplier modulus, giving

\[
  |\lambda_\alpha|\ge1.
\]

Therefore `|lambda_alpha|=1`, hence `Im(alpha)=0`, equivalently
`Re(s)=1/2`.

## 8. Non-circular acceptance tests

The construction is accepted only if all of the following hold:

1. `partial_as` is generated from explicit legal local cells.
2. `U_n`, its metric, and its role labels contain no `alpha`, `s`, Xi zero,
   RH predicate, or desired defect.
3. At least one incidence column genuinely mixes an arithmetic role with an
   oriented scale seam.
4. `partial * partial = 0` and `U_n^* J U_n = J` are finite symbolic
   consequences of that table.
5. The canonical Euler current is inserted only after the operator exists.
6. The positive Gram term is a projection norm, not a defined square root of
   `1-|lambda|^2`.
7. The finite polarized identity is proved before any limit is taken.
8. Xi-zero closure removes only the exterior Euler seam; it does not turn the
   new connection on.

Failure of any test means the proposed connection has repackaged the
critical-line theorem instead of deriving it.

## 9. Lean construction order

The intended module sequence is:

1. `NativeArithmeticScaleIncidenceCell.lean`
2. `NativeArithmeticScaleBoundaryComplex.lean`
3. `NativeArithmeticScaleColligation.lean`
4. `NativeCanonicalEulerArithmeticScaleRouting.lean`
5. `NativeFinitePolarizedArithmeticScaleGreen.lean`
6. `NativeArithmeticScaleGreenPositivity.lean`
7. `NativeCompletedArithmeticScaleGreen.lean`
8. focused axiom and dependency audits

The first genuine go/no-go gate is Step 2: whether the authenticated collared
Hat/CAP data actually supplies a mixed arithmetic--scale 2-cell.  If it does
not, later operator normalization cannot create that missing incidence.
