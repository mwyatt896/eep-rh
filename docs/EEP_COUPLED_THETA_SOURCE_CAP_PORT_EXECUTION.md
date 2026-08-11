# Coupled theta-source CAP port: execution report

## Result

The proposed primitive off-diagonal source mechanism is now implemented and
machine checked. The construction succeeds as a **positive lossless open
port**, and its two chiral copies close at a centered Xi zero.

The implementation also corrects one point in the original proof plan. The
independent theta source cannot itself be required to satisfy the same
homogeneous eigenvalue equation for every spectral parameter. It is an
input/output port. Its Hilbert-adjoint return wave is required by
losslessness. The Hat/CAP bilateral carrier supplies the opposite
orientation: the two return waves cancel exactly when the lower and upper
theta completions glue.

This is the correct port-theoretic replacement for forcing all three scalar
coordinates to be independent eigenvectors.

## Proved chain

### 1. Primitive symplectic source

For each ordered pair of finite theta atoms,

\[
(k''_\mu,k_\mu)
\begin{pmatrix}0&1\\-1&0\end{pmatrix}
\binom{k'''_\nu}{k'_\nu}
=k''_\mu k'_\nu-k_\mu k'''_\nu.
\]

Summing the cells gives exactly the derivative of the finite normalized
theta-pair potential. The complex coefficient is proved to be the
complexification of the real coefficient consumed by the reservoir.

Lean source:

- `EEPRH/AnalyticEEP/NativeContinuousThetaSymplecticSource.lean`

Key theorems:

- `thetaSourceSymplecticFlux_eq_pairDerivative`
- `finitePrimitiveThetaSourceTotal_eq_cutoffPotentialDerivative`
- `finitePrimitiveThetaSourceTotal_eq_realPairDerivative`

### 2. Positive three-role state

The state

\[
Y=(r,\kappa,\rho)
\]

has positive storage

\[
E(Y)=|r|^2+|\kappa|^2+|\rho|^2\ge0.
\]

The off-diagonal connection is

\[
C_p(r,\kappa,\rho)=
\left(
i\frac p2\rho,
-i\rho,
-i\frac p2r+i\kappa
\right).
\]

The opposite action on conjugated left coordinates is its Hilbert adjoint,
and the connection Green defect is identically zero.

Lean source:

- `EEPRH/AnalyticEEP/NativeContinuousThetaOffDiagonalSourcePort.lean`

Key theorems:

- `CoupledThetaSourceState.energy_nonnegative`
- `thetaSourceConnectionGreenDefect_eq_zero`
- `diagonalCoupledPort_oneCellGreenIdentity`

### 3. Affine theta transport becomes a homogeneous reservoir row

On the diagonal polarization \(\rho=r\), the coupled reservoir residual is

\[
-i\left(r'-(-i\alpha r+\kappa)\right).
\]

Therefore it vanishes for every complex \(\alpha\) whenever the genuine
theta transport law

\[
r'=-i\alpha r+\kappa
\]

holds. No centeredness or zero condition appears in this theorem.

Key theorems:

- `coupledThetaReservoirPencilResidual_diagonal_eq`
- `coupledThetaReservoirPencilResidual_diagonal_eq_zero`

### 4. Bilateral Hat/CAP closure

The lower and upper centered theta modes define two open ports. Each solves
the reservoir row for every complex parameter. Their oppositely oriented
adjoint-return seam is

\[
\left(
i\frac p2(r_- - r_+),
-i(r_- - r_+)
\right).
\]

It vanishes exactly when \(r_-=r_+\), equivalently when the native bilateral
Mellin seam vanishes. The already proved centered-theta Mellin identity then
gives closure at every centered Xi zero.

Lean source:

- `EEPRH/AnalyticEEP/NativeContinuousThetaBilateralSourcePort.lean`

Key theorems:

- `lowerCoupledThetaSourceState_reservoir_pencil`
- `upperCoupledThetaSourceState_reservoir_pencil`
- `bilateralThetaSourceReturnSeam_eq_zero_iff`
- `bilateralThetaSourceReturnSeam_eq_zero_iff_mellin`
- `closedBilateralThetaSourcePort_of_centeredXi`

## Verification

The root build succeeds:

```text
lake build EEPRH
Build completed successfully (4250 jobs).
```

The dedicated axiom audits report only Mathlib's standard foundational
dependencies:

```text
propext, Classical.choice, Quot.sound
```

No `sorry`, `admit`, or new `axiom` occurs in the three construction modules
or their audits.

## Exact remaining boundary

The finite and bilateral port calculations are no longer missing. What is
not yet constructed is a closed positive Hilbert realization of the full
unbounded logarithmic-scale differential operator whose compact legal core
contains these port modes and whose closure is self-adjoint.

That distinction matters:

- the new work proves local positive storage, the lossless source
  connection, genuine arbitrary-parameter affine transport, and Xi-boundary
  gluing;
- it does **not** by itself prove that the resulting unbounded global
  differential operator is self-adjoint on the required completed domain.

The remaining theorem is therefore an operator-domain theorem, not another
finite incidence coefficient and not another scalar reservoir. A complete
RH deduction would require constructing that domain and proving the Green
boundary form vanishes there without assuming spectral reality or RH.

