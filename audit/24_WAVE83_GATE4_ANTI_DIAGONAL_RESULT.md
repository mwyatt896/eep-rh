# Wave 83 Gate K4: exact anti-diagonal result

## Scope

This audit records Gate K4 only. Gate K5 was not opened.

The checked production module is
`EEPRH/AnalyticEEP/NativeCanonicalEulerCollaredAPKCrossAntiDiagonal.lean`.
It expresses the finite K3 collared graph over `ℤ` before any continuous or
complex completion.

## Exact finite skeleton

The matrix retains:

- the parent/child/source hierarchy row with coefficients `(-1,1,1)`;
- all 180 collared source-face coordinates;
- five role-labelled copies of those 180 coordinates;
- all 2,430 collared AP edge coordinates; and
- the literal integral collared boundary matrix.

The source-to-role block is universally quantified. This makes the negative
result independent of a particular pre-Fourier realization of the sixfold
phase character.

## Decidable result

The tested exact vector is

```text
parent = 0
child  = 1
source = -1
every collared coordinate = 0
```

Its hierarchy residual is

```text
(-1) * 0 + 1 * 1 + 1 * (-1) = 0.
```

Every remaining row vanishes because its complete collared profile is zero.
Lean proves this for every integral source-to-role block. The closed Boolean
therefore evaluates to:

```text
antiDiagonalExcluded = false
```

The theorem
`antiDiagonalExcluded_eq_true_iff_not_mem_exactKernel` proves that this
support-reduced Boolean is equivalent to exclusion from the full exact matrix
kernel. It is not an independent scalar proxy.

## All-depth result

`exactCollaredInflationIterate_zero` proves structurally that the zero
180-face collared profile remains zero at every depth under the exact
collared substitution matrix. `antiDiagonalInKernel_atEveryDepth` combines
that finite-state invariant with the exact graph-kernel theorem. No frontier
enumeration is used.

## Verification

- production target: 4,110 jobs;
- focused audit target: 4,111 jobs;
- umbrella `EEPRH` target: 4,596 jobs;
- evaluated Boolean: `false`.

`antiDiagonalExcluded_eq_false` and `not_antiDiagonalExcluded` are
axiom-free. The full matrix-kernel, all-depth, and packaged verdict theorems
depend only on `propext`, `Classical.choice`, and `Quot.sound`.

No project axiom, Xi-zero premise, admission predicate, critical-line law,
or RH theorem enters Gate K4.

## Consequence

The mandatory kill gate fails, so Gate K5 remains locked. The existing K3
rows preserve the fused carrier's collared spectral reads but do not couple
the scalar hierarchy child/source trace to a nonzero collared observable.
Changing coefficients inside a linear source-to-role block cannot remove a
kernel vector whose source, role, and edge profiles are all zero.

Any continuation must first add an independently authenticated K3 row from
primitive collared-Hat incidence, then rerun this exact Boolean. It would be
circular to insert anti-diagonal exclusion, positivity, or a critical-line
condition as that row.
