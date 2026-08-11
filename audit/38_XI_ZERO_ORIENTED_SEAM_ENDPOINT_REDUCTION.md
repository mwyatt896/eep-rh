# Xi-zero oriented-seam endpoint reduction

## Verdict

The proposed endpoint-decay shortcut has been tested on the actual fused
source-aware occurrence carrier.  Its finite algebra is now compiled, but
it does not by itself construct
`HasCanonicalXiZeroOrientedAsymptoticStokesClosure`.

At a native-Xi zero, let

```text
A_n = transported positive scale defect,
I_n = positive Duhamel interior,
E_n = exposed positive endpoint collar,
S_n = retained affine theta-source occurrence.
```

The existing Duhamel partition proves `A_n = I_n + E_n`.  The new module
then proves the exact source-aware polarization

```text
2 ||A_n - S_n||^2
  = 2 ||I_n - S_n||^2
      + 2 ||E_n||^2
      + 4 Re <I_n - S_n, E_n>.
```

Substitution into the already orientation-corrected finite residual gives

```text
R_n
  = (profileFlux_n - 2 ||I_n - S_n||^2)
      - 2 ||E_n||^2
      - 4 Re <I_n - S_n, E_n>.
```

This explicitly confirms the signs.  It is algebraically identical to
writing `R_n = mainGap_n - endpointError_n` with

```text
endpointError_n
  = 2 ||E_n||^2 + 4 Re <I_n - S_n, E_n>.
```

## Cauchy--Schwarz result

The endpoint error satisfies the compiled estimate

```text
|endpointError_n|
  <= 2 ||E_n||^2 + 4 ||I_n - S_n|| ||E_n||.
```

The repository already proves `E_n -> 0`.  This estimate therefore removes
the endpoint error only after a uniform bound (or an equivalent stronger
convergence theorem) for `||I_n - S_n||` is supplied.  K6.4 deliberately
does not provide strong whole-line convergence of `S_n`; it retains the
affine source projectively on each fixed window.

More importantly, even complete removal of the endpoint error leaves the
non-endpoint comparison

```text
profileFlux_n - 2 ||I_n - S_n||^2 -> 0.
```

This is the same-current mixed-metric Stokes closure itself.  Neither the
sixfold orientation character nor the endpoint norm limit proves it.  A
finite chiral coordinate permutation could close it only through a new
proved incidence identity equating that main gap with zero (or with another
independently vanishing tail).

## Consequence

The reviewer suggestion correctly identifies Cauchy--Schwarz as the tool
for controlling the endpoint polarization.  It does not eliminate the
main Stokes gap.  The next honest target is therefore the finite primitive
incidence identity for `canonicalXiZeroMainStokesGap`, not merely an
endpoint-decay theorem.

## Files

- `EEPRH/AnalyticEEP/NativeCanonicalEulerXiZeroOrientedSeamEndpointReduction.lean`
- `EEPRH/Tests/NativeCanonicalEulerXiZeroOrientedSeamEndpointReductionAudit.lean`

No closure premise, passivity premise, critical-line statement, RH premise,
`sorry`, `admit`, or project axiom is introduced.
