# Wave 83: face-driven Gate K4 closure and Panel-5 Stokes audit

## Scope

This report records the final dependent-face repair of Gate K4 and the first
finite positivity audit for Panel 5.  No continuous completion, native-Xi
zero premise, critical-line law, or RH theorem is used.

## Gate K4

The accepted operator has no free collared-edge coordinate.  Its edge
response is

```text
collaredAPBoundaryLinear
  (collaredAPTopologicalInflationLinear parentProfile).
```

The child profile is the same authenticated face refinement.  Lean proves
canonical kernel membership and the two exact Boolean exclusions:

```text
faceDrivenGhostRefinementExcluded = true
faceDrivenGhostCellularExcluded   = true.
```

This is the full 180-face/2,430-edge carrier.  The recorded umbrella build
completed in 4,600 jobs under the accepted core foundations.

## Bare Panel-5 form

For an exact parent profile `p`, write `S p` for collared face inflation and
`s = p - S p` for the retained source.  The bare form is

```text
q_bare(p) = <S p, s>.
```

The authenticated phase-5 delta satisfies

```text
q_bare(delta) = - exactPhase5RootColumnEnergy < 0.
```

Therefore ghost exclusion does not imply PSD of the bare DtN form.

## Source-aware correction

The source norm is a genuine quadratic form on the same 180-face domain:

```text
sourceEnergy(p) = <p - S p, p - S p>.
```

The corrected finite Stokes candidate is

```text
q_Stokes(p) = q_bare(p) + sourceEnergy(p)
            = <p, p - S p>.
```

At the exact phase-5 root,

```text
q_Stokes(delta) = 1
sourceEnergy(delta) = exactPhase5RootColumnEnergy + 1.
```

Thus the proposed correction really repairs the localized negative spike.
This is not yet a universal PSD proof.

## Counterterm guardrail

For any proposed exact counterterm `Q`, Lean states the admissible
stabilization property on every face profile and proves the necessary root
bound

```text
exactPhase5RootColumnEnergy <= Q(delta).
```

The already constructed `correctedBoundaryScaleFluxMismatch` is not used as
`Q`: it is a signed canonical flux, not a parameter-independent quadratic
operator on arbitrary collared face profiles.

## Existing positive Duhamel energy

The fused source-aware Duhamel carrier already has a nonnegative physical
energy and the exact three-term Green identity

```text
return trace + physical energy = root/source trace.
```

Panel 5 still requires a typed same-current isometric/intertwining theorem
transporting the finite collared Stokes form to that Duhamel energy for the
canonical fused current.  Merely placing the two theorems in one import does
not establish that equality.

## Current verdict

- Gate K4: closed.
- Local Hilbert Gram PSD: proved.
- Bare DtN PSD: refuted.
- Source-aware root stabilization: proved at the exact phase-5 root.
- Universal source-aware Stokes PSD: open.
- Typed Duhamel/Fold/theta/Xi transport: open.
- Gate K6 / infinite completion: not entered.

Fresh verification of the Panel-5 additions is pending restoration of
cloud-evicted `.lake` objects.  No build count or axiom census is claimed
until that compile completes.
