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

## One-ended source-aware diagnostic

The source norm is a genuine quadratic form on the same 180-face domain:

```text
sourceEnergy(p) = <p - S p, p - S p>.
```

The older one-ended candidate is

```text
q_Stokes(p) = q_bare(p) + sourceEnergy(p)
            = <p, p - S p>.
```

At the exact phase-5 root,

```text
q_Stokes(delta) = 1
sourceEnergy(delta) = exactPhase5RootColumnEnergy + 1.
```

Thus adding the source norm repairs the localized negative spike.  It is not
the physical energy, however: it reads only one end of the same current and
is not used as the final PSD theorem.

## Two-ended finite Green--Stokes theorem

The corrected physical form retains both boundary traces of one collared
current:

```text
rootTrace(p)   = 2 <p,     p - S p>
returnTrace(p) = 2 <S p,   p - S p>
energy(p)      = rootTrace(p) - returnTrace(p).
```

Lean proves on the exact integral 180-face carrier

```text
energy(p) = 2 * <p - S p, p - S p> >= 0
```

for every profile `p`.  It separately proves the Hilbert-valued identity

```text
faceDrivenTwoEndedStokesEnergy(current)
  = 2 * collaredAPFaceGramEnergy(parentProfile - childProfile)
  >= 0.
```

On the K4 physical kernel, the hierarchy row proves that the current's
stored `sourceProfile` is exactly `parentProfile - childProfile`.  Hence the
same-current form satisfies

```text
faceDrivenPhysicalKernelStokesEnergy(state)
  = 2 * collaredAPFaceGramEnergy(state.current.sourceProfile)
  >= 0
```

at every finite depth.  This closes the finite PSD gate without adding a
parameter-dependent scalar or assuming a Xi zero.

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

The module now states the exact typed bridge that would identify these two
independently constructed positive energies.  A
`FaceDrivenDuhamelTraceIntertwiner` must provide one fixed linear map from
the full collared face profile to the positive Duhamel occurrence carrier,
preserve the complete finite Gram energy, map the canonical defect to the
canonical Duhamel defect, and choose a cofinal hierarchy-depth
synchronization.  Lean proves that any such bridge yields exact equality of
the finite physical energies.  No constructor is currently declared.

## Current verdict

- Gate K4: closed.
- Local Hilbert Gram PSD: proved.
- Bare DtN PSD: refuted.
- Source-aware root stabilization: proved at the exact phase-5 root.
- Universal exact two-ended Stokes PSD: proved.
- Universal Hilbert-valued two-ended Stokes PSD: proved.
- Same-current K4 source/defect identification: proved.
- Canonical all-depth finite Stokes PSD: proved.
- Typed collared-to-Duhamel trace intertwiner: open.
- Gate K6 / infinite completion: not entered.

Verification completed after restoring the local `.lake` objects:

- exact target build: **4,140 jobs**;
- focused K5 audit: successful;
- full `EEPRH` umbrella build: **4,601 jobs**;
- all audited theorems use only `propext`, `Classical.choice`, and
  `Quot.sound`.
