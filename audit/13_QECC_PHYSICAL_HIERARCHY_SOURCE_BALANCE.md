# QECC physical hierarchy Green--Stokes and retained source balance

**Date:** 9 August 2026  
**Status:** compiled and axiom-audited finite checkpoint; not an unconditional RH theorem

## Constructed modules

- `EEPRH/AnalyticEEP/NativeCanonicalEulerQECCPhysicalHierarchyGreenStokes.lean`
- `EEPRH/AnalyticEEP/NativeCanonicalEulerQECCPhysicalThetaSourceBalance.lean`
- their focused audit modules under `EEPRH/Tests/`

## Closed results

The QECC physical seam hierarchy now carries a parameter-independent finite
collar differential and exact summation-by-parts law

\[
  \langle du,dv\rangle_{0:N}
  = \operatorname{Green}_{\partial[0,N+1]}(u,v)
    + \operatorname{Green}_{\mathrm{int}[0,N+1]}(u,v).
\]

Its self-pairing is the genuine nonnegative Dirichlet energy

\[
  \mathcal E_N(u)=\sum_{n=0}^{N}\|u_{n+1}-u_n\|^2\ge 0.
\]

For the corrected canonical carrier, the first terminal trace is exactly the
already constructed Fold scale port.  Lean proves the same-current balance

\[
  \operatorname{Flux}_{\rm scale}
  +2\mathcal E_0
  =\operatorname{Trace}_{\rm root}.
\]

After adding the oppositely oriented completed-boundary return, Lean proves

\[
  D_{\rm corrected}+2\mathcal E_0
  =\operatorname{Trace}_{\rm root}
   -\operatorname{Flux}_{\Xi\rm-return}.
\]

At a native Xi zero the return closes, so

\[
  \operatorname{Green}_{\rm QECC}+2\mathcal E_0
  =\operatorname{Trace}_{\rm root}.
\]

All terminal theorems in the two focused audits use only
`[propext, Classical.choice, Quot.sound]`.  No project axiom, native-code
decision axiom, Xi-zero admission, critical-line premise, or RH premise is
present.

## Exact surviving theorem

The positive interior energy does **not** by itself imply the desired sign,
because finite Stokes retains the root/source trace.  The remaining local
theorem is the physical theta-source Dirichlet-to-Neumann estimate

\[
  2\mathcal E_0
  \le
  \operatorname{Trace}_{\rm root}
  -\operatorname{Flux}_{\Xi\rm-return}.
\]

The new module names this proposition
`HasPhysicalThetaSourceDominance` and proves, rather than hiding, its exact
logical strength:

\[
  \mathsf{HasPhysicalThetaSourceDominance}
  \iff D_{\rm corrected}\ge0.
\]

Thus it must be derived from a genuinely source-aware theta/CAP physical
operator.  It may not be inserted into the carrier, inferred from ordinary
incidence cancellation, or replaced by the raw Dirichlet boundary Gram.

## Updated execution order

1. Retain the compiled QECC physical hierarchy and finite source balance.
2. Construct a corrected-carrier theta source channel on the same physical
   hierarchy—not the older multiplicative finite junction.
3. Prove its finite Dirichlet-to-Neumann equation from local source/cell
   incidence before testing an Xi zero.
4. Prove the root-source remainder is a named outer theta tail and that it
   vanishes under the already compiled bilateral completion.
5. Instantiate `CanonicalEulerPhysicalIncidenceStokesApproximation`.
6. Run the premise-free terminal RH theorem and the terminal axiom census.

The older `authenticatedThetaCAPRouter` supplies valid finite telescoping,
but its `junctionCollarSource` comes from the earlier multiplicative finite
Euler junction.  It is not definitionally the corrected all-strip additive
carrier collar.  A typed comparison or a new corrected-carrier router is
therefore required; silently identifying them would recreate the carrier
error this execution was designed to remove.
