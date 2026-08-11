# Theta-source-aware block and Dirichlet-to-Neumann acceptance audit

**Date:** 9 August 2026  
**Status:** compiled finite construction; proposed Schur identification rejected; exact remaining interface classified

## Scope

This audit records the execution of the Stage P4--P5 source-aware block on
the corrected fused arithmetic--geometry--topology carrier.  It is intended
to prevent three already completed constructions from being confused with
the missing theorem:

1. lossless Hat source routing;
2. profile-faithful isometric synthesis into the continuous positive CAP
   Hilbert carrier; and
3. self-adjointness of the continuous theta/CAP operator.

All three exist.  None currently proves the required same-current normal
trace.

## Compiled finite block

Implementation:

- `EEPRH/AnalyticEEP/NativeCanonicalEulerQECCPhysicalThetaSourceAwareBlock.lean`
- `EEPRH/Tests/NativeCanonicalEulerQECCPhysicalThetaSourceAwareBlockAudit.lean`

The fixed incidence row is

\[
  \partial_{\rm src}(p,c,q)=c+q-p,
\]

where `p` is the parent collar trace, `c` the transported child trace, and
`q` the retained Fold/theta source seam.  It contains no spectral parameter.

Lean proves unconditionally:

- `thetaSourceAwareIncidence_carrier_eq_zero`;
- `thetaSourceAwareGramEnergy_carrier_eq_zero`;
- `thetaSourceAwareBoundaryResponse_carrier_eq_scaleFlux`; and
- at a native-Xi zero,
  `thetaSourceAwareBoundaryResponse_carrier_eq_correctedMismatch_of_zero`.

Thus the conservation row is exact and lossless, but its canonical Gram
residual is zero while its mixed child/source boundary response is the
generally nonzero corrected Fold flux.

The exact failed Schur identification is compiled as

\[
  \operatorname{Gram}_{\rm src}=D
  \quad\Longleftrightarrow\quad
  D=0.
\]

The corresponding Lean theorem is
`sourceAwareGram_eq_correctedMismatch_iff_mismatch_eq_zero`.

## Existing continuous positive machinery

The following remain valid and reusable:

- `NativeProfileFaithfulHatThetaSynthesis` constructs the full-profile Hat
  insertion and its exact isometric refinement, together with the
  parameter-independent map into
  `ContinuousThetaCAPEmbeddedPositiveHilbert`.
- `NativeContinuousThetaCAPEssentialSelfAdjoint` proves unconditional
  essential self-adjointness and maximal closed-domain equality for the
  continuous theta/CAP operator.
- `NativeContinuousThetaPositiveSpectralRelation` packages its graph as a
  fixed self-adjoint positive relation.

The missing statement is not another carrier embedding.  It is the theorem
that the fixed positive operator's normal trace on the canonical fused
current equals the Fold-derived source normal.

## Exact firewall

The remaining candidate interface is
`HasFixedPositiveThetaDtNRealization`: one fixed positive real-linear
response on `SpectralHatHilbert` must map every canonical native-Xi-zero
child trace to its source normal.

Lean now proves both directions:

- `nativeXiCriticalLineLaw_of_fixedPositiveThetaDtNRealization`;
- `fixedPositiveThetaDtNRealization_of_nativeXiCriticalLineLaw`; and hence
- `fixedPositiveThetaDtNRealization_iff_nativeXiCriticalLineLaw`.

The reverse direction uses the zero response after critical-line centering:
when the hierarchy multiplier is one, the Fold source normal is zero.

Therefore constructing this realization cannot be counted as a routine
operator packaging step.  From the current definitions it is exactly as
strong as the native critical-line law.

## Verification

The focused build succeeds:

```text
lake build
  EEPRH.AnalyticEEP.NativeCanonicalEulerQECCPhysicalThetaSourceAwareBlock
  EEPRH.Tests.NativeCanonicalEulerQECCPhysicalThetaSourceAwareBlockAudit
```

The focused declarations use only the standard project axiom footprint
`[propext, Classical.choice, Quot.sound]`; there is no project axiom, `sorry`,
or hidden admission field in the compiled block.

## Honest next mathematical target

A successful continuation needs a genuinely independent physical theorem:

1. define interior Hat/CAP equations on the fused carrier without referring
   to Xi zeros or the critical line;
2. derive their positive Dirichlet form;
3. derive their boundary normal trace by Green--Stokes;
4. prove that trace is the corrected Fold source normal for the canonical
   Euler/theta current; and
5. only then invoke a native-Xi zero, positivity, and reflection.

No currently compiled theorem performs step 4.  Reusing the lossless source
router, the profile isometry, or the self-adjoint continuous operator without
that trace theorem would repeat a previously rejected identification.
