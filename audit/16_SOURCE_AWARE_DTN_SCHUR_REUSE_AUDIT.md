# Source-aware DtN/Schur reuse audit

**Date:** 10 August 2026  
**Scope:** every prior Dirichlet-to-Neumann, Schur-complement, Weyl/Herglotz,
source-aware Green, full-Hodge, and fused-Duhamel branch relevant to the
current EEP/RH boundary-sign problem.

## Executive verdict

The remembered prior work is real.  The project has already constructed:

1. finite Schur complements and relative determinant source blocks;
2. a fixed, parameter-independent self-adjoint prime-log source colligation;
3. finite and infinite Weyl responses with the Herglotz sign law;
4. an authenticated source-aware physical Hat incidence block;
5. positive two-ended physical Dirichlet energy;
6. a full fused arithmetic--geometry--topology Hodge carrier;
7. same-current physical Green, Euler--theta, Mellin/Xi, AP-boundary, and
   source-profile identifications; and
8. a zero-free, three-term source-aware Duhamel Green law with completion.

The outstanding issue is **not** the absence of DtN or Schur mathematics in
general.  It is the absence of one particular positive boundary relation on
the corrected fused carrier:

\[
  (\text{existing child potential},\text{ existing theta-source normal})
  \in \Lambda_{\mathrm{fused}},
  \qquad
  \langle x,y\rangle\ge0.
\]

At a native-Xi zero, the project already proves that this pairing is the
corrected Fold/return Green quantity.  Positivity would therefore prove the
forward critical-line inequality.  Lean also proves that a universal fixed
positive realization of these traces is equivalent to the native
critical-line law.  Thus constructing this relation is the proof-strength
step; it cannot be obtained by renaming an existing positive operator.

## Audit method and coverage

This audit combines the previously completed 531-file formal/geometry
ledgers with a fresh source reread of:

- all 21 Lean modules whose source explicitly mentions DtN, Dirichlet-to-
  Neumann, or a Schur complement;
- every fixed-source Weyl/Herglotz module and its theta-realization boundary;
- the complete physical-QECC source-aware/Green/Stokes chain;
- the full-Hodge carrier, finite differential, finite census, interior
  equation, profile completion, and two-ended firewall; and
- the latest fused-Duhamel finite carrier, mixed trace, positive completion,
  source-aware Green law, and mixed-trace firewall.

The audit treats current Lean source as authoritative when an older roadmap
or diagram has a stale status.

## Branch-by-branch result

| Prior branch | What is genuinely proved | Carrier verdict | Why it does not already close the current gate |
|---|---|---|---|
| Relative determinant / finite Schur source block | Exact finite Schur-complement and determinant identities; regularized prime `det2`; scalar response converging in its valid region | AP/prime scalar carrier, not the corrected fused boundary carrier | The theta counterterm is defined using the independently constructed theta/Xi readout; it is not the response of an independently derived fused positive operator |
| Fixed-source Weyl/Herglotz | Parameter-independent self-adjoint colligation, finite/infinite Weyl denominators, convergence, Herglotz sign, nonreal zero-freeness | Independent prime-log Hilbert carrier | `FixedSourceThetaCountertermRealization` has no constructor; no typed intertwiner identifies this response with the fused theta-source normal |
| Physical source-aware three-port | Fixed row `child + source - parent`; canonical same-carrier stationarity; exact mixed child/source response | Correct `CanonicalEulerTileCarrier` | Its Gram residual is identically zero while its mixed response is generally nonzero; the exact identification holds iff the desired flux vanishes |
| Fixed positive theta DtN interface | Correct quantifier order and exact implication to RH | Correct physical carrier at its boundary interface | `HasFixedPositiveThetaDtNRealization` is proved equivalent to `NativeXiCriticalLineLaw`; the interface classifies the missing theorem but does not construct it |
| Physical-QECC two-ended DtN | Positive two-ended energy and exact Green--Stokes law | Correct physical collared-Hat/profile carrier | Terminal inward-flux positivity is equivalent to an extra root/source-dominance inequality; a finite scalar countermodel refutes deriving it from two-ended positivity alone |
| Full-Hodge finite differential | Source, two physical normals, theta-transverse direction, and nonzero AP boundary retained; fixed positive sum-of-squares energy | Correct fused arithmetic--geometry--topology carrier | Its exact normal-trace remainder is nonzero in general.  Adding the positive theta energy does not turn the mixed boundary response into a positive trace |
| Fused positive profile Green identification | Positive-profile pairing is exactly the integral of the concrete cross-role CAP Green form | Correct fused cutoff and same-current source/defect profiles | It is a mixed correlation of two different vectors, not a norm square; no sign follows without a positive boundary relation |
| Fused two-ended profile DtN | Positive profile collar energy; finite and completed Green identities | Correct fused carrier | The theorem itself proves terminal sign iff root dominance.  Positivity of the full collar is insufficient |
| Fused-Duhamel positive carrier | Same-current affine-source partition, positive bulk, endpoint convergence, physical incidence energy | Correct fused source-aware carrier | Equating the full Duhamel energy with the one-ended Fold response is too strong |
| Duhamel physical-Stokes closure | Complete conditional suffix from the proposed closure to RH | Correct carrier, but invalid proposed identification | `not_duhamelPhysicalStokesClosure_of_nativeXiZero` proves that this two-term closure cannot hold at an actual Xi zero: it erases the affine theta source and would force the nonzero theta mode to vanish |
| Three-term Duhamel source-aware Green | `return + positive bulk + endpoint = root/source`, identically and without a zero premise | Correct fused carrier | This is the correct conservation law, but conservation alone does not sign the separate Fold/source-normal boundary pairing |

## Exact reusable declarations

The following interfaces should be reused, not reconstructed.

### Correct fused carrier and traces

- `NativeCanonicalEulerFusedHodgeCarrier.CanonicalEulerFusedHodgeCarrier`
- `canonicalFusedHodgeCarrier`
- `fusedRootSource`, `fusedCompletedCurrent`, `fusedNormalizedSourceAt`
- `fusedPhysicalDirichletCurrent`, `fusedPhysicalNormalCurrent`
- `fusedPhysicalAPBoundary`
- `fusedNormalizedBoundary_eq_nativeXi`
- `fusedNormalizedMellin_eq_paired`

### Correct boundary potential/normal identification

- `carrierThetaSourceAwareCurrent`
- `carrierThetaSourceAwareCurrent_source_eq_parent_sub_child`
- `thetaSourceAwareBoundaryResponse_carrier_eq_scaleFlux`
- `thetaSourceAwareBoundaryResponse_carrier_eq_correctedMismatch_of_zero`

These already provide the desired same-current boundary pairing.  The new
work must not re-prove this through a scalar serializer.

### Physical and topological incidence

- `fusedHodgeFiniteDifferential`
- `fusedHodgeFiniteDifferential_topology_ne_zero`
- `fusedPhysicalGreen_eq_correctedMismatch`
- `fusedHodgeInteriorEquationCertificate`
- the physical-QECC role/scale boundary operator and refinement hierarchy

### Positive and analytic pieces

- `fusedHodgeFiniteEnergy_nonnegative`
- `fusedThetaProfileTwoEndedDtNEnergy_nonnegative`
- `positiveProfileCorrelation_eq_greenIntegral`
- `canonicalFusedThetaDuhamelFiniteReturn_add_bulk_add_endpoint_eq_root`
- endpoint convergence and global native/classical Xi agreement

### Completed RH suffix

- corrected-mismatch nonnegativity to forward half-plane selection;
- chiral/reflection symmetry for the opposite inequality; and
- the existing `NativeRiemannReduction` bridge to Mathlib's
  `RiemannHypothesis`.

## Firewalls that the next construction must respect

1. **One-row Gram firewall.**  The source-conservation row vanishes on the
   canonical current.  Its Gram energy cannot be the mixed boundary response.
2. **Two-ended firewall.**  Positive collar energy does not sign a terminal
   inward flux without root/source dominance.
3. **Duhamel firewall.**  The full affine Duhamel memory cannot be identified
   with the one-ended Fold response; Lean proves the resulting closure false
   at any actual Xi zero.
4. **Relative-determinant firewall.**  A scalar response defined with theta/Xi
   is not an independent operator realization.
5. **Fixed-Weyl firewall.**  A perfectly good independent Weyl operator is
   irrelevant until a proved typed relation connects it to the corrected
   fused traces.
6. **Topology firewall.**  The AP/H1 port is nonzero and must remain in the
   boundary relation or be quotiented only by a proved exact/gauge subspace.

## What the audit changes in the plan

The pre-audit plan proposed constructing a new block operator and then
identifying its response with the corrected Fold response.  That is too broad
and risks repeating the fixed-source, two-ended, and Duhamel branches.

The smallest honest target is instead a **finite positive linear relation**
on the already existing fused boundary traces.  A relation is preferable to
assuming an inverse because the retained AP/H1 and gauge directions can make
the finite Dirichlet problem multi-valued.

For a fixed finite fused collar, define

\[
\Lambda_n=
\{(\Gamma_0 u,\Gamma_1 u): u\in\ker L_{\mathrm{int},n}\},
\]

where:

- `L_int,n` is assembled only from the existing physical, source, theta, and
  AP incidence rows;
- `Gamma0` is the already constructed child/Dirichlet trace;
- `Gamma1` is the already constructed Fold-derived theta-source normal; and
- exact/gauge modes are retained or quotiented by a proved subspace.

The new theorem must be

\[
  (x,y)\in\Lambda_n \Longrightarrow 0\le \operatorname{Re}\langle x,y\rangle.
\]

The canonical trace-membership and its equality with the corrected Green
quantity are largely already proved.  The genuinely new calculation is the
finite positivity of this relation from primitive fused incidence.

## Candid research status

This is a much narrower target than “build a source-aware DtN/Schur
operator,” but it is still the RH-strength step.  Existing source proves it
cannot be obtained from the conservation row, two-ended collar positivity,
or full Duhamel energy alone.  The first implementation must therefore be a
finite exact matrix/relation census and a PSD/Schur kill gate.  Completion
work is justified only if that finite gate succeeds without inserting a
desired coefficient.

