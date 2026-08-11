# Prior EEP/RH route crosswalk

## Scope and audit status

This document cross-references the fifteen supplied route diagrams against
the checked Lean modules and execution reports currently present in the
project.

It is an exhaustive audit of **the fifteen supplied diagrams and their direct
formal descendants**.  It is **not yet** an assertion that every theorem body
in the full archive of 365 analytic modules and 174 documentation artifacts
has been independently reread.  Until that larger genealogy audit is
complete, no proposed route should be described as wholly new.

## Executive finding

The proposed multiport CAP Weyl plan is not a new route.

- Diagrams 7--10 already propose essentially the same fixed block operator,
  authenticated source coupling, Schur response, and determinant-to-theta
  identification.
- Diagrams 11--15 are the scalar rank-one specialization of that proposal.
  The scalar operator, its self-adjointness, its finite and infinite Weyl
  responses, and its Herglotz sign law were constructed.  The theta
  realization identity was not derived.
- Diagrams 2--5 already pursue the same broader idea of retaining the full
  multichannel state, lifting the hyperbolic Fold/scale action to a unitary or
  self-adjoint carrier, and then identifying its determinant with Xi.  The
  full-state transport was constructed; the determinant/Xi identification was
  not.
- Diagram 6 constructs the scalar relative-determinant counterterm which the
  operator routes try to realize.  It does not make that scalar function the
  determinant or Weyl response of an independently constructed self-adjoint
  operator.
- Diagram 1 is a different topological transgression route.  Its decisive
  finite filling identity was formally refuted.

One later ingredient is genuinely stronger than the objects shown in many of
the diagrams: the source-addressed conditional-Fold two-cell.  It represents
all arithmetic roles as observables on one authenticated ten-slot Hat fibre
and derives a nonlinear covariance-memory channel.  But that branch has also
already been followed through its relevant finite Euler--Mellin bridge.  The
project proves that the remaining energy identification is equivalent to the
previously isolated role-separated source/occurrence energy match; it is not
derived by conditional Fold, covariance, or refinement.

Accordingly, the honest description of the current multiport proposal is:

> an unexecuted composition of two previously explored branches--the
> source-addressed covariance two-cell and the fixed block/Weyl architecture--
> not a new conceptual route and not presently an RH proof.

## Diagram-by-diagram crosswalk

| Diagram | Route represented | Formal artifacts and result | Relation to the current plan |
|---:|---|---|---|
| 1 | Coupled Euler--Fold AP transgression | `NativeCanonicalEulerAPTotalTransgressionExecution.lean`; `NativeCanonicalCoupledEulerAPTransgressionExecution.lean`.  The proposed finite filling/transgression fails: the remaining pole current is not a boundary after exterior-seam subtraction. | Different from the Weyl packaging; already refuted at a finite topological gate. |
| 2 | Non-fillable AP cycle suspended into a self-adjoint scale operator | AP cycle and continuous-scale suspension architecture; determinant/Xi gate left to prove. | Same final Hilbert--Polya/determinant objective; not a completed realization. |
| 3 | AP hyperbolic holonomy, symplectic reading, metaplectic lift | `NativeEulerAPInflationHolonomyExecution.lean`; `NativeEulerAPCotangentSymplecticLift.lean`; `NativeEulerAPFiniteCotangentWeilRealization.lean`.  Hyperbolic action and finite energy-preserving lift succeed. | Already establishes that full-state, non-scalar transport is possible; does not establish the Euler determinant identity. |
| 4 | Metaplectic Hat suspension with Euler-current intertwining | `NativeEulerAPFiniteTwistedScaleSuspension.lean`; `NativeEulerAPDeterminantSynthesis.lean`.  Finite suspension succeeds; raw global determinant synthesis has a completion obstruction. | Strongly overlaps the proposed full-state operator idea. |
| 5 | Cotangent lift of the full role-scale transfer, then Schur complement | Same cotangent/Weil/suspension family.  It retains the full state and reaches the unproved Schur/determinant gate. | Conceptually almost the same as the current matrix plan, in a different representation. |
| 6 | Relative determinant regularization | `NativeEulerAPRelativeDeterminantSourceBlock.lean`; `NativeEulerAPThetaRelativeDeterminantCompletion.lean`; `NativeFoldCAPCenteredDeterminantBoundary.lean`.  The scalar counterterm and relative determinant are constructed; a raw finite Fold product cannot converge globally because every cutoff vanishes at zero while Xi does not. | Supplies the scalar target.  It does not supply an independent self-adjoint operator realizing that target. |
| 7 | One source-aware self-adjoint block system | Source-aware operator plans and system-node execution.  The source router is lossless, but the source-separated generator does not equal the existing closed self-adjoint CAP generator. | This is the same block-operator architecture now being proposed. |
| 8 | Authenticated sources, reversible Fold, unitary scale suspension, Schur cancellation | Supporting pieces exist separately.  The source synthesis and determinant identity remained the unproved gates. | Same architecture and same missing cross-role identification. |
| 9 | Two fixed generators joined by one fixed CAP spectral colligation | Fixed prime-log generator and self-adjoint theta/CAP generator exist.  A parameter-independent authenticated cross-source coupling with the desired Schur response was not constructed. | Essentially identical to the current proposal. |
| 10 | Exact finite block theorem: coupling, Green identity, Schur response, completion | This is the finite theorem the current plan again asks to calculate.  Earlier plans did not derive the required block from primitive incidence. | Direct predecessor, not merely an analogy. |
| 11 | Fixed scalar CAP operator and theta realization bridge | `NativeEulerAPFixedSourceSelfAdjointColligation.lean`; `NativeEulerAPFixedSourceWeylResponse.lean`; `NativeEulerAPInfiniteFixedSourceWeylResponse.lean`; `NativeEulerAPFixedSourceThetaRealizationBoundary.lean`.  Everything through the Herglotz sign law is proved.  Existence of one fixed source realizing the theta counterterm is the missing theorem. | Rank-one specialization of the matrix proposal. |
| 12 | Scalar theta/Weyl realization from one fixed source | Same fixed-source family.  The source extraction and finite theta identity were proposed, not derived. | Motivates moving from a scalar source to a multiport source, but does not show that a matrix source exists. |
| 13 | Revised fixed scalar CAP operator | Duplicate/revision of diagram 11. | Same scalar obstruction. |
| 14 | Revised scalar theta/Weyl realization | Duplicate/revision of diagram 12, with the completion region corrected. | Same scalar obstruction. |
| 15 | Further revised scalar theta/Weyl realization | Another revision of diagrams 12 and 14. | Same scalar obstruction. |

## The later source-addressed covariance branch

The later branch is formalized in:

- `NativeEEPSourceAddressedConditionalFold.lean`;
- `NativeEEPGradedConditionalFold2Cell.lean`;
- `NativeEEPConditionalFoldPositiveGreen.lean`;
- `NativeEEPConditionalFoldHermitianGreen.lean`;
- `NativeEEPConditionalFoldTwoCarrierResolution.lean`;
- `NativeEEPConditionalGreenPFNormalizationBoundary.lean`;
- `NativeEEPSourceAddressedTwoCarrierIntertwiner.lean`;
- `NativeEEPConditionalGreenEulerMellinFiniteBridge.lean`; and
- `NativeEEPEulerHatMellinCommonSourceResidual.lean`.

It proves the exact shared-fibre covariance law

\[
  \mathbb E[XY]
  =\mathbb E[X]\mathbb E[Y]
   +\mathbb E[(X-\mathbb E[X])(Y-\mathbb E[Y])],
\]

the law of total covariance, zero curvature of the graded Fold two-cell, and
a positive finite Green law.  It also proves that unrestricted same-carrier
`L²` multiplication is impossible, requiring separate evaluation and energy
carriers.

The follow-on bridge proves

\[
  \|D^{\mathrm{PF}}_{s,n}\|^2
  =20\,\mathcal G^{\mathrm{cond}}_{s,n}
   +\Delta^{\mathrm{norm}}_{s,n}.
\]

But the further equality identifying this geometric energy with the weighted
Euler--Mellin defect is packaged by
`HasFiniteConditionalGreenEulerMellinIdentification`, and Lean proves that it
is equivalent to the earlier role-separated source/occurrence energy match.
It is not a consequence of the present Fold/covariance/refinement theorems.

Therefore extracting a matrix coupling from this branch is a legitimate
finite diagnostic, but it must not be advertised as an untried conceptual
solution.  Its determinant must be calculated immediately; no new infinite
completion work is justified before that finite test passes.

## The remembered six-versus-five issue

The project already contains the coordinate mismatch recalled in the current
discussion:

\[
\mathbb C^{10}
\longrightarrow
\mathbb C^6
\longrightarrow
\mathbb C^5.
\]

- The ten coordinates are five arithmetic roles times two reciprocal/local
  channels.
- The six coordinates are the complete endpoint defects: parent, gamma,
  coarse, detail, port ordering, and exterior boundary.
- The five observations are four Hat `H¹` coordinates plus the scalar Xi
  seam.

`NativeHatCAPEndpointCohomologyObservabilityBoundary.lean` proves that no
five-coordinate linear observation is injective on the full six-dimensional
endpoint carrier and constructs an invisible nonzero detail eddy.
`NativeHatCAPCanonicalEndpointSectorExecution.lean` proves that current
primitive legality admits every six-port vector, so no universal missing
linear balance can be inferred from those rules alone.

There is also a narrower result:
`NativeCanonicalEulerEndpointSector.lean` proves that differentiated canonical
Euler Fold endpoints form a three-dimensional sector and that the five
cohomology-plus-seam observations separate that sector.  The scalar Xi seam
alone does not.

This means that "add a sixth coordinate" is not automatically the missing
theorem.  A full-carrier construction must retain all six.  A reduced
construction may use the three-dimensional canonical sector only after
proving that theta routing and refinement preserve membership in that sector.

## Decision for the current plan

The current multiport plan must remain paused at its finite audit gate.

1. Do not rebuild the old fixed block, scalar Weyl, cotangent, or metaplectic
   machinery.
2. If continuing, extract the coupling only from the later source-addressed
   covariance two-cell.
3. Retain all six endpoint coordinates unless canonical three-sector
   membership is independently preserved by the theta/refinement maps.
4. Calculate the finite matrix Schur determinant immediately.
5. If its residual is the already known Euler--Mellin energy-match predicate,
   record the route as a recombination of prior failed gates and stop.
6. Enlarge the port only if the residual names a genuinely existing,
   authenticated coordinate not already represented in the ten/six/five
   census.

The audit therefore lowers confidence that the current plan will close RH.
It remains useful as a finite equivalence/obstruction calculation, not as a
high-confidence final proof route.
