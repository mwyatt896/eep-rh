# Wave 83 Gate K1 audit — closed-form collared-Hat incidence

## Verdict

The proposed no-hardcoding refinement is compatible with the current source
tree and is the correct Gate K1 contract.

The repository already contains the algebraic representation from which the
operator should be built:

- `complexArithmeticScaleResidualCharacter` realizes the sixfold
  role/orientation character
  `zeta_6 ^ (roleDegree * occurrence.orientation)`;
- `arithmeticScaleRoleTransportCoefficient` is the quotient of target and
  source characters;
- `thetaProfileArithmeticScaleRoleTransport_occurrenceLift` proves that this
  coefficient transports a complete occurrence lift from one role to another;
- `thetaProfileArithmeticScaleRoleTransport_logShift` proves that the same
  transport commutes with the full logarithmic-scale action;
- `gradedEulerRoleField_foldPA` and `gradedEulerRoleField_foldOC` prove the two
  Fold laws occurrence-wise from degree addition and `pow_add`;
- `boundary2Integral`, `substitution1Integral`, and `substitution2Integral`
  are the exact 27-edge/24-face integral cellular maps; and
- `boundary2Integral_substitution_chainMap` proves
  `partial_2 S_2 = S_1 partial_2` before Fourier evaluation.

Therefore `J_inc` must not be a twenty-two-branch definition.  The twenty-two
occurrences belong only to the finite source of `S_2`.  `J_inc` is a natural
transformation assembled from the signed edge representation, the existing
role character, and a fixed source-to-role fibre morphism.

## What the old source injection proves

`NativeContinuousThetaCrossRoleBoundaryPort.crossRoleSourceInjection` is a
fixed linear map on the two-channel, three-role coefficient fibre.  On each
chiral channel it sends the source coordinate `q` to

```text
(i q, 0, i q).
```

Its Green calculation is exact and reusable after authentication.  It does
not currently mention an oriented AP edge, a face occurrence, the physical
phase-5 seam, `partial_2`, `S_1`, or `S_2`.  Consequently it is the candidate
fibre morphism `j_0`, not yet the authenticated occurrence operator `J_inc`.

## Closed-form construction contract

Let `C_1` be the 27-generator oriented AP edge chain, `C_2` the 24-generator
oriented face chain, `V_src` the source fibre, and `V_role` the retained
role/chiral fibre.  Define:

```text
rho_edge(q)     := signed permutation/orientation action on C_1
rho_role(q)     := diagonal role character action on V_role
j_0             := the fixed source-to-role fibre morphism
J_inc(q)        := rho_role(q) o j_0 o rho_src(q)^(-1)
```

Equivalently, on a collared occurrence, `J_inc` is the tensor/functorial
pushforward of `j_0` along the occurrence's signed orientation action.  This
definition contains no `sigma`, `tau`, Xi value, zero test, desired Green
sign, or case split over the twenty-two occurrences.

The new load-bearing theorem is:

```text
J_inc_(n+1) S_2^coll = T_role J_inc_n.
```

It must be proved from representation composition, linearity, `map_sum`,
`pow_add`, and the existing cellular chain square.  A finite replay over the
twenty-two entries may be retained only as a regression audit.

## Physical input already authenticated

The required canonical seam is not an inferred generic Hat edge.  The source
already proves:

- one exact external-belt `F` side of orientation `2` carries both traversals;
- its ordered AP word is `[-X,+X]`;
- both traversals have the same physical owner and segment;
- their exact endpoints are reversed; and
- at every substitution depth the negative path is the reverse of the
  positive path.

These facts are supplied by `CAPQECCPhysicalHBacktrack` and
`CAPQECCPhysicalHBacktrackRefinement`.  The auxiliary 15-state contact
automaton supplies a finite collared transition carrier, but no claim that
every algebraic contact is a full physical-hull collar is needed for this
specific authenticated seam.

## Gate K1 acceptance theorems

Gate K1 is complete only when Lean has all of the following, with no spectral
premise:

1. a closed-form bundled role/orientation representation;
2. an occurrence pushforward `authenticatedCrossRoleIncidence` derived from
   that representation and `j_0`;
3. identification of the phase-5 physical seam's pushforward with the old
   fibre calculation;
4. structural refinement naturality, not a 22-case proof; and
5. a finite executable comparison showing that the structural theorem agrees
   with the authenticated occurrence table.

The last item is an audit of the theorem, not its proof.

## Downstream safeguards

After K1, Gate K3 must prove that restricting to the legal collared carrier
preserves the canonical cyclic boundary/Mellin/Xi response.  It need not
preserve irrelevant ghost spectrum.

Gate K4 must be an exact decidable kernel/rank check on the finite coefficient
skeleton.  Its all-depth extension must come from a proved invariant of the
finite collared transition system, never from an unbounded enumeration.

No positive DtN/Green conclusion should be attempted until K1--K4 pass.

## Implementation result

Gate K1 is implemented in
`EEPRH/AnalyticEEP/NativeCanonicalEulerClosedFormCrossRoleIncidence.lean`
and checked by
`EEPRH/Tests/NativeCanonicalEulerClosedFormCrossRoleIncidenceAudit.lean`.

The production and focused audit targets compile successfully.  The central
theorem is
`authenticatedCrossRoleIncidence_roleTransport_naturality`, with an
operator-valued companion
`authenticatedCrossRoleIncidence_roleTransport_naturality_operator`.
`#print axioms` reports only `propext`, `Classical.choice`, and `Quot.sound`.

This closes the occurrence/role square.  It does not close Gate K2's typed
fusion with `S_2^coll`; that distinction is retained deliberately.
