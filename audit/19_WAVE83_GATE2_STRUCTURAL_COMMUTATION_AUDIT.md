# Wave 83 Gate K2 audit — structural AP/role commutation

## Result

The source-aware structural commutation square now compiles on the complete
authenticated pre-Fourier AP face carrier:

```text
J_role * S_2 = T_role * J_role.
```

The implementation is:

- `EEPRH/AnalyticEEP/NativeCanonicalEulerClosedFormCrossRoleStructuralCommutation.lean`;
- `EEPRH/Tests/NativeCanonicalEulerClosedFormCrossRoleStructuralCommutationAudit.lean`.

The focused audit target completed successfully in **4,083 jobs**. The
umbrella `EEPRH` target, including K1, K2, and both focused audits, completed
successfully in **4,584 jobs**.

## Exact carriers

- degree one: 27 integral oriented AP edge generators;
- degree two: 24 integral oriented AP face generators;
- coefficient profile: the complete continuous theta/CAP coefficient
  Hilbert carrier;
- source morphism: the fixed parameter-independent
  `crossRoleSourceInjectionProfileCLM`.

No AP face, sixfold orientation, CAP coefficient channel, or continuous
theta profile is collapsed.

## Exact operators

`apFaceTopologicalInflationLinear` uses the existing integral matrix
`CAPAPOrientedCellularChains.substitution2Integral`, cast entrywise from
`Z` to `C` without changing a sign or multiplicity.

For each arithmetic role,

```text
chi_role(face) = zeta_6 ^ (residualDegree(role) * face.orientation)
tau_role(child,parent) = chi_role(child) * star(chi_role(parent)).
```

`apFaceRoleTransportLinear` is not fitted: its matrix entry is exactly the
integral `S_2` coefficient times `tau_role(child,parent)`. Lean proves every
transition phase has norm one.

The source-aware natural transformation is

```text
J_role(state)(face) = chi_role(face) * j_0(state(face)).
```

## Proof mechanism

The pointwise theorem is
`apFaceCrossRoleIncidence_substitution_naturality`. It distributes the fixed
linear source morphism through the finite AP substitution sum. The only
phase cancellation is

```text
star(chi_role(parent)) * chi_role(parent) = 1.
```

Thus every integral orientation sign remains in `S_2`; there is no
spectral parameter or correction scalar available to absorb it.

The operator theorem is
`apFaceCrossRoleIncidence_substitution_naturality_operator`. The certificate
`closedFormCrossRoleStructuralK2Certificate` packages this square together
with the independent exact cellular identity

```text
partial_2 * S_2 = S_1 * partial_2
```

and unit norm of every role transition.

## Axiom audit

`#print axioms` for the pointwise theorem, operator theorem, and certificate
reports only:

```text
propext
Classical.choice
Quot.sound
```

No project axiom, Xi-zero premise, spectral parameter, admission predicate,
critical-line theorem, or RH statement occurs.

## Precise remaining boundary

This result completes the full AP structural core of Gate K2. It does not by
itself create the superscript `coll` in `S_2^coll`.

The repository has:

- the full 27-edge/24-face AP substitution and chain square;
- a finite refinement-closed algebraic contact automaton;
- the physical phase-5 seam and all-depth reversal theorem.

It does **not yet** have a theorem constructing an invariant physical
collared-Hat inclusion from that contact automaton into the 24-face AP
carrier. Therefore restricting the compiled AP square to the physical
collared carrier is the next honest gate. Treating the algebraic contact
automaton as that physical inclusion by definition would hide, rather than
prove, the required hull crosswalk.
