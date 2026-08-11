# Manuscript-to-Lean alignment review

## Scope

This review compares the complete text of
`The_Riemann_Hypothesis_and_the_Einstein_Extension_Plane.docx` with the
audited Lean interfaces.  The manuscript was read in full.  It is treated as
an exposition of intended meaning; Lean source remains authoritative about
what is proved.

## Executive finding

The current manuscript is, in its decisive abstract, Section 3, and
conclusion language, a **conditional reduction**, not a claim that Lean has
already proved RH without a premise.  It explicitly says that:

- the formal development reduces RH to `EEPForwardAdmission`;
- `EEPForwardAdmission` is equivalent to `NativeXiCriticalLineLaw`;
- choice selects a completion only after the relevant fibre is proved
  nonempty; and
- forward admission is the substantive closing proposition that must be
  supplied.

That is consistent with the formal census.  No Lean theorem has closed type
`RiemannHypothesis`; every terminal theorem consumes a mathematical premise.

## Exact paper-facing chain

The manuscript's Section 3.3 defines forward admission by the norm inequality

```text
native Xi zero -> norm(weighted forward transfer of the Mellin mode)
                  <= norm(the Mellin mode).
```

It then states the closing proposition as equation (3.11) and the Lean chain
as equation (3.13).  Equation (3.14) explicitly records that forward admission
is equivalent to the native critical-line law.

The corresponding Lean declarations are:

- `NativeAnalyticEEPBoundaryFirewall.EEPForwardAdmission`;
- `NativeAnalyticEEPBoundaryFirewall.eepForwardAdmission_iff_criticalLine`;
- `NativeAnalyticEEPBoundaryFirewall.riemannHypothesis_of_eepForwardAdmission`.

The first is a `Prop`; the second is an equivalence; the third takes an
explicit inhabitant of the first.  No audited constructor supplies that
inhabitant from weaker authenticated Hat/CAP premises.

## What Section 3.4 proves and what it does not

The source-level CAP split is real and unconditional:

- `eulerCAPCurrent` is constructed from the intrinsic Euler source cells;
- its first reciprocal component is the completed outer/Xi boundary action;
- its second reciprocal component is the source Mellin mode;
- a zero outer boundary therefore annihilates the first component; and
- the second component remains nonzero.

This is represented by
`xiZero_annihilates_expandingCAP` and
`xiZero_preserves_nonzero_contractingCAP` in
`NativeEulerCAPClosingRoute.lean`.

The same module also proves the crucial separation that prevents this split
from completing RH by itself: reciprocal CAP substitution and the
parameter-weighted Mellin transfer are different operators.  At a
hypothetical strict-right zero their actions on the nonzero Mellin mode cannot
be identified.  The paper-facing equation (3.22) is packaged as
`PaperDirectCAPToAdmission`, and Lean proves

```text
PaperDirectCAPToAdmission <-> EEPForwardAdmission
PaperDirectCAPToAdmission <-> NativeXiCriticalLineLaw.
```

Thus equations (3.17)--(3.21) are unconditional constructions and identities;
equation (3.22) is the remaining RH-strength admission law.

## Choice

The manuscript's treatment of choice matches the audited logical boundary.
`Classical.choice` can choose a member of an admitted completion fibre only
after nonemptiness is supplied.  In Lean,
`EveryZeroHasForwardAdmissibleCompletion` is itself equivalent to
`EEPForwardAdmission`.  Choice therefore does not prove admission,
nonemptiness, scale compatibility, or the critical-line law.

## Potentially ambiguous wording

Several phrases can sound stronger when read apart from the surrounding
qualification, notably “equations (3.15)--(3.22) give the exact closing route”
and “the direct CAP-to-admission theorem.”  The manuscript corrects that
impression later by saying “once supplied” and by directing reviewers to
verify that the last law does not import RH.  Publication language should
continue to call this an exact conditional reduction unless an independent
constructor of `EEPForwardAdmission` is added.

## Alignment verdict

The manuscript's carefully qualified result matches verdict category 2:
a substantial unconditional EEP/Hat/CAP and native-Xi construction plus an
exact conditional reduction to RH.  It would conflict with the Lean source
only if presented externally as an already completed unconditional proof.
