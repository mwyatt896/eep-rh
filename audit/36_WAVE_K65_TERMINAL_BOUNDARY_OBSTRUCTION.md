# Wave K6.5 terminal boundary audit

## Verdict

Wave K6.5 does not close a premise-free Riemann-hypothesis theorem.  It
closes the entire suffix from one exact source-aware boundary-completion
statement and proves that the tempting bare-completed-bulk shortcut is
invalid.

The exact remaining theorem is:

```lean
HasK65SourceAwareMixedMetricBoundaryCompletion
```

It states that the finite positive K6.4 mixed-metric energies converge to
the scalar physical Fold/return Green boundary at every native Xi zero.
Every approximant retains all three terms of the fused current:

```text
Duhamel defect energy
+ affine theta-source norm
- authenticated source/normal Green correlation.
```

No constructor of this proposition exists.

## Why the proposed shortcut fails

K6.4's completed physical energy is definitionally the older completed
Duhamel bulk:

```lean
canonicalK64CompletedPhysicalEnergy_eq_duhamelCompletedBulk
```

The new theorem

```lean
k65BareIdentification_iff_duhamelPhysicalStokesClosure
```

proves that equating this bare norm square directly with the physical
Fold/return boundary is exactly equivalent to
`HasCanonicalXiZeroDuhamelPhysicalStokesClosure`.

The earlier compiled mixed-trace firewall proves that this closure cannot
hold at any actual native Xi zero.  It would force the complete Duhamel
memory to vanish, turn the nonzero theta mode into a periodic decaying mode,
and hence force that mode to be zero.  K6.5 packages the consequence as:

```lean
not_k65BareCompletedDuhamelBoundaryIdentification_of_nativeXiZero
```

Thus the failure is mathematical, not an elaboration or build problem.

## The checked terminal suffix

Assuming the honest source-aware completion, Lean proves:

- `carrierPhysicalRoleScaleIncidenceGreenPairing_nonnegative_of_k65`;
- `everyZero_colouredGreen_nonnegative_of_k65`;
- `nativeXiCriticalLineLaw_of_k65`; and
- `eep_riemannHypothesis_of_k65`.

The reflection and native/classical Xi agreement portions are therefore
complete.  The sole remaining gap is the primitive incidence proof of the
source-aware mixed-metric boundary limit.

## Files

- `EEPRH/AnalyticEEP/NativeCanonicalEulerCollaredAPCriticalLineK65.lean`
- `EEPRH/Tests/NativeCanonicalEulerCollaredAPCriticalLineK65Audit.lean`

## Focused verification

- production target: 4,150 jobs;
- focused audit target: 4,151 jobs;
- all seven printed load-bearing declarations use exactly `propext`,
  `Classical.choice`, and `Quot.sound`;
- no `sorry`, `admit`, project axiom, or `native_decide` occurs in either new
  source.

- complete `EEPRH` umbrella target: 4,621 jobs.
