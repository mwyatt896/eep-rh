# Wave 83 Gate K3 audit — physical-collar inclusion variance

## Requested gate

Gate K3 requested an invariant isometric inclusion from the exact 15-state
physical-collar contact automaton into the authenticated raw AP carrier,
followed by canonical `K_cross,n` kernel membership and preservation of the
canonical Mellin, Xi, and Weyl/Dirichlet-to-Neumann responses.

The gate was executed in isolation. Gate K4 was not entered.

## Exact finite result

The raw AP carrier forgets relative collar position. The 15-state contact
carrier does not. Two exact states expose the mismatch:

- state `5` and state `13` are distinct pointed `F/F` pairs;
- their relative control points differ;
- their complete ordered terminal AP face/orientation signatures agree.

Lean therefore proves:

```lean
theorem not_injective_physicalCollarAPSignature :
    ¬ Function.Injective physicalCollarAPSignature

theorem not_injective_of_factorsThroughRawAPSignature
    (candidate : PhysicalCollarState → Target)
    (hfactor : FactorsThroughRawAPSignature candidate) :
    ¬ Function.Injective candidate

theorem no_rawAPPhysicalCollarInclusion :
    ¬ Nonempty RawAPPhysicalCollarInclusion
```

An isometric inclusion is injective. Consequently no inclusion derived only
from the raw AP face/orientation labels can satisfy the requested Gate K3
interface. Adding arbitrary orthogonal raw-AP labels would conceal the lost
collar coordinate and would not be authenticated Hat geometry.

## What remains valid

The physical phase-5 seam is unaffected. Lean reuses the existing theorem
that its negative path is the exact reversal of its positive path through
every finite refinement depth:

```lean
theorem selectedPhysicalSeam_refinesByReversal (depth : ℕ) :
  negativeXRefinementPath depth =
    reverseDirectedWord (positiveXRefinementPath depth)
```

Thus the obstruction is not loss of physical seam reversal. It is the loss
of the additional contact-state fibre under projection to raw AP labels.

## Corrected variance

The honest target is a collared AP cover, not a raw AP subspace:

```lean
abbrev CollaredAPGenerator :=
  (OrientedFaceGenerator × OrientedFaceGenerator) × PhysicalCollarState

def includeCollarMemory (state : PhysicalCollarState) :
    CollaredAPGenerator :=
  (physicalCollarAPSignature state, state)
```

Lean proves `includeCollarMemory` injective and proves that forgetting the
collar tag recovers the raw AP signature exactly. This is the smallest
lossless correction supported by the current authenticated finite data.

## What Gate K3 did not prove

Because the requested raw inclusion is impossible, the following were not
manufactured behind structure fields or assumptions:

1. a collared substitution on `CollaredAPGenerator`;
2. its commuting square with raw AP substitution;
3. a fused `K_cross,n` on the retained-fibre carrier;
4. canonical fused-current membership in `ker K_cross,n`;
5. an isometric analytic intertwiner preserving Mellin and Xi readouts;
6. identification of the independent fixed-source Weyl/DtN response with
   the fused canonical theta response.

The corrected K3 continuation must construct these in that order. The Weyl
identification remains a separate theorem: its existence on another carrier
does not make it definitionally equal to the fused-carrier response.

## Verification

- Production module:
  `EEPRH/AnalyticEEP/NativeCanonicalEulerPhysicalCollarInclusionGate.lean`
- Focused audit:
  `EEPRH/Tests/NativeCanonicalEulerPhysicalCollarInclusionGateAudit.lean`
- Focused build: **4,084 jobs**, successful.
- Umbrella build: **4,585 jobs**, successful.
- Axiom census for every new audited theorem: only `propext` and
  `Quot.sound`.
- No project axiom, spectral parameter correction, Xi-zero premise,
  admission predicate, critical-line theorem, or RH theorem is used.

## Gate verdict

Gate K3, as originally typed, is **rejected** by an exact finite Lean
counterexample. The corrected collared-cover carrier is constructed at the
type/injectivity/projection level, but the full corrected Gate K3 remains
open. This run does not prove RH, and Gate K4 has not begun.
