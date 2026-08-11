# The final finite Green--Stokes proof blueprint

**Checkpoint:** 9 August 2026  
**Status:** the corrected carrier, its algebraic collar trace, and the entire
critical-line/RH suffix are formalized.  The first proposed positive finite
cell has now been constructed and checked in Lean.  The check proves that its
ordinary occurrence detail is identically zero, so that block-diagonal cell
cannot supply the required cross-role Green energy.  A genuinely cross-role,
scale-aware positive CAP connection remains to be constructed and derived
from authenticated physical incidence.

## 1. Executive answer

The project does **not** need another abstract Green theory, another Mellin
construction, or another conditional RH reduction. Those parts already
exist.  It did need an adversarial finite compatibility calculation on the
corrected typed carrier.  That calculation has now been executed.

The outcome is decisive.  The honest normalized occurrence packet is already
in the range of the existing within-role occurrence lift:

\[
P J_N = \text{parent}_N,
\qquad
d_N=J_N-WPJ_N=0.
\]

Consequently the previously proposed energy
\(Q_N=\lVert d_N\rVert^2\) is exactly zero at every depth.  This is not a
compiler artifact: it follows because the existing positive conditional
expectation is block diagonal in `(Euler role, parent)`, while the corrected
Green boundary compares two *different* roles, the scale/collar port and the
boundary-return port.

Lean also proves a finite local countermodel with

\[
C=-1,\qquad B=0,\qquad m=2,
\qquad
D=2m(1-m)\lVert C\rVert^2-2\lVert B\rVert^2=-4.
\]

Thus Fold, addition, positive scale, phase-5 ownership, and algebraic
refinement do not by themselves imply \(D\ge0\).  The next valid object must
be a positive connection whose incidence matrix genuinely mixes the two
authenticated role/scale ports and is fixed before any parameter or Xi zero
is inspected.

That object must simultaneously remember:

1. a legal placed Hat/CAP collar occurrence;
2. its directed AP side and refinement address;
3. its Euler role (`prime`, `gamma`, `pole`, `collar`, or `boundary`);
4. whether the middle traversal is the scale port or the boundary-return
   port;
5. the value read from the normalized canonical Euler carrier; and
6. the positive CAP occurrence metric used to measure its detail energy.

The decisive theorem must be proved on a finite patch before a Xi zero or a
critical-line statement is assumed:

\[
\boxed{
D_N(s)=Q_N(s)+E_{\Xi,N}(s)+\Phi_{N+1}(s)-\Phi_N(s),
\qquad Q_N(s)\ge 0.
}
\]

Here:

- \(D_N\) is the already-defined corrected role/scale Green boundary flux;
- \(Q_N\) is a sum of independently defined squared CAP detail norms;
- \(E_{\Xi,N}\) is the exposed exterior seam, derived from the canonical
  boundary readout; and
- \(\Phi_{N+1}-\Phi_N\) is stored collar energy passed between adjacent
  hierarchy levels.

If this identity is obtained from the primitive incidence and positive metric,
the remaining proof is composition of existing theorems. If the finite
coefficient calculation leaves an indefinite interior term, this particular
collar construction does not establish RH.

![Completed versus missing](visuals/physical_coloured_green_bridge/03_completed_vs_missing.png)

![Executed finite acceptance test](visuals/physical_coloured_green_bridge/05_finite_green_stokes_execution_result.png)

## 2. What is completely done

| Layer | Formal result | Status |
|---|---|---|
| Canonical source | One tile-native Euler source with all five roles | Done |
| All-depth carrier | Normalized decoding recovers the same legal source at every depth | Done |
| Analytic readouts | Mellin mode and native Xi boundary are projections of that carrier | Done |
| Fold differential | The corrected finite scale tangent is legal and same-current | Done |
| Signed Green ports | Scale and boundary-return fluxes are constructed | Done |
| Corrected defect | \(D=2m(1-m)\lVert C\rVert^2-2\lVert B\rVert^2\) | Done |
| AP algebra | Ordered words, integral chain, and substitution chain map | Done |
| Algebraic collar | Phase-5 109-term ownership and 15-state persistent seam | Done algebraically |
| Same-current role trace | The scale and return occurrences read \(C\) and \(B\) at every normalized depth | Done algebraically |
| Honest occurrence lift | Normalized tile current lifted through all authenticated children | Done |
| Ordinary occurrence projection | Recovers its parent exactly | Done |
| Ordinary occurrence detail | \(J_N-WPJ_N=0\) at every depth | Done; rules out this candidate energy |
| Local positivity implication | Fold + addition + phase-5 incidence imply \(D\ge0\) | Proved false by a finite countermodel |
| Nondegeneracy | At a native Xi zero, the collar mode is nonzero | Done |
| One-sided deduction | \(D\ge0\) at a Xi zero implies \(m\le1\), hence \(\sigma\le1/2\) | Done |
| Reflection | The reflected zero gives \(\sigma\ge1/2\) | Done |
| Terminal reduction | Native critical-line law implies Mathlib `RiemannHypothesis` | Done |

The last four rows are why the analytic suffix should not be rebuilt.
Supplying the finite positive identity automatically feeds the existing
machine-checked route.

## 3. What is still missing

There are two closely coupled finite obligations.

### 3.1 Physical collar crosswalk

The project has an exact pointed-polygon recurrence for the selected phase-5
F/H seam. It has not yet proved that this recurrence is the same legal
collared Hat/fractile occurrence represented by the ordered AP edge word.

The required construction must inhabit, or replace by a stronger theorem,
the current physical-crosswalk interface. It must prove:

- the seed pair occurs in a legal finite Hat/CAP patch;
- the two chosen sides have compatible interiors and opposite orientations;
- the physical collar remains legal after refinement;
- the finite 15-state recurrence agrees with the full ordered AP edge
  substitution; and
- forgetting the collar labels returns a legal Hat hierarchy.

This layer may use an explicit EEP collar convention, but it may not mention
Mellin parameters, Xi zeros, Green signs, or RH.

### 3.2 The first positive one-cell candidate has been rejected

The project proves a generic positive occurrence decomposition, and the
normalized canonical current has now been inserted into it.  For the genuine
oriented occurrence lift, however,

For one finite collar at depth \(N\), the actual occurrence state

\[
J_N\in\mathcal H_{\mathrm{occ}}
\]

has been constructed from the normalized canonical source and the
authenticated occurrence table.  The existing isometric occurrence lift
\(W\) and its adjoint conditional expectation \(P=W^*\) satisfy

\[
d_N=J_N-WPJ_N=0,
\qquad
Q_N=\lVert d_N\rVert^2=0.
\]

Therefore the ordinary conditional expectation cannot be the missing
positive energy.  The replacement must contain authenticated *off-diagonal*
role/scale incidence.  Concretely, it must construct a fixed finite boundary
operator \(\partial_{rs,N}\) from physical collared cells, with entries that
join the scale/collar occurrence to the boundary-return occurrence.  Its
positive energy is then defined independently by

\[
Q^{rs}_N(s)=\lVert\partial_{rs,N}J_N(s)\rVert^2\ge0.
\]

Only after that definition is fixed may one prove the Green--Stokes
factorization

\[
D_N(s)=Q^{rs}_N(s)+E_{\Xi,N}(s)+\Phi_{N+1}(s)-\Phi_N(s).
\]

Defining \(\partial_{rs,N}\) from the desired defect, or merely declaring
this identity as a field, would be circular.  Its matrix entries must come
from the physical cross-role cell incidence and its positive metric.

## 4. The exact intended Lean construction

![Final finite construction](visuals/physical_coloured_green_bridge/04_final_finite_green_stokes_construction.png)

### Step A -- One dependent physical cell type

Create `NativeCanonicalEulerPhysicalColouredGreenCell.lean`.

The central type should bind geometry, role, current, and metric together:

```lean
structure CanonicalPhysicalColouredGreenCell
    (sigma tau : ℝ) (depth : ℕ) where
  occurrence      : EEPPhysicalCollaredOccurrence
  carrier         : CanonicalEulerTileCarrier sigma tau
  sourceValue     : PhaseScalar
  source_eq       : sourceValue =
    normalizedSourceAt carrier depth
      occurrence.eulerRole occurrence.channel
  positiveValue   : XiPhasePositiveHilbert
  positive_eq     : positiveValue =
    xiPhasePositiveEmbedding (encode sourceValue)
  physicalLegal   : PhysicalCollarLegal occurrence
  refineCoherent  : PhysicalCollarRefines occurrence
```

The exact field names may change, but the dependency direction must not:
role and current are read from the placed cell; they are not freely supplied
afterward.

### Step B -- Assemble the finite occurrence packet

Define

```lean
def canonicalPhysicalOccurrenceState
    (carrier : CanonicalEulerTileCarrier sigma tau)
    (depth : ℕ) : AuthenticatedEulerOccurrenceHilbert
```

by summing the positive embeddings over the authenticated physical
occurrences. Prove that its parent projection is the existing normalized
five-role carrier:

```lean
theorem canonicalPhysicalOccurrenceState_parent :
  authenticatedOccurrenceP
      (canonicalPhysicalOccurrenceState carrier depth) =
    canonicalPhysicalParentState carrier depth
```

and that refinement commutes with the construction.

### Step C -- Executed and rejected: the old positive orthogonal split

The canonical detail supplied by the existing projection has now been
defined and evaluated:

```lean
def canonicalPhysicalDetail carrier depth :=
  canonicalPhysicalOccurrenceState carrier depth -
    authenticatedOccurrenceW
      (authenticatedOccurrenceP
        (canonicalPhysicalOccurrenceState carrier depth))

def canonicalPhysicalBulkEnergy carrier depth :=
  ‖canonicalPhysicalDetail carrier depth‖ ^ 2
```

Lean proves:

```lean
theorem canonicalPhysicalBulkEnergy_nonnegative :
  0 ≤ canonicalPhysicalBulkEnergy carrier depth

theorem canonicalPhysicalBulkEnergy_eq_zero :
  canonicalPhysicalBulkEnergy carrier depth = 0
```

This definition passes the non-circularity test, but it is too conservative:
the block-diagonal projection sees no cross-role mismatch.  It is therefore
retained as an acceptance result, not used as the Green bulk energy.

### Step C2 -- Construct the actual cross-role positive connection

Construct, before using `sigma`, `tau`, `nativeXiEEP`, or a desired sign:

```lean
def canonicalRoleScaleBoundary
    (depth : ℕ) :
    PhysicalRoleScaleCell depth → PhysicalRoleScaleSeam depth → ℤ

def canonicalRoleScalePositiveConnection
    (depth : ℕ) :
    AuthenticatedEulerOccurrenceHilbert →
      PhysicalRoleScaleEnergyHilbert depth

def canonicalRoleScaleBulkEnergy carrier depth :=
  ‖canonicalRoleScalePositiveConnection depth
      (canonicalPhysicalOccurrenceState carrier depth)‖ ^ 2
```

The boundary matrix must be derived from the physical phase-5 collar
crosswalk, preserve refinement, and have the scale/collar--boundary-return
off-diagonal entries which the old projector lacks.  Positivity must follow
from the codomain Hilbert norm, while the comparison with `D` is a subsequent
finite theorem.

### Step D -- Derive the boundary traces cell-by-cell

Define physical left and right traces from the collared occurrence boundary
map. Prove four finite facts:

1. an internal side is shared by exactly two cells;
2. the two induced orientations are opposite;
3. both sides carry the same Hilbert current before orientation reversal;
4. source-address and role colour are preserved under the gluing.

These give genuine pairwise cancellation of internal signed Green flux. The
two exceptional middle traversals remain visible because one is coloured
`scale` and the other `boundaryReturn`.

The decisive identification is:

```lean
theorem canonicalPhysicalBoundaryPairing_eq_correctedMismatch :
  physicalBoundaryPairing carrier depth =
    correctedBoundaryScaleFluxMismatch carrier
```

This is where the phase-5 crosswalk, the five Euler roles, the Fold tangent,
and the positive metric finally meet.

### Step E -- Prove one finite Green--Stokes identity

Instantiate the existing `AugmentedGreenCell` with the physical occurrence
state, its coarse projection, its detail, and its two authenticated boundary
ports. Prove `IsConservative` by the Pythagorean identity and the finite
incidence trace calculation.

Summing the cells gives:

```lean
theorem finiteCanonicalPhysicalColouredGreenStokes
    (carrier : CanonicalEulerTileCarrier sigma tau)
    (depth : ℕ) :
  correctedBoundaryScaleFluxMismatch carrier =
    canonicalPhysicalBulkEnergy carrier depth +
    canonicalPhysicalExteriorXiTerm carrier depth +
    canonicalPhysicalStorage carrier (depth + 1) -
    canonicalPhysicalStorage carrier depth
```

The exterior term must be defined directly from the exposed physical
boundary trace and then proved equal to the existing native-Xi boundary
mode. It cannot be defined as the difference needed to make the equation
true.

### Step F -- Run the finite acceptance test

Expand the one-cell theorem using only:

- the 109-term owner table;
- the 15-state refinement recurrence;
- the five-role source equations \(C=WM\) and \(B=N+C\);
- the AP boundary/substitution chain map;
- orientation and chirality; and
- the independently defined positive metric.

No Xi zero is used here.

The test passes only if the non-boundary remainder is exactly the detail Gram
sum \(Q_N\ge0\). If a sign-indefinite interior term remains, the proof stops
at this finite gate.

### Step G -- Telescope and complete

Once Step E holds, reuse the existing generic telescoping theorem:

\[
\sum_{n<N}(\Phi_{n+1}-\Phi_n)=\Phi_N-\Phi_0.
\]

Use normalized carrier recovery to keep the source fixed, and reuse the
existing theta/CAP tail theorems to show that the exposed cutoff tails tend
to zero. At a native Xi zero, the exterior boundary mode is zero. Therefore

\[
D(s)=\lim_N Q_N(s)\ge0.
\]

Equivalently, construct the already-defined interface
`CanonicalEulerPositiveGreenApproximation` with:

```lean
bulkEnergy := canonicalPhysicalBulkEnergy
error := canonicalPhysicalExteriorXiTerm + cutoffTail
```

where both right-hand objects were independently defined before the final
identity.

### Step H -- Invoke the already-proved suffix

At a native Xi zero, Lean already has

\[
D(s)=2m(s)(1-m(s))\lVert C_s\rVert^2.
\]

It also proves \(m(s)>0\) and \(C_s\ne0\). Hence \(D(s)\ge0\) implies
\(m(s)\le1\), which is equivalent to \(\operatorname{Re}(s)\le1/2\).

Apply the same theorem to the reflected zero to obtain
\(\operatorname{Re}(s)\ge1/2\). Thus every nontrivial zero lies on the
critical line, and the existing native-to-Mathlib bridge yields RH.

The desired terminal code shape is:

```lean
theorem canonicalEulerPositiveGreenApproximation :
    CanonicalEulerPositiveGreenApproximation := by
  -- constructed from Steps A--G

theorem eep_riemannHypothesis : RiemannHypothesis :=
  riemannHypothesis_of_finitePhysicalColouredGreen
    canonicalEulerPositiveGreenApproximation
```

No project hypothesis may appear in the type of either theorem.

## 5. Why this is different from the earlier Green work

The earlier modules prove the ingredients, but on interfaces that could be
instantiated by different implicit carriers:

- abstract conditional expectation proves a positive detail norm;
- signed Green theory proves oriented boundary accounting;
- AP theory proves linear chain cancellation;
- theta/CAP completion proves analytic tails;
- Euler--Mellin theory proves the canonical analytic readouts.

The corrected carrier now fixes the old ambiguity. The remaining theorem is
the commutative square

\[
\begin{array}{ccc}
\text{physical canonical occurrence state}
&\xrightarrow{\text{positive Hilbert split}}&
\text{detail energy}\\
\downarrow\text{boundary trace}&&\downarrow\text{finite incidence sum}\\
\text{role/scale coloured ports}
&\xrightarrow{\text{Green pairing}}&
\text{corrected Euler--Mellin flux}.
\end{array}
\]

Previously the four corners existed separately. The new proof must show that
this square commutes on the same physical current.

## 6. Physical analogy

Picture a nested tiled hydraulic network.

- The canonical Euler current is the water entering the network.
- The conditional expectation is the coarse pipe visible at the next scale.
- The orthogonal detail is water circulating in smaller tile-level eddies.
- \(Q_N\) is the ordinary positive kinetic energy stored in those eddies.
- Internal shared edges are pipe joints: the flow leaving one cell enters
  its neighbour with the opposite orientation, so those readings cancel.
- The scale port measures energy passed to the next collar.
- The boundary-return port measures energy returned through the exterior Xi
  seam.

The missing finite theorem says that the meter difference at the exterior is
exactly accounted for by positive internal eddy energy plus stored energy
moving between adjacent collars. At a Xi zero the exterior gate is closed;
after completion no tail leaks to infinity. The remaining meter reading must
therefore be nonnegative.

## 7. Acceptance and failure conditions

The construction counts as the missing proof only if:

- the physical collar is derived from legal tiling rules;
- all arithmetic values come from one corrected canonical carrier;
- \(Q_N\) is defined before the target identity;
- the finite identity is proved before assuming a zero;
- the external term is visibly a canonical boundary trace;
- tail convergence is independent of zero location; and
- the final RH theorem has no project premise.

It fails if:

- the physical crosswalk is supplied as an unproved field;
- role colours are attached freely after constructing the geometry;
- `error` is defined as `D - bulkEnergy`;
- positivity is assumed only at Xi zeros;
- the coefficient calculation uses \(m\le1\); or
- an indefinite interior term survives the finite reduction.

## 8. Recommended implementation order

1. Construct and test the physical collar crosswalk.
2. Lift `hasPhase5SameCurrentRoleScaleTrace` across that crosswalk.
3. Build the canonical occurrence Hilbert state. **Done.**
4. Test the existing orthogonal split. **Done: its detail is identically
   zero, so this route is rejected.**
5. Derive the off-diagonal role/scale boundary matrix from the physical
   collar incidence, with no parameter or Xi input.
6. Define its positive Hilbert energy and prove refinement covariance.
7. Prove the physical boundary trace equals the corrected coloured ports.
8. Prove the one-cell identity and run the finite symbolic factorization.
9. Stop immediately if the factorization is indefinite.
10. If it passes, telescope and instantiate
   `CanonicalEulerPositiveGreenApproximation`.
11. Export the premise-free critical-line and RH theorems.

This order keeps the only research-strength calculation finite and visible.
It also explains why the project feels close: the normalized current,
ordinary occurrence lift, generic telescoping algebra, analytic tails, and
the entire terminal suffix are already present.  The execution has made the
remaining compatibility more precise, but not smaller by terminology: the
project still needs a physical crosswalk and an independently derived
off-diagonal positive role/scale connection.  Until those are constructed,
the finite sign theorem and unconditional RH theorem are not proved.
