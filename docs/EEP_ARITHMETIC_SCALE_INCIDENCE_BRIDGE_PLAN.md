# The Arithmetic–Scale Incidence Bridge

## Execution result — Wave 41

The finite construction has now been executed symbolically.  The existing
authenticated CAP table already supplies a finite carrier with

\[
5\cdot22=110
\]

role faces and

\[
2\cdot22=44
\]

Fold cells.  Its cellular coboundary is exactly the tangent of the two native
Fold laws.  The intrinsic graded hierarchy current is a cocycle at every
spectral parameter and at every authenticated occurrence.

The Green audit rejected the original two-boundary version of the plan.
On the strict left half-plane and for a nonzero state,

\[
\Phi_{\mathrm{scale}}>0,
\qquad
\Phi_{\mathrm{Euler}}\le 0.
\]

Consequently these two independently constructed traces cannot, by
themselves, be the complete boundary of a lossless all-parameter complex.
This is a proved sign obstruction, not a failed numerical search.

The corrected local law has three boundaries:

\[
\boxed{
\Phi_{\mathrm{scale},n}-\Phi_{\mathrm{Euler},n}
=R_{n+1}-R_n.}
\tag{A}
\]

Lean now proves that (A) telescopes over every finite hierarchy interval:

\[
\sum_{n=0}^{L-1}
\bigl(\Phi_{\mathrm{scale},n}-\Phi_{\mathrm{Euler},n}\bigr)
=R_L-R_0.
\tag{B}
\]

Thus equality of the total arithmetic and scale fluxes follows exactly when
the two exterior reservoir interfaces close.  What remains is not another
telescoping argument.  It is the construction of `R_n` from an independently
authenticated source/collar incidence row.  Defining `R_n` as the cumulative
left side of (A) would be circular and is deliberately excluded.

Lean also proves the orientation forced on such a reservoir.  On the strict
left half-plane, every nonzero state has positive mismatch, so any authentic
hierarchy law must satisfy

\[
R_{n+1}>R_n.
\]

The third boundary therefore represents actual accumulated interface flux;
it cannot be replaced by a zero-labelled face.

Primary formal artifacts:

- `EEPRH/AnalyticEEP/NativeEulerCAPArithmeticScaleIncidence.lean`
- `EEPRH/Tests/NativeEulerCAPArithmeticScaleIncidenceAudit.lean`

Detailed construction plan for the missing primitive reservoir:

- `docs/EEP_PRIMITIVE_RESERVOIR_INCIDENCE_INTENDED_PROOF.md`

The sections below preserve the original two-boundary proposal as the design
that was tested.  Equations (3)--(10) must now be read with the extra
reservoir boundary in (A).

### Wave 42 execution update

The Fold-by-scale prism has now been constructed.  Its vertical side is the
graded-minus-uniform hierarchy current on the authenticated 110-face
carrier, and its boundary is the forced trace `(q * collar, q * boundary)`
at every occurrence.  The side has a canonical positive occurrence Hilbert
realization and exact finite interface telescoping.

The remaining item in this plan is no longer construction of an incidence
row.  It is an independent arithmetic tail/gluing theorem proving that this
specific positive side current closes at a completed Euler zero.  The finite
audit proves that, on a nonzero collar, its vanishing is equivalent to the
center line, so endpoint closure may not be assumed or placed in the carrier
definition.

## Intended non-circular proof

![The missing arithmetic–scale incidence bridge](figures/arithmetic_scale_incidence_bridge.png)

## 1. Exact current boundary

Two independently constructed signed ports now exist.

The graded scale port is

\[
\Gamma_{\mathrm{scale},n}(s,\psi)
=\bigl(m(s)^2W_n^{[2]}\psi,
       (1-m(s)^2)W_n^{[2]}\psi\bigr),
\]

where

\[
m(s)=\eta^{\operatorname{Re}(s)-1/2}.
\]

Its signed flux is already proved to be

\[
\Phi_{\mathrm{scale},n}(s,\psi)
=2m(s)^2(1-m(s)^2)\|\psi\|^2.
\tag{1}
\]

The Euler source port

\[
\Gamma_{\mathrm{Euler},n}(s)
\]

is independently constructed from the prime, Archimedean, pole, collar, and
outer-boundary currents.  A closed Euler boundary has

\[
\Phi_{\mathrm{Euler},n}(s)=0.
\tag{2}
\]

The executed audit proves that these cannot be the only two oriented boundary
traces of one lossless all-parameter CAP object.  A third, independently
derived reservoir boundary is required.  The target remains a chain-level
theorem rather than an arbitrary equality of scalars.

## 2. The object to construct

For every cutoff (N), depth (n), and spectral parameter (s), construct
an authenticated cross-role CAP 2-chain

\[
Q_{N,n}(s)\in C^{\mathrm{cross}}_{2,n}.
\]

The chain complex must be generated only by:

1. authenticated Hat/CAP occurrences;
2. orientation and chirality;
3. the two native Fold junctions (a\cdot p=c) and (o\cdot c=b);
4. authenticated inflation and coarsening;
5. the already-proved Fold/refinement commuting squares;
6. the independently defined Euler source coefficients.

Each generator of (C^{\mathrm{cross}}_{2,n}) is an oriented square whose
horizontal edges are arithmetic/Fold edges and whose vertical edges are
hierarchy/refinement edges.  This is the missing geometric object: a Fold
commuting square promoted from an equation into a 2-cell.

Its boundary must be computed—not declared—as

\[
\boxed{
\partial_2Q_{N,n}(s)
=\iota_{\mathrm{scale}}\Gamma_{\mathrm{scale},n}(s)
-\iota_{\mathrm{Euler}}\Gamma_{\mathrm{Euler},n}(s)
+I_{N,n}(s),}
\tag{3}
\]

where (I_{N,n}(s)) is the sum of internal oriented seams.

There must be a fixed-point-free pairing involution

\[
\tau:I_{N,n}(s)\longrightarrow I_{N,n}(s)
\]

such that every paired face has the same current and opposite orientation.
Consequently,

\[
I_{N,n}(s)=0.
\tag{4}
\]

Equations (3) and (4) are the chain-level arithmetic–scale bridge.

## 3. Why a boundary identity alone is not enough

![One authenticated conservation manifold](figures/cross_role_incidence_conservation.png)

The desired statement concerns signed energy flux, not merely equality of
formal chains.  Equip the common boundary carrier with the already-defined
Green form

\[
\Phi(v,q)=2\operatorname{Re}\langle v,q\rangle.
\]

The primitive cross-role incidence map must induce a local colligation

\[
U_{N,n}(s):
H_{\mathrm{in},n}\oplus B_{\mathrm{Euler},n}
\longrightarrow
H_{\mathrm{vis},n}\oplus K_{\mathrm{detail},n}
\oplus B_{\mathrm{scale},n}
\]

whose matrix is obtained from normalized oriented incidence.  The local
theorem to prove is the finite (J)-unitarity identity

\[
\boxed{U_{N,n}(s)^*J_{\mathrm{out}}U_{N,n}(s)=J_{\mathrm{in}}.}
\tag{5}
\]

Equivalently,

\[
\|x\|^2+\|\Gamma_{\mathrm{Euler,in}}x\|^2
=\|T_sx\|^2+\|D_sx\|^2
+\|\Gamma_{\mathrm{scale,out}}x\|^2.
\tag{6}
\]

The matrix in (5) must be a signed permutation/partial isometry arising from
the incidence pairing and the authenticated occurrence normalization.  It
may not be chosen by taking a square root of a desired residual.

Applying the Green form to (3), using (4) and (5), gives the finite flux law

\[
\boxed{
\Phi_{\mathrm{scale},n}(s,\psi_{N,n}(s))
=\Phi_{\mathrm{Euler},n}(s).}
\tag{7}
\]

This is the theorem presently named conceptually by
`GradedArithmeticCAPFluxMatch`, now derived from one common incidence object.

## 4. Construction of the intrinsic chain

The chain (Q_{N,n}(s)) is to be assembled in four layers.

### 4.1 Source layer

Insert the already-defined finite Euler currents:

\[
p_N(s),\quad a_N(s),\quad o_N(s).
\]

No zero or critical-line hypothesis is used.

### 4.2 Fold layer

Use the native EEP products to form

\[
c_N(s)=a_N(s)\cdot p_N(s),
\qquad
b_N(s)=o_N(s)\cdot c_N(s).
\]

The Fold layer authenticates the horizontal faces of each 2-cell.

### 4.3 Scale layer

Use the forced degree connection

\[
(1,1,1,2,3)
\]

on ((p,a,o,c,b)).  The already-proved commuting squares

\[
W^{[2]}(a\cdot p)=(Wa)\cdot(Wp),
\]

\[
W^{[3]}(o\cdot c)=(Wo)\cdot(W^{[2]}c)
\]

authenticate the vertical faces.

### 4.4 Orientation layer

Orient the cells using CAP face orientation and Hat chirality.  Every internal
face shared by two cells receives opposite signs.  The only unpaired faces
must be exactly the Euler source boundary and the graded scale boundary.

The decisive finite verification is therefore an exhaustive symbolic
boundary calculation over the authenticated occurrence types—not a numerical
sample and not a large generated frontier.

## 5. Refinement and global completion

Define a 2-chain refinement

\[
\mathcal W_{2,n}:C^{\mathrm{cross}}_{2,n}
\longrightarrow C^{\mathrm{cross}}_{2,n+1}
\]

and prove the chain-map identity

\[
\partial_2\mathcal W_{2,n}
=\mathcal W_{1,n}\partial_2.
\tag{8}
\]

Prove coherence of the intrinsic chains:

\[
Q_{N,n+1}(s)=\mathcal W_{2,n}Q_{N,n}(s).
\tag{9}
\]

Summing (6) over an inflated patch cancels all paired internal faces.  Only
the two external traces remain.  The finite identity therefore survives at
every depth.

The existing isometric completion machinery can then be applied to obtain

\[
Q_N(s)=\varinjlim_n Q_{N,n}(s)
\]

and

\[
\Phi_{\mathrm{scale}}(s,\psi_N(s))
=\Phi_{\mathrm{Euler}}(s).
\tag{10}
\]

Finally take the already-controlled Euler cutoff limit (N\to\infty).

## 6. Critical-line consequence

At an intrinsic Xi zero, the Euler port is closed, so

\[
\Phi_{\mathrm{Euler}}(s)=0.
\]

Equation (10) then gives

\[
\Phi_{\mathrm{scale}}(s,\psi_s)=0.
\]

The proved scale-flux formula (1) gives

\[
2m(s)^2(1-m(s)^2)\|\psi_s\|^2=0.
\]

For the already-required nonzero Mellin witness and positive hierarchy
multiplier,

\[
m(s)=1.
\]

Since

\[
m(s)=\eta^{\operatorname{Re}(s)-1/2},\qquad \eta>1,
\]

this implies

\[
\operatorname{Re}(s)=\frac12.
\]

Reflection remains a compatible second derivation, but the exact flux match
already yields equality rather than only one half-plane inequality.

## 7. Lean implementation plan

### Phase A — common chain carrier

Create `NativeEulerCAPArithmeticScaleIncidence.lean` with:

```lean
inductive CrossRoleBoundaryKind
  | eulerSource
  | gradedScale
  | internal

structure OrientedCrossRoleFace where
  occurrence : AuthenticatedCAPOccurrence
  role : EulerCAPRole
  boundaryKind : CrossRoleBoundaryKind
  orientation : Orientation

structure CrossRoleCAPCell where
  faces : FiniteSignedChain OrientedCrossRoleFace
  authenticated : CellAuthenticated faces
```

Define `boundary₂` and prove `boundary₁_boundary₂ = 0`.

### Phase B — intrinsic Euler 2-chain

Define

```lean
def intrinsicEulerCrossRoleChain
    (cutoff depth : ℕ) (point : SpectralPoint) :
    CrossRoleCAPChain₂
```

from source coefficients, Fold, graded refinement, and orientations only.

### Phase C — two-trace boundary theorem

Prove

```lean
theorem boundary_intrinsicEulerCrossRoleChain :
  boundary₂ (intrinsicEulerCrossRoleChain cutoff depth point) =
    embedScalePort (intrinsicGradedScalePort cutoff depth point) -
    embedEulerPort (canonicalEulerSourcePort cutoff point)
```

by finite symbolic cancellation of authenticated internal faces.

### Phase D — local Green theorem

Construct the incidence colligation and prove

```lean
theorem crossRoleColligation_J_unitary :
  adjoint U * Jout * U = Jin
```

by an explicit finite matrix identity.

Then derive

```lean
theorem primitive_gradedArithmeticCAPFluxMatch :
  GradedArithmeticCAPFluxMatch cutoff point
    (intrinsicDegreeTwoEulerState cutoff depth point)
```

without a boundary-zero hypothesis.

### Phase E — refinement and completion

Prove chain-map covariance, finite telescoping, completion, and cutoff
convergence.  Reuse the existing graded connection and analytic completion
modules rather than rebuilding them.

### Phase F — final deduction and audit

Combine the derived flux match with:

1. Euler-source closure at an intrinsic Xi zero;
2. nonzeroness of the intrinsic Mellin witness;
3. positivity of the hierarchy multiplier;
4. `hierarchyMultiplier_eq_one_iff_centered`.

The audit must print the axioms of every load-bearing theorem and reject any
dependency on admission, centeredness, a half-plane predicate, a zero
location, RH, or a manufactured norm residual.

## 8. Non-circular acceptance tests

The proposed proof passes only if all of the following hold.

| Test | Requirement |
|---|---|
| Construction order | (Q_{N,n}(s)) exists before any zero is assumed |
| Primitive data | Only authenticated Hat/CAP occurrences and existing Euler coefficients |
| Boundary extraction | Both ports are computed by `boundary₂`; neither is inserted as a premise |
| Internal cancellation | A fixed-point-free orientation-reversing pairing is proved |
| Green identity | (J)-unitarity is an explicit finite incidence-matrix calculation |
| Positivity | Detail energy is the norm of explicit coordinates |
| Scale law | Uses the already-proved degrees `(1,1,1,2,3)` |
| Refinement | `boundary` commutes with authenticated inflation |
| Completion | Follows from proved isometries and convergence |
| Final theorem | No RH-equivalent hypothesis is present |

## 9. Exact scientific fork

There are two legitimate outcomes.

1. **Construction succeeds.**  The Fold/refinement squares are authenticated
   CAP 2-cells, their incidence colligation is (J)-unitary, and both ports
   are genuine boundary traces.  The arithmetic/scale flux match follows.
2. **Construction fails.**  The existing Hat/CAP occurrence data do not
   contain the required cross-role 2-cells or their normalized incidence
   matrix is not (J)-unitary.  Then the desired match is an additional EEP
   rule rather than a theorem of the present primitive rules.

This fork is the correct place to test the physical intuition.  Aperiodicity
and local seam cancellation make the construction plausible, but the proof
must show that the arithmetic and hierarchy gauges are attached to the same
lossless tiled manifold.
