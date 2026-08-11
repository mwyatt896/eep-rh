# The arithmetic--scale flux match: exact intended proof

## 1. Why this still sounds familiar

Almost every object surrounding the missing theorem has already been
constructed.

| Object | Present status |
|---|---|
| authenticated 22-occurrence CAP carrier | proved |
| 110 typed arithmetic-role faces | proved |
| 44 typed Fold cells | proved |
| linear Fold cocycle at every parameter | proved |
| positive degree-two and degree-three tensor carriers | proved |
| Fold/refinement commuting squares | proved |
| scale-facing one-cell Green identity | proved |
| Euler source-facing boundary port | proved |
| closed Euler boundary has zero source flux | proved |
| equality of the two independently constructed fluxes | not derived |

The last row is not another carrier, Fold, reservoir, or completion.  It is
the assertion that two already-correct readings are traces of one and the
same primitive conserved junction.

![The missing cross-role flux theorem](assets/eep-cross-role-flux-theorem-v1.png)

## 2. High-level physical meaning

The scale-facing ledger measures what happens when a degree-two Hat collar is
transported through one hierarchy step.  For multiplier `m` and collar state
`x`, Lean proves

\[
 \|x\|^2-\|V_mx\|^2
 =\|D_mx\|^2+\Phi_{\mathrm{scale}}(m,x),
\]

where `V_m` is the visible transported part, `D_m` is the positive retained
detail, and

\[
 \Phi_{\mathrm{scale}}(m,x)
 =2m^2(1-m^2)\|x\|^2.
\]

Independently, the arithmetic-facing ledger constructs the Euler source port
from the prime, Archimedean, pole, collar, and boundary Fold tangent.  Its
signed flux is

\[
 \Phi_{\mathrm{Euler}}(N,s)
 =\mathsf{signedGreenFlux}
   (\mathsf{canonicalEulerSourcePort}(N,s)).
\]

At a closed Euler boundary, Lean proves

\[
 \Phi_{\mathrm{Euler}}(N,s)=0.
\]

Both statements are exact.  What has not been derived is

\[
 \Phi_{\mathrm{scale}}(m(s),x_s)
 =\Phi_{\mathrm{Euler}}(N,s).
\]

The best physical analogy is two accurate flow meters.  Accuracy of each
meter does not establish equal flow unless both meters are proved to lie on
the boundary of the same conserved chamber.

![Two correct meters and the missing common junction](assets/eep-two-meters-conservation-law-v1.png)

There is also a useful circuit analogy.  The existing Fold cocycle is a
Kirchhoff current law: oriented amplitudes sum to zero at every Fold cell.
The missing theorem is a power law.  It needs a positive metric and a
constitutive connection.  Kirchhoff current balance alone does not determine
power.

## 3. What Wave 67 proved about the boundary

Define the proposed finite positive factorization by

\[
 \|x\|^2-\|V_{m(s)}x\|^2
 =\|D_{m(s)}x\|^2+\Phi_{\mathrm{Euler}}(N,s).
\]

Lean proves this is equivalent to

\[
 \Phi_{\mathrm{scale}}(m(s),x)
 =\Phi_{\mathrm{Euler}}(N,s).
\]

For a nonzero collar state at a closed Euler boundary, Lean further proves

\[
 \Phi_{\mathrm{scale}}=\Phi_{\mathrm{Euler}}
 \quad\Longleftrightarrow\quad
 \operatorname{Re}(s)=\frac12.
\]

This explains both why the desired theorem would finish the finite
critical-line gate and why it may not be inserted as a calibration rule after
assuming a zero.  It must be derived before any zero or centeredness premise
is available.

## 4. Exact construction to attempt

### Step A -- construct one common typed event complex

Define a finite event complex `CrossRoleEnergyComplex n` directly from the
authenticated CAP occurrences.  Its one-cells are not five unrelated copies
of each occurrence.  They are typed events:

\[
 p,\quad a,\quad o,\quad c=\mathsf{Fold}(a,p),\quad
 b=\mathsf{Fold}(o,c),\quad d=\text{scale detail}.
\]

The boundary of a collar event must contain its two arithmetic inputs and its
scale-detail output.  The boundary of a boundary event must contain its pole
and collar inputs and the external Euler seam.  Orientations come only from
authenticated CAP orientation and chirality.

Acceptance condition: the incidence table is fixed before introducing `s`,
`Xi`, a zero, a norm defect, or a desired sign.

### Step B -- prove it is a genuine cellular complex

Construct

\[
 \partial_2:C_2\to C_1,
 \qquad
 \partial_1:C_1\to C_0
\]

and prove

\[
 \partial_1\partial_2=0
\]

by the Fold chain rule and opposite orientations on every shared CAP edge.
This is a finite symbolic theorem over the authenticated occurrence table.

This step upgrades the existing statement "each role separately satisfies
the Fold cocycle" to "one cross-role cell has both scale and Euler exterior
traces."

### Step C -- derive the positive metric instead of declaring it

Put the Perron--Frobenius occurrence weights on the typed event cells and
define

\[
 \langle u,v\rangle_{\mathrm{CAP}}
 =\sum_e \mu(e)\,\langle u_e,v_e\rangle.
\]

Prove positivity from positive occurrence frequencies.  Define the adjoint
boundary and cross-role Laplacian from this metric:

\[
 \Delta_{\mathrm{cross}}
 =\partial\partial^*+\partial^*\partial.
\]

No coefficient may be selected from
`Phi_scale - Phi_Euler` or from a square root of a desired defect.

### Step D -- prove one finite Green identity

For the canonical finite Euler current `Z_{N,n}(s)`, prove before assuming a
zero:

\[
 \Phi_{\mathrm{scale}}(Z_{N,n}(s))
 -\Phi_{\mathrm{Euler}}(Z_{N,n}(s))
 =\|R_{N,n}(s)\|^2
   +M_{N,n+1}(s)-M_{N,n}(s).
\]

Here:

- `R` is the actual cross-role incidence residual `partial Z`, not a residual
  defined from the desired equality;
- `M` is energy stored in the authenticated hierarchy collar;
- internal arithmetic and scale seams cancel pairwise by `partial^2 = 0`.

This is the decisive new finite theorem.

### Step E -- prove the native Euler current has no interior residual

Prove

\[
 R_{N,n}(s)=0
\]

for the intrinsically constructed Euler current using only:

1. the two Fold product identities;
2. the tangent/Leibniz rule;
3. the authenticated role orientations;
4. the scale/refinement commuting square.

The already-proved linear cocycle should supply most of this step, but the
proof must occur inside the new positive common complex.  Reusing the old
five-role cocycle without proving metric compatibility is insufficient.

### Step F -- telescope and complete

Sum the finite Green identity across hierarchy levels.  Internal memory terms
cancel:

\[
 \sum_{n=0}^{L}
   \bigl(M_{n+1}-M_n\bigr)=M_{L+1}-M_0.
\]

Use the already-proved theta-tail estimates and coherent inverse-limit
completion to prove the exposed memory terms vanish or match the fixed base
normalization.  This produces the common-flux theorem for the completed
native Euler current.

### Step G -- only then apply zero closure and reflection

At a completed Euler/Xi zero, the arithmetic exterior seam closes, hence

\[
 \Phi_{\mathrm{Euler}}=0.
\]

The independently proved common-flux theorem then gives

\[
 2m(s)^2(1-m(s)^2)\|x_s\|^2=0.
\]

For a nonzero native state and positive multiplier, this forces `m(s)=1`,
equivalently `Re(s)=1/2`.  Reflection supplies the opposite orientation and
the existing native-to-Mathlib bridge gives RH.

## 5. Why the proof may fail, and what failure would mean

This is a construction attempt, not a theorem already obtained.  It can fail
at one of three finite gates:

1. no parameter-independent cross-role incidence row exists;
2. the induced metric is signed or degenerate rather than positive;
3. the native Euler current leaves a nonzero interior residual or a
   nonvanishing hierarchy-memory boundary.

Any such failure is informative.  It would show that Hat/CAP incidence alone
does not force the required arithmetic-scale conservation law.  Conversely,
passing all three gates would provide the missing non-circular finite theorem.

## 6. Lean acceptance criteria

The intended implementation must culminate in a theorem of the form

```lean
theorem nativeEuler_arithmeticScaleFluxMatch
    (cutoff depth : Nat) (point : SpectralPoint) :
    GradedArithmeticCAPFluxMatch cutoff point
      (nativeEulerCollarState cutoff depth point) := by
  -- no zero, centeredness, RH, admission, or desired-defect premise
  ...
```

Dependency audit requirements:

- no `Xi = 0` hypothesis;
- no `point.1 = 1 / 2` hypothesis;
- no forward-admission or critical-line hypothesis;
- no reservoir defined from the difference of the two fluxes;
- only authenticated Hat/CAP incidence, Fold, chirality, PF weights,
  refinement, and already-proved analytic tail estimates.

Only after this theorem exists may the existing closed-boundary theorem be
used to derive centeredness.

## 7. Execution result

The plan was executed against the authenticated project objects.  The first
three construction gates were already present rather than merely proposed:

1. the common typed event complex is the primitive Fold-by-scale prism with
   `110` role-occurrence faces and `44` Fold cells;
2. its side current is the graded-minus-uniform hierarchy motion, and its
   cellular boundary is the independently forced collar/exterior trace;
3. its occurrence realization supplies a fixed positive energy, while its
   hierarchy endpoint contributions telescope exactly.

These facts are exposed in
`NativeEulerCAPArithmeticScaleFluxMatchExecution.lean` as
`commonArithmeticScaleEventCurrent_boundary`,
`commonArithmeticScaleEventEnergy_nonnegative`, and
`commonArithmeticScaleEventMemory_telescope`.

The decisive Step D does **not** hold for this canonical positive event
energy on the whole parameter plane.  Once the Euler exterior seam closes,
the arithmetic--scale mismatch is the scale-facing signed flux

\[
  2m(s)^2\bigl(1-m(s)^2\bigr)\lVert x\rVert^2.
\]

For a nonzero state and `Re(s) > 1/2`, the multiplier satisfies `m(s) > 1`,
so this expression is strictly negative.  The independently constructed
event energy is a positive occurrence norm and is therefore nonnegative.
Lean consequently proves

\[
 \neg\bigl(
   \Phi_{\mathrm{scale}}-\Phi_{\mathrm{Euler}}
   = E_{\mathrm{event}}
 \bigr)
\]

at every strict-right closed nonzero state.  At the centered line, both sides
vanish and the identity holds.  At any closed nonzero state, the identity
implies the forward inequality `Re(s) ≤ 1/2`.

### Scientific conclusion

This execution validates the common complex, boundary formula, positive
metric, and telescoping, but refutes the proposed all-plane **positive**
finite Green identity for their canonical combination.  The obstruction is
not numerical and does not depend on a cutoff: it is an exact sign theorem.

The result does not prove that no enlarged Hat/CAP carrier can work.  It does
prove that another positive square on the existing Fold-by-scale prism cannot
be the missing signed arithmetic--scale flux.  A further construction would
need a genuinely new authenticated oriented/Krein channel or memory law and
must still avoid defining that channel from the desired critical-line
defect.
