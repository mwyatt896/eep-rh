# Intended proof: a geometric cross-role AP connection

## 1. Why this sounds as though it was already done

Three substantial constructions already exist:

1. **Arithmetic role mixing at a Fold junction.**  The five roles
   `prime`, `Archimedean`, `pole`, `collar`, and `boundary` satisfy the two
   native Fold relations.  Their tangent complex and its role-mixing
   incidence are proved.
2. **Geometric AP refinement.**  The CAP/AP face substitution is a proved
   chain map.  It refines genuine Hat/CAP faces and edges.
3. **Scale memory.**  The difference between uniform hierarchy motion and
   Fold-graded hierarchy motion is retained as a reservoir side whose
   boundary is the collar/exterior trace.

What was not previously present is a single rule assigning the first
construction to the individual oriented seams of the second construction.
The current role-indexed AP lift is

\[
   C_\bullet^{\mathrm{AP}}\otimes R,
   \qquad
   R=\operatorname{span}\{p,a,o,c,b\},
\]

with boundary

\[
   \partial_{\mathrm{old}}=\partial_{\mathrm{AP}}\otimes I_R.
\]

It therefore transports five parallel copies of the AP geometry.  It never
changes `prime` into `collar`, `Archimedean` into `collar`, or `collar` into
`boundary` along a geometric seam.  Role mixing happens at a separate Fold
cell, not in AP transport itself.

![Existing versus missing cross-role seam](assets/eep-cross-role-seam-existing-vs-missing-v1.png)

## 2. Physical intuition

Imagine five colored fluids and a self-similar pipe network.

- The **Fold theorem** proves how colors mix inside one algebraic valve.
- The **AP theorem** proves that the pipe network refines without leaking.
- The **reservoir theorem** proves that a difference between two refinement
  speeds is stored in the collar.

What is missing is the fitting specification stamped into each pipe seam:
which color enters, which color leaves, and which part is stored locally.
Without that specification, the valve and the pipe network can both be
perfect while remaining independent systems.

The proposed connection makes the fitting type a function of the local
oriented Hat/CAP seam.  Following a legal loop of fittings must return the
entire multichannel current to itself.  That is the geometric meaning of
flatness, or `D² = 0`.

## 3. The exact new object

Let the authenticated AP complex have vertices `V`, oriented edges `E`, and
faces `F`.  Let `R` be the five-role EEP carrier.  Construct:

\[
  \tau:E\longrightarrow\mathsf{CrossRoleSeamType}
\]

and, for every seam type,

\[
  \Phi_{\tau(e)}:R\longrightarrow R.
\]

The map `τ` must be derived only from authenticated local data:

- oriented CAP edge/face occurrence;
- parent/child occurrence address;
- chirality;
- Fold-junction type;
- inflation, deflation, and recovery labels.

It must not depend on `s`, `σ`, `α`, `Xi`, a zero predicate, or a desired
energy defect.

For a role current `x : V → R`, define the covariant seam defect

\[
  (D_\tau x)(e)
  =x(t(e))-\Phi_{\tau(e)}x(s(e)).
\]

Unlike the existing diagonal lift, at least one `Φ` must be genuinely
off-diagonal in the five-role basis.

## 4. The intended finite proof

### Theorem A — geometric authentication

Construct `τ` from the finite collared Hat/CAP occurrence types and prove:

\[
\begin{aligned}
\tau(\bar e)&=\tau(e)^{-1},\\
\tau(\chi e)&=\chi\,\tau(e)\,\chi^{-1},\\
\tau(\operatorname{inflate}e)&=
  \operatorname{refine}(\tau(e)).
\end{aligned}
\]

Also prove uniqueness: two legal local derivations with the same
authenticated seam data yield the same transition.  This is what makes the
router geometric rather than an arbitrary arithmetic labeling.

### Theorem B — face flatness

For every authenticated AP face `f`, prove that ordered transport around its
boundary is the identity:

\[
  \prod_{e\subset\partial f}^{\longrightarrow}
       \Phi_{\tau(e)}=I_R.
\]

Equivalently, the twisted boundary squares to zero:

\[
  D_\tau^2=0.
\]

This must be proved from the finite face-incidence identities, reversal,
chirality, and Fold associativity.  It may be a finite symbolic case proof in
Lean; it is not a numerical sampling argument.

### Theorem C — Fold naturality

Let `F` denote the native nonlinear Fold law.  Prove that transport and Fold
commute:

\[
  \Phi_{\tau(e)}\bigl(F(x)\bigr)
  =F\bigl(\Phi_{\tau(e)}x\bigr)
\]

in nonlinear form, or equivalently that the induced tangent transport obeys

\[
  D_\tau(F(x))=dF_x(D_\tau x).
\]

This is the arithmetic--geometry intertwining theorem at one seam.

### Theorem D — local Green/colligation identity

Equip the retained visible, chiral, detail, and scale-memory channels with a
fixed positive/oriented metric chosen before any spectral parameter.  Prove
for one local mixed cell:

\[
  \langle x,Jx\rangle
  -\langle T_nx,JT_nx\rangle
  =\lVert d_nx\rVert^2
   +\Phi_{n+1}(x)-\Phi_n(x)
   +B_n(x).
\]

Here:

- `d_n` is genuine retained Hat detail;
- `Φ_n` is canonical collar memory;
- `B_n` is the authenticated exterior boundary form;
- none is defined from a desired sign or from `Xi`.

### Theorem E — canonical Euler current admission

Construct the finite Euler current using the already intrinsic prime,
Archimedean, pole, collar, and boundary sources.  Prove directly that it
satisfies the new seam relations at every finite cutoff and every hierarchy
depth:

\[
  D_\tau j_{s,N,n}=0.
\]

This is the decisive gate.  The proof must reduce to the local source
identities and the authenticated table from Theorem A.  If it instead needs
`Xi(s)=0`, `σ=1/2`, or an equivalent admission premise, the construction is
circular and the route fails.

### Theorem F — inflation and telescoping

Use Theorems B--E to sum the local Green law through the finite hierarchy.
Flatness pairs every internal seam with the opposite orientation, leaving
only the two cutoff boundaries:

\[
  \sum_{k=0}^{n-1}
     \left(\lVert j_k\rVert_J^2-
            \lVert T_kj_k\rVert_J^2\right)
  =
  \sum_{k=0}^{n-1}\lVert d_kj_k\rVert^2
  +\Phi_n-\Phi_0+B_{N,n}.
\]

Prove refinement covariance so the identity is preserved under inflation.

### Theorem G — completion and spectral consequence

Prove the two analytic cutoff tails converge independently.  At a completed
Euler/Xi zero, the already constructed exterior Xi boundary vanishes.  The
finite Green identity then passes to the completed EEP current and yields
the required forward passivity.  Reflection supplies the reverse inequality;
the previously formalized final deduction then gives centeredness.

This last step is valid only if Theorems A--E were established without a
zero-location or centeredness premise.

![One local mixed cell to the global theorem](assets/eep-one-local-mixed-cell-global-theorem-v1.png)

## 5. Lean construction plan

1. Define `CrossRoleSeamType` from authenticated collared AP occurrences.
2. Define `crossRoleSeamType : OrientedAPEdgeOccurrence → CrossRoleSeamType`.
3. Define the nonlinear role transition relation and its tangent map.
4. Prove reversal, chirality, substitution covariance, and nontrivial role
   mixing.
5. Define `TwistedAPCurrent` and `covariantBoundary`.
6. Prove face holonomy is trivial and `covariantBoundary_sq_zero`.
7. Prove `covariantBoundary_fold`.
8. Construct the local metric colligation and prove its Green identity.
9. Insert the canonical finite Euler source and prove seam legality.
10. Only if Step 9 succeeds, telescope and enter analytic completion.

## 6. Falsification gates

The proposed proof is rejected immediately if any of the following occurs:

1. `τ` is not uniquely determined by local authenticated geometry.
2. Role mixing is introduced by a free label rather than a seam invariant.
3. Face holonomy is nontrivial on a legal AP 2-cell.
4. Metric conservation holds only after assuming centeredness.
5. Canonical Euler admission requires an Xi-zero or critical-line premise.
6. The completed tail estimate is defined from the desired spectral defect.

These gates distinguish a new EEP theorem from a reformulation of RH.

## 7. Exact status

Theorem A is not currently available from the existing tables.  The existing
Fold complex already has off-diagonal arithmetic incidence, but the AP edge
and face tables do not canonically say which arithmetic role a geometric seam
must change into.  The role-indexed AP construction therefore remains
diagonal, as the Wave 70 Lean audit proves.

Accordingly, the next investigation is not to rerun completion.  It is to
determine whether the collared CAP occurrence data plus Fold/chirality labels
canonically determine `τ`.  A successful derivation would unlock Theorems
B--G.  A proof that no such invariant assignment exists would refute this
particular route while leaving the already proved EEP, Fold, and AP results
intact.

## 8. Execution result

The first authentication gate has now been executed formally.  The result is
negative for a role-permutation connection derived solely from the existing
role-blind AP data:

- every seam permutation natural under all role relabelings is the identity;
- AP boundary and substitution are equivariant under all role relabelings;
- the abstract Fold law retains the prime/Archimedean swap symmetry; and
- the existing occurrence connection remains role-local.

Therefore Theorem A is not constructible from the currently authenticated
tables without adding arithmetic-role information to the seam type.  In
accordance with the acceptance plan, Theorems B--G were not entered.

See `docs/EEP_GEOMETRIC_CROSS_ROLE_CONNECTION_EXECUTION_REPORT.md` and
`EEPRH/AnalyticEEP/NativeEulerCAPGeometricCrossRoleConnectionExecution.lean`.
