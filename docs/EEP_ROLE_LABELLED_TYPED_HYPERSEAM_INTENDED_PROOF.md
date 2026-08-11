# Intended proof: the role-labelled typed EEP hyperseam

## Executive answer

This proposed object is **not** another attempt to invent the five Euler roles,
the nonlinear Fold, the CAP occurrence router, or the AP substitution.  Those
pieces already exist and are machine checked.

The repair is to bind those pieces into one dependent local object whose type
records all of the following simultaneously:

1. the authenticated Hat/CAP occurrence;
2. its oriented geometric seam;
3. the arithmetic role carried at each port; and
4. the legal nonlinear junction signature.

The central change is therefore

\[
  \text{free pair }(\text{role},\text{occurrence})
  \quad\longrightarrow\quad
  \text{typed legal hyperseam}.
\]

An illegal transition such as `(prime,pole) => collar` must not be a state
that later fails a predicate.  It must have **no constructor at all**.

![From role-local transport to a typed EEP hyperseam](assets/eep-typed-hyperseam-upgrade-v1.png)

## 1. What has already been proved

The following ingredients are already available.

### 1.1 The nonlinear five-role Fold

The finite Euler--CAP junction has roles

\[
  p=\text{prime},\quad
  a=\text{Archimedean},\quad
  o=\text{pole},\quad
  c=\text{collar},\quad
  b=\text{boundary}
\]

and obeys

\[
  c=a p,
  \qquad
  b=o c.
\]

The canonical source satisfies these equations, its typed orientation is
legal, and it is the unique legal source at each cutoff and parameter.

### 1.2 Authenticated occurrence routing

Each role is lifted through the twenty-two published CAP parent/child-slot
occurrences.  Coarsening produces the next hierarchy layer.  Normalized
decoding recovers the same typed Fold source at every depth.

### 1.3 AP cellular substitution

The occurrence-derived AP face substitution is a proved chain map:

\[
  \partial_2\Sigma_2=\Sigma_1\partial_2.
\]

This authenticates the geometric refinement and its seam cancellation.

### 1.4 Fold tangent incidence

The exact tangent equations are already formalized occurrence by occurrence:

\[
  \delta c=p\,\delta a+a\,\delta p,
  \qquad
  \delta b=c\,\delta o+o\,\delta c.
\]

### 1.5 The no-go result that motivates the new type

A seam rule derived from role-blind AP geometry and natural under every role
renaming must be the identity.  The existing role-indexed AP complex is
therefore five parallel copies of the same geometry.  Moreover, the abstract
Fold still admits the symmetry `prime <-> Archimedean`.

This rules out a unary permutation

\[
  \Phi_e:R\to R
\]

as the missing object.  Fold is a typed, partial, binary operation, not a
unary change of colour along an ordinary edge.

## 2. The exact new primitive

### 2.1 Typed ports

Start with a finite role type

```lean
inductive EEPPortRole
  | prime | archimedean | pole | collar | boundary
```

A port is indexed by authenticated geometry and role:

```lean
structure EEPPort (role : EEPPortRole) where
  occurrence : CAPOccurrence
  seam       : OrientedAPSeam occurrence
```

The role is an **index of the type**, not an unconstrained field.  A value of
`EEPPort .prime` cannot be silently reused as `EEPPort .pole`.

### 2.2 Typed hyperseams

The local EEP cells form a coloured, partial hypergraph (equivalently, the
generators of a small coloured operad or multicategory):

```lean
inductive EEPHyperseam : List EEPPortRole -> EEPPortRole -> Type
  | carryPrime       : ... -> EEPHyperseam [.prime] .prime
  | carryArchimedean : ... -> EEPHyperseam [.archimedean] .archimedean
  | carryPole        : ... -> EEPHyperseam [.pole] .pole
  | carryCollar      : ... -> EEPHyperseam [.collar] .collar
  | carryBoundary    : ... -> EEPHyperseam [.boundary] .boundary
  | foldPA           : ... -> EEPHyperseam [.prime, .archimedean] .collar
  | foldOC           : ... -> EEPHyperseam [.pole, .collar] .boundary
  | inflate          : ...
  | recover          : ...
  | chirality        : ...
  | compose          : ...
```

Every constructor contains the appropriate published occurrence, adjacency,
orientation, and parent/child witness.  Consequently:

- the geometry cannot be fabricated without an authenticated occurrence;
- the arithmetic signature cannot be arbitrarily relabelled;
- the Fold junction cannot connect differently labelled occurrences; and
- no constructor mentions `Xi`, a zero, `sigma = 1/2`, passivity, or a desired
  norm defect.

The term **hyperseam** is essential.  A Fold junction has two inputs and one
output.  Encoding it as a unary seam permutation destroys precisely the
nonlinear information that distinguishes the arithmetic roles.

## 3. Semantics and conservativity

The new syntax must have two projections.

### 3.1 Geometry projection

Forgetting arithmetic labels gives the underlying authenticated AP/CAP cell:

\[
  \mathsf{forgetGeom}:
  \mathsf{EEPHyperseam}(\vec r;r')
  \longrightarrow
  \mathsf{AuthenticatedCAPCell}.
\]

Every constructor must project to an existing occurrence, seam, Fold valve,
or hierarchy move.

### 3.2 Arithmetic evaluation

Evaluating the ports in the native EEP phase carrier gives:

\[
\begin{aligned}
  \mathsf{eval}(\mathsf{foldPA})(p,a)&=a p,\\
  \mathsf{eval}(\mathsf{foldOC})(o,c)&=o c.
\end{aligned}
\]

The canonical finite Euler source is then recovered as an evaluation of a
typed hyperseam term, not inserted as a free five-vector.

### 3.3 Conservativity theorem

Prove:

1. every old authenticated canonical Fold route embeds into the new syntax;
2. geometry projection reproduces the old AP/CAP route;
3. arithmetic evaluation reproduces the old nonlinear Fold source; and
4. every new primitive constructor is justified by one of those authenticated
   old facts.

This ensures that the refactor strengthens the type discipline without
silently adding an RH-strength law.

## 4. Label invariance under legal moves

Here “invariant” means **covariant preservation of the typed signature**, not
that every label is numerically unchanged.

For every legal move `M`, construct a functor

\[
  M_*:\mathsf{EEPHyperseam}(\vec r;r')
  \longrightarrow
  \mathsf{EEPHyperseam}(M_R\vec r;M_R r'),
\]

where `M_R` is the fixed action on role/polarization indices dictated by that
move.  Then prove the following.

### 4.1 Inflation covariance

\[
  \operatorname{Refine}(\operatorname{Fold}(x,y))
  =
  \operatorname{Fold}(\operatorname{Refine}x,
                      \operatorname{Refine}y).
\]

The existing occurrence-router theorem supplies most of the value-level
calculation.  The new work lifts it to equality of typed hyperseam terms.

### 4.2 Recovery/deflation covariance

For a recognisable legal parent patch,

\[
  \operatorname{Recover}(\operatorname{Refine}h)=h,
\]

including its complete input/output role signature.

### 4.3 Chirality covariance

Reflection reverses the oriented seam and applies the authenticated
polarization action.  Prove that it maps legal constructors to legal
constructors and is involutive:

\[
  \chi_*(\chi_* h)=h.
\]

The role action is to be derived from the existing oriented source/channel
data; it must not be selected merely to cancel a later boundary term.

### 4.4 Interchange/coherence

Composition of adjacent legal moves must commute with refinement.  Around
every authenticated finite AP face, the two legal composite hyperseams with
the same typed boundary must agree.  This is the nonlinear replacement for
the rejected unary holonomy calculation.

## 5. The finite differential theorem

Linearize the evaluated hyperseam semantics.  The two Fold constructors give

\[
  \delta c=p\,\delta a+a\,\delta p,
  \qquad
  \delta b=c\,\delta o+o\,\delta c.
\]

Combine these tangent maps with the AP boundary.  The resulting total
differential has a geometric and a Fold component:

\[
  D_{\mathrm{EEP}}
  =D_{\mathrm{AP}}+D_{\mathrm{Fold}}.
\]

The interchange theorem supplies the mixed cancellation, while the existing
AP chain-map and Fold-tangent theorems supply the pure cancellations.  Hence

\[
  D_{\mathrm{EEP}}^2=0.
\]

This is the exact sense in which arithmetic and geometry become one local
complex rather than two parallel structures.

## 6. The decisive finite Green theorem

Define the visible, chiral, collar-memory, and retained-detail channels from
the typed cell partition.  With a fixed parameter-independent metric, prove
for one finite typed patch:

\[
  \|x_n\|^2-\|T_nx_n\|^2
  =\|d_nx_n\|^2+\Phi_{n+1}(x_n)-\Phi_n(x_n)+B_n(x_n).
\]

Here:

- `d_n` is the retained Hat/CAP detail;
- `Phi_n` is collar memory transferred to the next scale; and
- `B_n` is the exposed oriented boundary flux.

The proof must be a finite symbolic consequence of:

1. authenticated incidence;
2. the two typed Fold equations;
3. chirality/orientation;
4. the AP chain identity; and
5. the local metric assignment.

### Non-circular gate

This theorem fails the acceptance test if any coefficient, constructor, or
closure witness is defined using:

- `Xi(s)=0`;
- `Re(s)=1/2`;
- forward admission/passivity;
- a square root of the desired defect; or
- a role/seam dictionary chosen solely because it closes the Euler state.

If the finite identity closes only after assuming centeredness, the new type
has merely repackaged the critical-line theorem.

## 7. Intrinsic Euler admission

For every finite cutoff and parameter, build the Euler current by composing
only the primitive typed constructors:

\[
  (p_N(s),a(s))\xRightarrow{\mathsf{foldPA}}c_N(s),
  \qquad
  (o(s),c_N(s))\xRightarrow{\mathsf{foldOC}}b_N(s).
\]

Lift this term through authenticated occurrence refinement.  Prove, before
assuming a zero, that it is a coherent typed hyperseam state at every depth.

This theorem is stronger than the already-proved value-level statement
because its result inhabits the new geometry--arithmetic type.  It says not
only that the five numbers happen to satisfy the Fold equations, but that
their complete route is generated by legal EEP cells.

## 8. From the finite theorem to the global argument

Once the finite Green theorem and intrinsic admission pass, the remaining
chain uses already developed machinery:

1. sum the local identity across a finite hierarchy;
2. cancel oppositely oriented internal seams using `D_EEP^2=0`;
3. retain the external cutoff boundary and genuine detail energy;
4. pass through the proved analytic completion/tail estimates;
5. at an Euler/Xi zero, close the exterior Xi seam;
6. derive forward passivity from the remaining nonnegative terms; and
7. use reflection for the reverse inequality and hence centeredness.

![Finite proof gates before the global theorem](assets/eep-role-labelled-hyperseam-proof-roadmap-v1.png)

The last implication is not the place to add new geometry.  The entire
scientific burden of this repair is at the finite typed-hyperseam and Green
gates.

## 9. Why this is different from the prior attempts

| Construction | What it already proves | Why it is not this new object |
|---|---|---|
| Typed Fold junction | `c = a*p`, `b = o*c`; unique legal source | No geometric seam is part of the type |
| 22-occurrence router | Every role refines/coarsens correctly | Roles travel in parallel copies |
| AP substitution | Exact geometric chain map | Arithmetic role is invisible |
| Cross-role tangent | Correct Fold derivatives at a shared occurrence | A state is still a free function on `role x occurrence` |
| Geometry-only connection | Any relabeling-natural seam permutation is identity | Correctly refutes unary role-blind mixing |
| **Typed EEP hyperseam** | Binds occurrence, orientation, role signature, and Fold witness | This is the proposed repair |

The preceding work is therefore not wasted or duplicated.  It supplies the
constructor implementations and the equations required to prove the new
object conservative and coherent.

## 10. Lean implementation order

1. `NativeEEPPortRole.lean` -- named role type and role/channel orientation.
2. `NativeEEPTypedPort.lean` -- dependent authenticated ports.
3. `NativeEEPHyperseam.lean` -- inductive legal constructors.
4. `NativeEEPHyperseamSemantics.lean` -- geometry projection and arithmetic
   evaluation.
5. `NativeEEPHyperseamConservative.lean` -- recover the existing occurrence
   route and Fold junction.
6. `NativeEEPHyperseamMoves.lean` -- inflation, recovery, chirality, and
   composition.
7. `NativeEEPHyperseamInterchange.lean` -- refinement/Fold coherence and
   finite face flatness.
8. `NativeEEPHyperseamTangent.lean` -- Fold derivative and total differential.
9. `NativeEEPHyperseamGreen.lean` -- finite local Green identity.
10. `NativeEulerTypedHyperseamAdmission.lean` -- intrinsic finite Euler state.
11. Only after 1--10 pass: telescope, completion, zero/reflection deduction.

## 11. Exact acceptance criterion

The repair succeeds if Lean obtains the global critical-line implication from
the following dependency pattern:

\[
\begin{aligned}
&\text{published/authenticated Hat--CAP data}\\
&+\text{typed EEP hyperseam constructors}\\
&\Longrightarrow\text{move invariance and }D_{\mathrm{EEP}}^2=0\\
&\Longrightarrow\text{finite Green identity}\\
&\Longrightarrow\text{intrinsic Euler admission}\\
&\Longrightarrow\text{completion, passivity, reflection}\\
&\Longrightarrow\text{critical-line conclusion}.
\end{aligned}
\]

No theorem in the first four lines may assume a Xi zero location,
centeredness, universal admission, or an equivalent positivity statement.
That dependency audit is what makes the construction a proof attempt rather
than a definition of the desired conclusion.

## 12. Execution outcome

The dependent carrier, geometry projection, chirality action, hierarchy
coherence, canonical source admission, and tangent semantics have now been
implemented and machine checked.  The finite acceptance gate produced a
decisive conservative result:

\[
\mathsf{TypedCanonicalMixedScaleCellClosesAt}
\iff
\mathsf{CanonicalMixedScaleCellClosesAt}.
\]

At a closed exterior boundary and nonzero collar this is equivalent to
\(\operatorname{Re}(s)=\tfrac12\).  Therefore the type-level repair succeeds,
but steps 9--10 cannot be derived from these constructors alone.  The new
syntax prevents illegal role/geometry separation; it does not supply a new
arithmetic--scale Green equation.

The complete execution record is
`docs/EEP_ROLE_LABELLED_TYPED_HYPERSEAM_EXECUTION_REPORT.md`.
