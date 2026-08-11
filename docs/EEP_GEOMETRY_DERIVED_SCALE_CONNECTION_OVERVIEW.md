# Geometry-derived scale connection

## Why this object appears

The native Euler Fold has two multiplication junctions:

\[
c=a p,
\qquad
b=o c.
\]

The normalized Hat hierarchy supplies one global scale clock.  If its
infinitesimal coefficient is \(q\), naive uniform transport moves every role
once:

\[
U_q(p,a,o,c,b)=(qp,qa,qo,qc,qb).
\]

But multiplication obeys the product rule.  A tangent that remains inside
the Fold laws must instead satisfy

\[
\delta c=p\,\delta a+a\,\delta p,
\qquad
\delta b=c\,\delta o+o\,\delta c.
\]

With degree-one primitive inputs, this forces

\[
G_q(p,a,o,c,b)=(qp,qa,qo,2qc,3qb).
\]

Thus the primitive Fold sees the arithmetic degrees

\[
(1,1,1,2,3),
\]

not the uniform geometric weights

\[
(1,1,1,1,1).
\]

![Uniform hierarchy transport versus Fold grading](figures/uniform_vs_fold_graded_scale.png)

The mismatch is exactly

\[
G_q-U_q=(0,0,0,qc,2qb).
\]

Equivalently, inserting uniform motion into the independently constructed
Fold boundary leaves defects \((-qc,-qb)\).  At a closed state with
\(b=0\) and \(c\ne0\), these defects vanish exactly when \(q=0\).  For the
present hierarchy coefficient, \(q=0\) is the centered condition.  Therefore
declaring uniform motion legal would declare the desired conclusion rather
than derive it.

## Physical intuition

The global hierarchy clock is analogous to one pump command sent to an
entire tile network.  The Fold junctions are not passive pieces of straight
pipe: they multiply channels.

At the first junction, changing both inputs once changes their product twice.
At the second, the already degree-two collar is multiplied by a third
degree-one input, so the boundary changes three times.  Driving every channel
at only one unit leaves a backlog at each junction.  In the cellular complex,
that backlog is the unmatched Fold boundary.

A scale connection would act like an authenticated local gearbox or
pressure-balancing collar.  It would convert the single global clock into the
degree-weighted local motion required by each Fold, without changing the
observable Euler--Mellin signal.

## Exact proposed object

Write the correction as

\[
A_q=(0,0,0,qc,2qb).
\]

The covariant scale derivative would be

\[
\nabla_q := U_q+A_q.
\]

Algebraically,

\[
\nabla_q=G_q,
\]

so the Fold boundary closes:

\[
\partial_{\mathrm{Fold}}\nabla_q=0.
\]

That algebraic formula alone is not the desired theorem.  A valid
geometry-derived connection must realize \(A_q\) as authenticated internal
Hat/CAP transport, not as a freely inserted correction.

![Graded Hat scale-connection proof roadmap](figures/graded_hat_scale_connection_proof_roadmap.png)

## What must be proved

The connection must pass four independent tests.

### 1. Primitive derivation

There must be finite Hat/CAP cells whose signed incidence boundary produces
the correction \(A_q\).  Their definition may use authenticated occurrence
labels, orientation, chirality, Fold, and substitution data, but not a zero,
centeredness, passivity, or RH premise.

### 2. Fold compatibility

The corrected current must satisfy the already-derived boundary law:

\[
\partial_{\mathrm{Fold}}(U_q+A_q)=0.
\]

This part is algebraically possible; the correction above is the unique
coordinate-level target supplied by the product rule.

### 3. Covariant readout preservation

Literal equality of the raw scalar coordinates is too strong because the
collar and boundary live in tensor degrees two and three.  Let \(R_d\) be the
native degree-\(d\) Euler--Mellin readout and let \(W^{[d]}\) be the induced
tensor-power scale transport.  The correct commuting law is

\[
R_d W^{[d]}=m^dR_d.
\]

Because the scale-frame factor \(m\) is nonzero, this preserves the zero set:

\[
R_d(x)=0
\quad\Longleftrightarrow\quad
R_d(W^{[d]}x)=0.
\]

After division by the accumulated nonzero frame factor, the normalized
readout commutes exactly.  Geometrically, this means the same tensor-valued
tile current is being read in two scale frames; it does not require pretending
that degree-one, degree-two, and degree-three raw coordinates carry identical
weights.

### 4. Hierarchy covariance and completion

If \(S_n\) is Hat refinement at depth \(n\), the connection must commute with
refinement:

\[
S_n\nabla_{q,n}=\nabla_{q,n+1}S_n.
\]

Internal correction seams must telescope at every finite depth, and the
resulting currents must remain bounded in the completed positive energy.
Only then does the finite connection define a global EEP scale transport.

## How this fits the RH route

The construction is intended to bridge two already-separated facts:

1. normalized Hat inflation supplies a passive geometric scale flow; and
2. the Euler--Mellin mode supplies the arithmetic observable.

If a connection satisfies all four tests, the arithmetic mode is transported
by a legal passive geometric current without changing its readout.  At a
closed Xi boundary, forward passivity would then constrain the scale
multiplier; reflection supplies the opposite constraint.

The connection is therefore a precise candidate for the missing bridge.  It
is not yet a theorem: the current CAP data prove the required correction in
collapsed coordinates, but do not yet package the five roles as authenticated
tensor-degree carriers with a covariant readout and a positive zero-mode
admission theorem.  Constructing those tensor carriers and testing the
degree-two zero-mode admission is the next non-circular mathematical task.
