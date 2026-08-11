# Positive arithmetic–geometric CAP kernel: execution result

## Outcome

The proposed primitive differential was constructed on the complete
authenticated theta-to-CAP seam inventory and evaluated symbolically.  The
result is exact:

\[
D_{N,s,n}(e)=0
\qquad
\text{for every one of the 66 authenticated seams }e.
\]

Therefore

\[
\sum_e \|D_{N,s,n}(e)\|^2=0.
\]

This is not a numerical failure and no finite sampling was used.  It follows
directly from the already-proved router equation saying that the value on the
target primitive Fold face is exactly the authenticated theta source value.

## Why the intended differential vanishes

The candidate was

\[
(D u)(e)=u(t(e))-\chi(e)u(o(e)).
\]

But the existing authenticated router already proves

\[
u(t(e))=\chi(e)u(o(e))
\]

for every legal source seam.  These seams certify exact transport.  They are
not independent detail edges.  Squaring their difference therefore measures
no energy.

## Comparison with the required scale flux

For a Mellin current with nonzero visible readout, Lean proves

\[
\mathcal F_s
=
(1-m_s^2)\|\operatorname{read}(f_s)\|^2
=0
\quad\Longleftrightarrow\quad
\operatorname{Re}(s)=\frac12.
\]

Consequently the primitive seam energy satisfies

\[
\sum_e\|D(e)\|^2=\mathcal F_s
\quad\Longleftrightarrow\quad
\operatorname{Re}(s)=\frac12.
\]

Using this equality as a premise would therefore insert the centered-line
statement rather than derive it.

## What remains viable

The existing CAP construction still supplies all of the following:

1. the authenticated source router;
2. exact Fold and tangent laws;
3. the signed Green coefficient
   \((1-m_s^2)=(1-m_s)(1+m_s)\);
4. the positive chiral CAP metric;
5. theta-tail gluing and hierarchy telescoping;
6. the Euler/Xi exterior boundary; and
7. the conditional zero-plus-reflection reduction to RH.

What it does not supply is a nontrivial positive detail operator whose Green
boundary is that signed coefficient.  The raw source seams cannot play both
roles: exact transport makes their mismatch zero.

The surviving construction target is therefore narrower than the original
plan:

\[
\boxed{
\begin{array}{c}
\text{construct an independently defined centered scale/cross-role}\
\text{differential or self-adjoint generator whose boundary form is}\
(1-m_s^2)\|\operatorname{read}(f_s)\|^2,
\end{array}}
\]

with its Euler mode equation derived from the same primitive rules.  Existing
centered-pencil structures specify this interface conditionally; they do not
construct the missing generator.

## Formal artifacts

- Primary theorem file:
  `EEPRH/AnalyticEEP/NativeEulerCAPArithmeticPositiveKernelAttempt.lean`
- Axiom audit:
  `EEPRH/Tests/NativeEulerCAPArithmeticPositiveKernelAttemptAudit.lean`

The focused module and audit compile.  The unconditional theorems use only
the standard Mathlib logical axioms reported throughout the project
(`propext`, `Classical.choice`, and `Quot.sound`).
