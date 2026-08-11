# Authenticated centered scale differential: execution result

## Result

The nontrivial centered scale/cross-role differential has now been isolated,
packaged, and machine checked.  It is not the raw theta-to-CAP transport
mismatch tested in Wave 48.  It is the vertical current in the authenticated
Fold-by-scale prism:

\[
D^{\mathrm{ctr}}_{N,s}
=
\bigl(\text{Fold-graded hierarchy motion}\bigr)
-
\bigl(\text{uniform hierarchy motion}\bigr).
\]

The carrier has five Euler roles over each of the twenty-two authenticated
CAP occurrences, hence 110 coordinates.  Its Fold coboundary is proved on
all forty-four authenticated Fold cells.

## Exact component law

The primitive roles do not contribute independent scale detail:

\[
D^{\mathrm{ctr}}(p)=D^{\mathrm{ctr}}(a)
=D^{\mathrm{ctr}}(o)=0.
\]

The two composite roles retain precisely their excess tensor degrees:

\[
D^{\mathrm{ctr}}(c)
=(1-m_s)c,
\qquad
D^{\mathrm{ctr}}(b)
=2(1-m_s)b.
\]

Here these equations are implemented in the native phase algebra through
`hierarchyScaleCoefficient`; they are not external scalar annotations.

## Positive occurrence energy

The differential is serialized through the previously authenticated
reciprocal-child-count occurrence isometry.  Its energy is therefore the
fixed squared Hilbert norm

\[
\mathcal E^{\mathrm{ctr}}_{N,s}
=\|D^{\mathrm{ctr}}_{N,s}\|^2\ge 0.
\]

For a nonzero native collar, Lean proves the exact classification

\[
\mathcal E^{\mathrm{ctr}}_{N,s}=0
\quad\Longleftrightarrow\quad
\operatorname{Re}(s)=\frac12.
\]

Thus the new differential is strictly nontrivial away from the center.  This
separates it formally from the raw transport mismatch, whose energy is always
zero.

## Green endpoint pairing

The endpoint factor `1 + m_s` converts the first-order scale differential
into the exact degree-two signed Mellin coefficient:

\[
(1+m_s)(1-m_s)=1-m_s^2.
\]

Occurrence by occurrence, Lean proves

\[
G_s D^{\mathrm{ctr}}(c)
=
(1-m_s^2)c.
\]

The corresponding degree-three endpoint polynomial is proved for the outer
boundary as well.

## Precise boundary exposed by execution

The construction succeeds as a centered differential and as a signed Green
boundary form.  It does not turn the signed coefficient into a globally
positive square on both sides of the center.  Indeed, on a strict-right
nonzero Mellin mode,

\[
(1-m_s^2)\|\operatorname{read}(f_s)\|^2<0,
\]

whereas the fixed differential energy is nonnegative.  Lean proves these two
quantities cannot be equal there.

This is not the Wave 48 failure.  Wave 48 had no differential at all because
exact transport killed it.  Wave 49 constructs the correct nonzero geometric
differential and shows exactly what it can and cannot prove:

- the authenticated scale differential exists;
- its positive energy and centeredness criterion are proved;
- its signed Green coefficient is exactly the Mellin coefficient;
- a further global theorem cannot simply identify its positive norm with a
  signed all-plane flux.

Any continuation must use orientation/reflection or an independently derived
indefinite-to-positive spectral decomposition.  It cannot erase this sign
boundary by definition.

## Formal artifacts

- `EEPRH/AnalyticEEP/NativeEulerCAPCenteredScaleDifferential.lean`
- `EEPRH/Tests/NativeEulerCAPCenteredScaleDifferentialAudit.lean`

The focused module and axiom audit compile.  The unconditional theorems use
only the standard Mathlib logical axioms already present throughout the
project: `propext`, `Classical.choice`, and `Quot.sound`.
