# Full-carrier Cayley bridge: execution report

## Result

The approved direct-graph construction has been executed symbolically in
Lean.  It produced two completed positive results and one exact separation
result.

1. The already proved closed self-adjoint continuous Hat/CAP operator now has
   a concrete bounded Cayley unitary on its **entire** positive carrier.
2. Its Cayley equation is exactly equivalent to the original unbounded graph
   equation, without dividing by a scalar or discarding channels.
3. The finite source-aware theta generator is formally **not** the generator
   of that self-adjoint operator.  Its exact finite intertwining therefore
   cannot be reused as a graph approximation for the existing operator.

This closes the ambiguity between “the finite spectral equation is exact” and
“the canonical theta current is in the graph of the fixed self-adjoint
operator.”  They are different statements for the current carrier.

## 1. What was constructed

Let \(G\) be the minimal closed continuous theta/CAP operator on the completed
positive embedded carrier \(\mathcal H_{\mathrm{CAP}}\).  For a graph-domain
state \(x\), define the two full-carrier ports

\[
J_-x=Gx-i x,
\qquad
J_+x=Gx+i x.
\]

The existing essential-self-adjointness proof gives

\[
\|J_-x\|^2=\|Gx\|^2+\|x\|^2=\|J_+x\|^2
\]

and proves that both \(J_-\) and \(J_+\) are bijections onto
\(\mathcal H_{\mathrm{CAP}}\).  Hence

\[
U_{\mathrm{CAP}}=J_+J_-^{-1}
\]

is a genuine unitary on the complete carrier.

The Lean construction retains:

- both chiral CAP channels;
- every positive embedded CAP coordinate;
- the arithmetic role fibre;
- the continuous logarithmic-scale profile.

The scalar parameter appears only in the division-free spectral equation

\[
(\alpha+i)U_{\mathrm{CAP}}J_-x
=
(\alpha-i)J_-x,
\]

which Lean proves equivalent to

\[
Gx=-\alpha x.
\]

The scalar Cayley factor is therefore an eigenphase, not a replacement for
the transported multidimensional state.

## 2. What the finite Hat/theta construction already proves

The source-aware finite construction has an explicit parameter-independent
source-separated generator \(G_{\mathrm{sep}}\).  On every finite symmetric
cutoff it proves

\[
G_{\mathrm{sep}}\psi_{\alpha,n}
=
-\alpha\psi_{\alpha,n}.
\]

At a centered-Xi zero, the finite states converge to the canonical closed
theta current, and their source-separated generator outputs converge to its
\(-\alpha\) multiple.  Authenticated Hat insertion preserves this identity at
every fixed depth.

These are exact positive results and remain unchanged.

## 3. The operator-identification test

The self-adjoint operator \(G\) is built from the original continuous CAP
coefficient generator

\[
G_{\mathrm{CAP}}(u,u')=-i u'+S_{\mathrm{CAP}}u.
\]

The project already contained a source-isolating linear witness for its local
pencil residual.  On the canonical diagonal theta jet it gives

\[
\mathcal W\bigl(G_{\mathrm{CAP}}u+\alpha u\bigr)
=-5iK,
\]

where \(K\) is the centered theta source.  Since \(K(0)>0\), Lean proves at
the central logarithmic scale that

\[
G_{\mathrm{CAP}}u\ne-\alpha u
\]

for every \(\alpha\).

The new comparison theorem combines this with the exact source-separated
identity and proves, at a centered-Xi zero,

\[
G_{\mathrm{sep}}u=-\alpha u
\quad\text{but}\quad
G_{\mathrm{sep}}u\ne G_{\mathrm{CAP}}u.
\]

This is a finite symbolic theorem.  It is not based on numerical cutoffs or a
large frontier computation.

## 4. Meaning of the result

The Cayley transform successfully solves the bounded-versus-unbounded
packaging problem while preserving the full carrier.  It cannot solve a
different problem: identifying the source-separated theta dynamics with the
already closed CAP operator.

Equivalently, the route now factors as

\[
\begin{array}{ccc}
\text{finite source-aware Hat currents}
&\xrightarrow{\ G_{\mathrm{sep}}\ }&
\text{exact finite spectral equation},\\[3pt]
&&\downarrow\text{cutoff completion}\\[3pt]
&&\text{canonical theta state and }-\alpha\text{ output},
\end{array}
\]

whereas the independently self-adjoint route is

\[
G_{\mathrm{CAP}}
\longleftrightarrow
U_{\mathrm{CAP}}.
\]

The missing arrow is not a scalar readout.  It is a construction of a closed
self-adjoint **source-aware multichannel operator** whose restriction agrees
with \(G_{\mathrm{sep}}\), or an isometric intertwiner proving that
\(G_{\mathrm{sep}}\) is unitarily equivalent to such an operator.

## 5. Exact remaining target

The next mathematically valid target is:

> Construct a parameter-independent closed self-adjoint operator (or
> self-adjoint linear relation) on a positive source-extended Hat/CAP Hilbert
> carrier, together with an isometric embedding of the finite source-aware
> current, and prove that its graph action is exactly
> \(G_{\mathrm{sep}}\).

Only after that operator-identification theorem is proved can the already
completed cutoff convergence be transported through a closed graph and then
through its Cayley unitary.

The current execution does not prove unconditional graph admission or RH.  It
does prove that scalar collapse is not the issue and that the present blocker
is an exact mismatch between two multidimensional generators.

## 6. Lean artifacts

- `NativeContinuousThetaCAPCayleyBridge.lean`
- `NativeProfileFaithfulHatThetaCayleyGraphBoundary.lean`
- `NativeContinuousThetaCAPCayleyBridgeAudit.lean`
- `NativeProfileFaithfulHatThetaCayleyGraphBoundaryAudit.lean`

All construction and separation theorems are dependency-audited from the
project root.
