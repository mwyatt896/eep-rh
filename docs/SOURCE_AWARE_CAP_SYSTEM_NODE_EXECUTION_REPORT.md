# Source-aware CAP system-node execution report

## Executive result

The approved construction has now been carried through the canonical finite
theta current and its actual `L²` completion.

The execution proves four positive results.

1. A genuine theta source profile

   \[
   K(x)=e^{x/4}\,\Theta'(e^x)
   \]

   is placed at an authenticated stationary `H` occurrence.  Its finite
   logarithmic cutoffs are square-integrable and contain no spectral
   parameter or zero predicate.

2. The fixed Hat visible/detail colligation routes that source detail
   losslessly:

   \[
   U(Wp,d_K)=(Wp+d_K,0),
   \qquad
   \|Wp+d_K\|^2=\|p\|^2+\|d_K\|^2.
   \]

3. The parameter-independent source-separated differential readout obeys
   the exact finite equation

   \[
   G_{\rm sep}Y_{\alpha,n}
   =-\alpha X_{\alpha,n}
   \]

   on every symmetric cutoff, before a Xi zero is assumed.  At a centered
   Xi zero, `X` is identified with the cutoff of the canonical closed theta
   current.

4. The symmetric cutoffs converge in the actual positive coefficient
   `L²` carrier.  The proof establishes almost-everywhere convergence,
   uniform integrability, uniform tightness, Vitali convergence, and
   continuity under every fixed-depth profile-faithful Hat insertion:

   \[
   X_{\alpha,n}\longrightarrow\Psi_\alpha,
   \qquad
   G_{\rm sep}Y_{\alpha,n}
     \longrightarrow-\alpha\Psi_\alpha.
   \]

No project-specific admission, passivity, critical-line, or RH axiom occurs
in these theorems.

## The exact assembly result

The run also proves that the first proposed scale-memory system node is not
the complete spectral colligation.

Its visible output has parent readout

\[
P(Wp+d_K)=p.
\]

Therefore, if one additionally identifies that same output with a scalar
multiple of the coherent refinement,

\[
Wp+d_K=cWp,
\]

then coarsening forces

\[
p=cp.
\]

For nonzero `p` and `c \ne 1`, this is impossible.  Lean proves this as
`thetaSourceSystemNodeOutput_visible_ne_scaled_refinement`.

This is not a failure of the source profile, finite theta identity, or
analytic completion.  It is a category separation:

- the `Q/D` colligation is a positive **source-detail router**;
- the source-separated differential is a fixed **analytic generator**;
- an additional transfer-function construction is needed to identify the
  completed differential edge with the graph of the independently proved
  positive self-adjoint CAP operator.

Equating the output of the `Q/D` router directly with `-alpha` times its input
would conflate these two maps and is now formally ruled out.

## Formal artifacts

- `NativeProfileFaithfulHatThetaScaleMemoryColligation.lean`
  constructs the fixed visible/detail isometry.
- `NativeProfileFaithfulHatThetaSourceSystemNode.lean`
  constructs the authenticated source inlet, proves positive losslessness,
  and proves the readout-separation theorem.
- `NativeProfileFaithfulHatThetaCanonicalSourceCutoff.lean`
  instantiates the inlet with the actual theta source `K`.
- `NativeProfileFaithfulHatThetaFiniteIntertwining.lean`
  proves the exact finite source-separated equation and its Hat lift.
- `NativeProfileFaithfulHatThetaCutoffCompletion.lean`
  proves the canonical `L²` cutoff limit and generator limit.
- `Tests/NativeProfileFaithfulHatThetaFiniteIntertwiningAudit.lean` and
  `Tests/NativeProfileFaithfulHatThetaCutoffCompletionAudit.lean`
  expose the theorem interfaces and print their axiom dependencies.

The printed dependencies are only `propext`, `Classical.choice`, and
`Quot.sound`.

## Correct next mathematical interface

The next colligation must not require the one-step unitary router itself to
act as multiplication by an unbounded spectral parameter.  It must instead
realize the analytic generator through a fixed transfer relation (or its
Cayley transform):

\[
G\Psi_\alpha=-\alpha\Psi_\alpha
\quad\Longleftrightarrow\quad
U\Phi_\alpha=z(\alpha)\Phi_\alpha,
\]

where `U` is fixed and unitary and the scalar `z(alpha)` is the appropriate
Cayley parameter.  The continuous hierarchy or boundary feedback supplies
the transfer law; the finite `Q/D` source router supplies one authenticated
lossless component of it.

The acceptance test remains the same: construct this bridge without a Xi
zero, admission, reality, or RH premise, then prove that Xi seam closure
selects the canonical completed theta edge.  Until that cross-operator
identity is derived, the present work is a verified source routing and
completion theorem, not an unconditional RH proof.
