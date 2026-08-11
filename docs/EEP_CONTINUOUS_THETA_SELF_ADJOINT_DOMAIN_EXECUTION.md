# Continuous theta/CAP self-adjoint domain — execution result

## Executive result

The positive closed Hilbert realization of the full unbounded
logarithmic-scale theta/CAP operator is now constructed and proved
self-adjoint without a Xi-zero, critical-line, Euler-admission, or RH
premise.

The native core is

\[
\mathcal A_0=-i\,\frac{d}{dt}+S_{\mathrm{CAP}}
\]

on two-channel coefficient-valued Schwartz profiles, transported into the
closed positive chiral CAP image.  Its graph closure

\[
\mathcal A_{\min}=\overline{\mathcal A_0}
\]

is self-adjoint and equals the maximal Hilbert adjoint realization.
Consequently the Schwartz profiles form a genuine graph core for the maximal
operator.

## What was constructed

1. **Positive completed carrier.**  The coefficient space is an `L²` space
   over logarithmic scale.  The occurrence-derived chiral CAP embedding has
   a continuous left inverse, so its image is a closed, complete positive
   Hilbert subspace.
2. **Dense unbounded core.**  Vector-valued Schwartz profiles provide the
   parameter-independent dense domain.  The operator combines logarithmic
   momentum `-i d/dt` with the bounded CAP companion action.
3. **Green symmetry and closability.**  Schwartz integration by parts proves
   symmetry of momentum; the finite CAP metric proves symmetry of the
   companion action.  Their sum is densely defined, symmetric, and closable.
4. **Fourier normal form.**  Fourier transform converts the core operator to
   multiplication by the Hermitian fibre symbol

   \[
   M(\xi)=\xi I+S_{\mathrm{CAP}}.
   \]

5. **Exact imaginary resolvents.**  For `epsilon = ±1`, the inverse of

   \[
   M(\xi)-i\epsilon I
   \]

   is constructed explicitly.  Its denominator never vanishes because the
   CAP companion has real spectrum while the shift is imaginary.
6. **Dense shift ranges.**  Compactly supported smooth Fourier targets admit
   exact Schwartz preimages.  Density of such targets proves dense range for
   both imaginary shifts of the native core.
7. **Deficiency-index argument.**  A general Lean theorem shows that a dense
   symmetric closable operator with dense `+i` and `-i` shift ranges has a
   self-adjoint graph closure.  Applying it gives unconditional essential
   self-adjointness of the theta/CAP core.

## Main formal theorems

- `continuousThetaCAPMinimalClosedOperator_isSelfAdjoint_unconditional`
- `continuousThetaCAPMinimalClosedOperator_eq_maximal_unconditional`
- `continuousThetaCAPHasMaximalDomain_unconditional`
- `continuousThetaCAPSchwartzIsMaximalCore_unconditional`

The axiom audit reports only `propext`, `Classical.choice`, and `Quot.sound`.
The complete `EEPRH` target builds successfully.

## Physical interpretation

The completed carrier is an infinite lossless Hat/CAP waveguide.  The
logarithmic derivative transports a wave along scale, while the CAP companion
mixes the authenticated chiral channels at every scale.  Fourier transform
views each scale frequency separately.  At a real frequency, the CAP mixer is
Hermitian; shifting by `+i` or `-i` moves the spectral equation away from the
real axis, so no frequency can trap a deficiency mode.  There are therefore
no hidden endpoint leaks: closing the finite-energy graph produces one and
only one self-adjoint global realization.

## Exact remaining boundary

This result closes the operator-domain and self-adjointness problem.  It does
not automatically turn the explicit affine, source-driven theta profile into
an ordinary `L²` eigenvector of the homogeneous operator.  The remaining
mode theorem must identify the completed bilateral Euler–theta port with the
appropriate spectral state (ordinary, generalized, or a source-extended
state) of this particular self-adjoint realization and prove the centered
parameter relation without a critical-line premise.

That distinction is structural.  The translation generator on the whole
real logarithmic axis naturally has continuous spectrum, so its plane-wave
spectral modes need not be `L²` eigenvectors.  The next correct interface is
therefore a spectral-measure or rigged-Hilbert realization of the explicit
theta mode, rather than assuming an `L²` eigenvector that may not exist even
for real spectral parameter.

## Verification

- focused essential-self-adjointness build: passed;
- focused axiom audit: passed;
- full `lake build EEPRH`: passed, 4,266 jobs;
- no project-specific axiom is used by the unconditional self-adjointness
  theorems.

