# CAP potential-reservoir execution report

## Result

The primitive continuous theta potential has been decomposed into genuine
finite theta-atom pair cells, and a positive differential reservoir has been
constructed for every such coefficient.

The finite construction proves

\[
V_N'=\sum_{\mu,\nu}P'_{\mu\nu}
\]

directly from differentiated Gaussian theta atoms. For one real pair
coefficient $p'$, the reservoir

\[
G_{\rm res}=-i\partial_x+\frac{i p'}2,
\qquad L_{\rm res}=1
\]

has positive storage and exact Green defect

\[
\partial_x(i\bar q t)-ip'\bar q t.
\]

This cancels the visible $+ip'\bar r s$ term whenever the two carriers have
the same local polarization. The reservoir also supports an explicit
homogeneous mode for every complex spectral parameter.

## Coupled audit

Two exact lifts now succeed separately:

- the diagonal lift $q=r$, which preserves polarization and cancels the
  Green bulk term; and
- the exponential potential lift
  $q_\alpha=\exp(P/2-i\alpha x)$, which closes the reservoir pencil for
  every $\alpha$.

Lean computes their compatibility rather than assuming it. On the concrete
centered theta mode, the diagonal lift closes exactly if

\[
K=\frac{p'}2u_\alpha.
\]

Therefore one uncoupled scalar channel does not yet identify the two lifts.
The next admissible object is a coupled positive CAP cell whose off-diagonal
transport realizes the affine theta source while its skew primitive-pair
component supplies the required Green flux.

## Formal artifacts

- `NativeContinuousThetaPairPotential.lean`: ordered primitive-pair algebra.
- `NativeContinuousThetaPrimitiveAtoms.lean`: actual Gaussian atoms, smooth
  jets, finite termwise differentiation, and finite potential derivative.
- `NativeContinuousThetaPairReservoirCell.lean`: positive static cell.
- `NativeContinuousThetaDynamicPairReservoir.lean`: differential reservoir,
  arbitrary-parameter mode, and genuine finite-cutoff instantiation.
- `NativeContinuousThetaCoupledPairCell.lean`: diagonal polarization,
  Green cancellation, and exact transport compatibility.
- Corresponding audit modules under `EEPRH/Tests`.

## Scientific boundary

This execution materially advances the positive continuous Green route, but
does not prove RH. It derives the reservoir flux from primitive theta atoms
and proves a positive arbitrary-parameter reservoir exists. The remaining
theorem is the coupled positive cross-carrier intertwiner. Assuming the
required polarization match would merely rename that theorem, so it remains
explicit in the formal interface.
