# The oriented Hat/CAP repair: intended proof and exact acceptance gates

> **Execution status.** The adjacent-degree oriented carrier and its exact
> signed-flux identity are complete and machine checked. The subsequent
> finite common-colligation gate fails for the currently authenticated
> Fold-by-scale prism: after Euler exterior closure, its nonzero collar trace
> vanishes exactly at `sigma = 1/2`. See
> `EEP_ORIENTED_KREIN_MEMORY_REPAIR_EXECUTION_REPORT.md`.

![Why the positive prism fails and the oriented repair](assets/eep-positive-prism-oriented-repair-v1.png)

## 1. Executive statement

The positive-prism route failed for a structural reason.  Its event energy is
a norm square and hence is always nonnegative, whereas the scale-facing flux

\[
  \Phi_{\rm scale}(m,x)
  =2m^2(1-m^2)\lVert x\rVert^2
\]

is positive for `m < 1`, zero for `m = 1`, and negative for `m > 1`.
No different positive norm on the same one-sided carrier can repair that sign
mismatch.

The proposed repair is to retain both oriented scale roles.  Its quadratic
ledger is a **difference** of two positive channel energies.  The negative
sign records reversed boundary orientation; it is not a claim of negative
physical energy.

This idea is not entirely new to the project.  Signed Green ports, oriented
seams, chiral pairs, positive CAP embeddings, reflection channels, and a
global symmetric pencil already exist.  What remains new is one common,
incidence-derived arithmetic--scale colligation whose boundary theorem
couples the canonical Euler current to the oriented scale ledger.

## 2. What already exists and what does not

| Object | Status |
|---|---|
| Signed degree-two Green port | Complete |
| Exact signed flux `2m²(1-m²)||x||²` | Complete |
| Fold-by-scale product prism and cellular boundary | Complete |
| Oriented scale seams and finite telescoping | Complete |
| Positive chiral CAP embedding and symmetric pencil | Complete |
| Two-channel reflection carrier | Complete |
| Positive-prism equality on the strict right | Refuted |
| One common `J`-conservative arithmetic--scale colligation | Not constructed |
| Proof that the canonical Euler chain obeys that colligation | Not proved |
| Incidence-derived positive-sector admission, if the operator route is used | Not proved |

The crucial distinction is that the existing signed objects describe the
scale boundary correctly, while the existing arithmetic objects describe the
Euler boundary correctly.  They have not been proved to be the two exposed
faces of one parameter-independent cellular conservation law.

## 3. The minimal oriented carrier

Let `H` be the degree-two parent Hilbert carrier and let

\[
  W:H\longrightarrow H_{\rm occ}
\]

be the already-proved isometric occurrence lift.  Define the adjacent-degree
oriented state

\[
  \kappa_m(x)
  :=\bigl(\sqrt2\,mWx,\;\sqrt2\,m^2Wx\bigr)
  \in H_{\rm occ}\oplus H_{\rm occ}.
\]

The first component is the outward degree-one channel and the second is the
inward degree-two channel.  Fix the fundamental orientation operator

\[
  J=\begin{pmatrix}I&0\\0&-I\end{pmatrix}
\]

before choosing any spectral parameter.  Its Green form is

\[
  [z,w]_J:=\langle Jz,w\rangle.
\]

Then the first finite theorem is the purely algebraic identity

\[
\begin{aligned}
  [\kappa_m(x),\kappa_m(x)]_J
    &=2\lVert mWx\rVert^2-2\lVert m^2Wx\rVert^2\\
    &=2m^2(1-m^2)\lVert x\rVert^2\\
    &=\Phi_{\rm scale}(m,x).
\end{aligned}
\]

This does not use a square root of the desired defect.  The two powers of
`m` are forced by adjacent Fold degrees and `sqrt 2` is a fixed universal
normalization.

This theorem alone is only a faithful representation of the signed scale
meter.  It does not yet connect that meter to the Euler boundary.

## 4. The common cellular colligation to construct

Extend one authenticated Fold-by-scale cell with the primitive arithmetic
roles

\[
  p,\quad a,\quad o,\quad c=a\mathbin{\mathrm{Fold}}p,
  \quad b=o\mathbin{\mathrm{Fold}}c
\]

and with the two adjacent oriented scale roles.  The incidence entries may
use only:

1. the authenticated Hat/CAP occurrence table;
2. the two Fold boundaries;
3. the tangent/Leibniz rule;
4. the forced degrees `(1,1,1,2,3)`;
5. orientation and chirality signs; and
6. fixed PF occurrence weights.

They may not use `Xi = 0`, `m = 1`, the real part of a zero, or a coefficient
chosen from the desired flux mismatch.

The desired finite map is a parameter-independent colligation `U_n` whose
orientation form satisfies

\[
  U_n^*J_{n+1}U_n=J_n.
\]

Equivalently, for every finite current `Z`, its cellular Green identity is

\[
  [\kappa_{n+1}(Z),\kappa_{n+1}(Z)]_{J_{n+1}}
  -[\kappa_n(Z),\kappa_n(Z)]_{J_n}
  =\Phi_{{\rm Euler},n+1}(Z)-\Phi_{{\rm Euler},n}(Z).
\]

All internal role and occurrence seams must cancel in oppositely oriented
pairs.  The only exposed terms may be the two hierarchy collars and the
independently constructed Euler exterior boundary.

This is the actual new finite theorem.  Merely defining the left side to be
the right side would be circular.

## 5. Canonical Euler insertion

Construct the finite Euler current `Z_{N,n}(s)` using the already-authenticated
prime-power, Archimedean, pole, collar, and boundary currents.  Prove, before
assuming a zero, that it satisfies every interior row of the new colligation.

The target theorem has the schematic form

```lean
theorem canonicalEulerCurrent_obeys_orientedColligation
    (cutoff depth : Nat) (point : SpectralPoint) :
    OrientedColligationLegal
      (canonicalEulerCurrent cutoff depth point) := by
  -- primitive incidence and Fold identities only
  ...
```

The existing strict-right geometry-only closed current is the required
falsification witness.  The new arithmetic law must reject it for a concrete
local reason—for example, a failed prime/gamma/pole-to-collar incidence
equation.  If it does not, then the proposed new law is still only geometric
closedness and cannot prove the desired result.

## 6. Telescope and complete

Summing the finite identity over hierarchy levels gives

\[
  \sum_{n=0}^{L-1}(M_{n+1}-M_n)=M_L-M_0.
\]

Existing coherent refinement and theta-tail results should then justify the
limit.  The completed oriented theorem sought is

\[
  [\kappa_{m(s)}(x_s),\kappa_{m(s)}(x_s)]_J
  =\Phi_{\rm Euler}(s).
\]

At a completed Euler/Xi zero, the independently constructed Euler exterior
port closes, so `Phi_Euler(s) = 0`.  For a nonzero native mode,

\[
  2m(s)^2(1-m(s)^2)\lVert x_s\rVert^2=0.
\]

Because `m(s) > 0` and `x_s != 0`, this forces

\[
  m(s)=1,
\]

and the already-proved multiplier equivalence gives
`Re(s) = 1/2`.

This direct cellular route does not require positivity of the indefinite
form.  It requires the common colligation theorem to be genuinely derived
from primitive incidence.

## 7. Optional operator-theoretic promotion

If the result is to be presented as a Hilbert--Polya/self-adjoint spectral
construction rather than only as a cellular Green proof, the indefinite
carrier needs an independently defined positive sector.

The natural target is a graph

\[
  \mathcal P_+
  =\{(u,Cu):u\in H_+\},\qquad \lVert C\rVert\le1,
\]

where `C` is derived from normalized Hat/CAP incidence.  Then

\[
  [(u,Cu),(u,Cu)]_J
  =\lVert u\rVert^2-\lVert Cu\rVert^2\ge0.
\]

Reflection must carry the Euler state into the oppositely oriented copy.
This yields the two inequalities `m <= 1` and `m^{-1} <= 1`, hence `m = 1`.

This positive-sector membership is not presently proved.  It may not be
inserted into the definition of an admitted zero state: doing so would hide
the spectral-selection theorem in the carrier.

## 8. Acceptance and falsification gates

The construction is accepted only if all of the following hold:

1. `J` and every cellular coefficient are fixed before `s` is supplied.
2. The incidence matrix contains no zero test, critical-line test, or desired
   norm defect.
3. The oriented Green identity is proved for arbitrary legal finite currents,
   not only canonical zero modes.
4. The canonical Euler current is proved legal from its local arithmetic
   sources and Fold equations.
5. The known strict-right geometry-only closed current is rejected by an
   explicit new arithmetic incidence row.
6. The hierarchy limit follows from independent tail estimates.
7. The final theorem has no admission, passivity, centeredness, or RH
   hypothesis.

If Gate 5 fails, the current primitive rules do not distinguish arithmetic
Euler states from arbitrary geometrically closed currents.  If Gate 3 fails,
the proposed colligation was engineered from the target identity.  Either
failure stops this route cleanly.

![The exact oriented proof roadmap](assets/eep-oriented-krein-proof-roadmap-v1.png)

## 9. Lean implementation order

1. `NativeEulerCAPOrientedDegreePair.lean`
   - define `J`, `kappa`, and prove the signed scale-flux identity;
2. `NativeEulerCAPOrientedCrossRoleColligation.lean`
   - define the common incidence map and prove `U* J U = J`;
3. `NativeEulerCAPOrientedCanonicalCurrent.lean`
   - insert the finite Euler current and prove or refute its interior laws;
4. `NativeEulerCAPOrientedTelescope.lean`
   - telescope hierarchy memory and pass to completion;
5. `NativeEulerCAPOrientedZeroBoundary.lean`
   - apply exterior closure, nonvanishing, and the multiplier equivalence;
6. optional `NativeEulerCAPPositiveChiralSector.lean`
   - construct the incidence-derived contraction graph for the spectral
     interpretation.

The first module is expected to be straightforward.  The second and third
are the decisive gates.  They should be tested before any additional analytic
completion work.
