# Conditional Hat Green energy versus Euler--Mellin flux

## Execution status — 2026-08-07

The approved construction has now been executed through the exact finite
Green ledger.  It produced a normalization theorem and a precise dependency
classification, rather than an unconditional arithmetic identification.

| Gate | Result |
|---|---|
| Complex/Hermitian conditional Green carrier | **Complete** |
| Uniform conditional mean versus PF/Hilbert normalization | **Complete; the two coarsenings are provably different** |
| Source-faithful two-carrier Euler seed | **Complete** |
| Isometric hierarchy current and successor coherence | **Complete** |
| Exact conversion of PF occurrence detail to conditional Green energy | **Complete with derived factor 20 and explicit normalization seam** |
| Arithmetic identification with the source-facing Mellin radicand | **Precisely characterized; not derived** |
| Boundary-corrected finite Green ledger | **Complete conditional on the displayed identification** |
| Closed finite passivity and left-half-plane consequence | **Complete conditional on the displayed identification** |
| Completed unconditional identification at every native Xi zero | **Not proved; equivalent to the previously isolated Mellin selection law** |
| Unconditional RH conclusion | **Not proved** |

![One current, two meters: the exact remaining theorem](assets/eep-one-current-two-meters-proof-roadmap-v1.png)

The new unconditional identity is

\[
  \|D^{\mathrm{PF}}_{s,n}\|^2
  =
  20\,\mathcal G^{\mathrm{cond}}_{s,n}
  +\Delta^{\mathrm{norm}}_{s,n}.
\]

The factor $20$ is derived, not selected: there are ten authenticated
source addresses and the native trace-mode realization has squared norm
factor two.  The signed seam

\[
  \Delta^{\mathrm{norm}}_{s,n}
  =20\,\|\mathbb E_{\mathrm{unif}}X_{s,n}\|^2
   -2\,\|C_{\mathrm{PF}}X_{s,n}\|^2
\]

records the exact difference between the uniform value coarsening and the
square-root PF amplitude coarsening.  Lean also proves that those two maps
already differ on one authenticated `H`-child impulse, so the seam cannot be
silently discarded.

Define the remaining finite arithmetic equality by

\[
  20\,\mathcal G^{\mathrm{cond}}_{s,n}
  +\Delta^{\mathrm{norm}}_{s,n}
  =\mathcal R^{\mathrm{Mellin}}_{s,n}.
\]

Lean proves that this proposition is exactly the earlier role-separated
source/occurrence energy match.  If it holds at a closed finite Euler
boundary, then

\[
  \|\psi\|^2
  =\|T_s\psi\|^2+
    20\,\mathcal G^{\mathrm{cond}}_{s,n}
    +\Delta^{\mathrm{norm}}_{s,n},
\]

and the last two terms are jointly nonnegative because their sum is the
squared norm of the genuine PF occurrence detail.  Therefore $T_s$ is
contractive; for a nonzero mode this forces

\[
  \operatorname{Re}(s)\le\tfrac12.
\]

This establishes why the remaining arithmetic equality is load-bearing.  It
cannot be counted as an already proved consequence of the current primitive
incidence laws: at a closed nonzero mode it already contains the forward
critical-line conclusion.  The completed universal form was previously
proved equivalent to `NativeXiMellinModeSelection`, which reflection turns
into the full native critical-line law.

## Executive answer

This step is familiar because nearly all of its two sides have already been
constructed independently.

On the geometric side, Wave 73 proves that source-addressed Hat fields carry
an exact conditional-expectation Green law:

\[
  \mathbb E[X^2]
  =
  \mathbb E[X]^2+
  \mathbb E[(X-\mathbb E[X])^2].
\]

On the arithmetic side, earlier work proves:

1. the normalized bilateral theta transform is the completed function
   \(\Xi\);
2. the canonical weighted Euler--Mellin current exists and converges;
3. the hierarchy multiplier is \(m_s\);
4. its signed scale flux is

   \[
     \Phi_s=(1-m_s^2)|M_s|^2;
   \]

5. nonnegativity of \(\Phi_s\) at every nontrivial \(\Xi\)-zero is exactly
   the forward critical-line inequality.

What is not yet proved is that the **positive scale-detail term obtained by
coarsening the source-addressed Hat current is this particular signed
arithmetic flux**.  The two formulas are presently two accurate readings of
separately constructed objects.  The missing theorem must show that both
readings arise from one canonical Euler current.

![One current, two descriptions](assets/eep-conditional-green-final-bridge-v1.png)

## Physical intuition

The Hat hierarchy is the lossless multiscale plumbing.  Conditional
expectation is the valve that replaces a fine collar by the visible coarse
flow.  The Green energy measures the fine eddies retained behind that valve.

The Euler--Mellin construction is the prescribed arithmetic forcing: prime
pulses, the Archimedean theta/Gamma stream, and pole compensation.  Under one
logarithmic scale step, its visible mode is multiplied by \(m_s\).

The remaining theorem says that the arithmetic stream really passes through
the same Hat valve:

\[
  \text{Hat coarsening of the Euler current}
  =
  \text{Euler scale transport}
  +
  \text{its genuine exterior boundary defect}.
\]

At a completed \(\Xi\)-zero the exterior defect closes.  The scale
multiplier is then the eigenvalue of a contractive conditional expectation
on a nonzero state.  This is what turns geometric positivity into the
critical-line inequality.

## What has already been proved

| Component | Existing result |
|---|---|
| Ten-element Hat source address | `hSourceAddressEquiv` |
| Canonical finite Euler values on those addresses | `sourceAddressedEulerField` |
| Pointwise native Fold laws | `gradedEulerRoleField_foldPA`, `gradedEulerRoleField_foldOC` |
| Coarse Fold plus covariance memory | `coarseFoldPA_with_covariance`, `coarseFoldOC_with_covariance` |
| Two-level hierarchy coherence | `grandchildExpectation_fold_eq_totalCovariance` |
| Flat finite arithmetic two-cell | `nativeGradedConditionalFold2Cell_flat` |
| Positive finite Green identity | `realSlotEnergy_eq_mean_add_green` |
| Nonnegative Hat detail energy | `conditionalGreenEnergy_nonneg` |
| Complete uniform evaluation carrier | `nativeConditionalFoldTwoCarrierResolution` |
| Canonical weighted Euler--Mellin current | earlier weighted-state and cutoff modules |
| Global theta--Xi transform identity | `normalizedCenteredThetaMellinTransform_eq_centeredXiEEP` |
| Exact parameter-weighted flux formula | `parameterWeightedVisible_greenLedger` |
| CAP collar coefficient equals scale-flux coefficient | `capCollarCoefficient_mul_visibleEnergy_eq_scaleFlux` |
| Flux sign at a Xi zero iff forward half-plane condition | `zero_le_weightedState_scaleFlux_iff_of_nativeXiEEP_eq_zero` |

The older CAP/Mellin comparison therefore did identify the arithmetic
coefficient.  It did **not** prove that the new positive conditional Hat
detail channel is the carrier of that coefficient.  Wave 73 supplies the
previously missing positive channel; the next proof must connect it to the
already completed arithmetic side without defining either from the other.

## The precise objects to construct

### 1. One canonical finite current

For a cutoff \(n\) and parameter \(s\), define a complex or Hermitian
source-addressed field

\[
  X_{s,n}:\mathcal A_n\longrightarrow\mathbb C,
\]

where \(\mathcal A_n\) is the genuine depth-\(n\) Hat source-address fibre.
Its coordinates are generated only from:

- the finite prime-power source;
- the finite Archimedean theta source;
- pole compensation;
- the two authenticated Fold rules;
- occurrence orientation/chirality; and
- Hat substitution/refinement.

No zero of \(\Xi\), sign condition, or centeredness assertion may enter this
definition.

The existing `sourceAddressedEulerField` is the depth-one value-level seed.
The new object extends it coherently through every hierarchy level and equips
it with the positive energy structure.

### 2. The canonical intertwiner

Let \(\Psi_{s,n}\) be the existing finite weighted theta/Euler cutoff state.
Construct

\[
  J_{s,n}\Psi_{s,n}=X_{s,n}.
\]

This is not a generic serializer.  Both sides must be two descriptions of
the same finite primitive source data.  Prove:

#### Source faithfulness

Every prime, Archimedean, pole, collar, and boundary coordinate agrees with
its already authenticated finite Euler source.

#### Energy faithfulness

\[
  \|J_{s,n}\Psi_{s,n}\|_{\mathrm{Hat},n}^{2}
  =
  \|\Psi_{s,n}\|_{mathrm{Mellin},n}^{2}.
\]

#### Refinement compatibility

\[
  J_{s,n+1}\,R^{\mathrm{Euler}}_n
  =
  R^{\mathrm{Hat}}_n\,J_{s,n}.
\]

#### Fold compatibility

The two pointwise Fold signatures commute with `J`, including their
covariance memory.

These properties make `J` an energy-faithful intertwiner, not a projection
from the tile system into unrelated scalar coordinates.

## The load-bearing finite theorem

Let \(C_n\) be Hat conditional expectation/coarsening and let \(T_{s,n}\)
be the existing finite Euler--Mellin scale transport.  Construct the boundary
defect \(\beta_{s,n}\) from the same finite prime, theta, and pole sources and
prove the commuting identity

\[
  \boxed{
  C_n J_{s,n+1}\Psi_{s,n+1}
  =
  J_{s,n}T_{s,n}\Psi_{s,n}
  +\beta_{s,n}.}
\]

This is the central theorem.  It says that Hat coarsening and arithmetic
scale transport are the same operation on the canonical current, modulo the
actual finite exterior seam.

The proof must be a finite symbolic calculation:

1. expand \(X_{s,n+1}\) over authenticated child addresses;
2. group occurrences by their parent address;
3. apply the two exact Fold/covariance identities;
4. cancel paired internal seams using orientation and chirality;
5. identify the uncancelled prime, Archimedean, and pole terms with the
   finite Euler boundary \(\beta_{s,n}\).

No analytic continuation or zero argument is needed at this stage.

## The finite Green consequence

Apply the already proved conditional Green identity to
\(J_{s,n+1}\Psi_{s,n+1}\).  Orthogonally split the detail channel into:

\[
  D_nX_{s,n+1}
  =
  D^{\mathrm{arith}}_nX_{s,n+1}
  \oplus
  D^{\mathrm{scale}}_nX_{s,n+1}
  \oplus
  D^{\mathrm{boundary}}_nX_{s,n+1}.
\]

The intended finite identity is

\[
  \boxed{
  \|D^{\mathrm{scale}}_nX_{s,n+1}\|^2
  =
  \Phi_{s,n}
  + B_{s,n+1}-B_{s,n},}
\]

where

\[
  \Phi_{s,n}
  =(1-m_s^2)|M_{s,n}|^2
\]

is the already defined parameter-weighted Euler--Mellin scale flux and
\(B_{s,n}\) is the explicitly constructed exterior seam energy.

The left side is nonnegative because it is a genuine squared norm.  The
right side is not declared nonnegative; its sign is a theorem only after
telescoping and closing the boundary at a \(\Xi\)-zero.

This formulation avoids the failure of earlier attempts that tried to equate
a nonnegative square directly with a sign-changing flux at every parameter.
Away from a zero, the boundary term is present and can carry the difference.

## Telescoping and completion

Sum the finite identity through depth \(N\).  The covariance tower law and
opposite orientations cancel every internal seam:

\[
  \sum_{n<N}\|D^{\mathrm{scale}}_nX_{s,n+1}\|^2
  =
  \sum_{n<N}\Phi_{s,n}+B_{s,N}-B_{s,0}.
\]

Then prove independently:

1. the finite currents form a Cauchy family in the positive energy carrier;
2. the evaluation representatives converge in the complete uniform carrier;
3. the two-carrier readout maps commute with the limit;
4. the theta tails vanish uniformly on compact parameter sets; and
5. the limiting exterior seam is the already proved normalized theta
   transform, hence `centeredXiEEP`.

The global result is the boundary-corrected identity

\[
  \mathcal G_{\mathrm{scale}}(J_s\Psi_s)
  =
  \Phi_s+\mathcal B_s,
\]

with

\[
  \mathcal B_s=0\quad\text{whenever}\quad\Xi(s)=0.
\]

## Critical-line deduction after the bridge

At a nontrivial zero, boundary closure gives

\[
  0\le
  \mathcal G_{\mathrm{scale}}(J_s\Psi_s)
  =
  (1-m_s^2)|M_s|^2.
\]

The existing nonvanishing theorem gives \(M_s\ne0\), so

\[
  m_s\le1
  \quad\Longrightarrow\quad
  \operatorname{Re}(s)\le\tfrac12.
\]

Apply the already proved reflection symmetry to \(1-s\) to obtain

\[
  \operatorname{Re}(s)\ge\tfrac12.
\]

Therefore

\[
  \operatorname{Re}(s)=\tfrac12,
\]

after which the existing Mathlib bridge yields `RiemannHypothesis`.

![Proof roadmap](assets/eep-conditional-green-rh-proof-roadmap-v1.png)

## Proposed Lean execution order

### Gate 1 — complex positive conditional Green

Generalize the real finite Green module to Hermitian-valued source fields:

```lean
def complexConditionalGreenEnergy ... : ℝ

theorem complexSlotEnergy_eq_mean_add_green ...
theorem complexConditionalGreenEnergy_nonneg ...
```

### Gate 2 — hierarchy-native Euler field

```lean
def FiniteSourceAddressedEulerCurrent (n : ℕ) (s : ℂ) := ...

theorem finiteSourceAddressedEulerCurrent_sourceFaithful ...
theorem finiteSourceAddressedEulerCurrent_refines ...
```

### Gate 3 — canonical two-carrier intertwiner

```lean
def eulerToConditionalHat (n : ℕ) (s : ℂ) : ...

theorem eulerToConditionalHat_energy ...
theorem eulerToConditionalHat_refinement ...
theorem eulerToConditionalHat_fold ...
```

### Gate 4 — finite coarsening/transport identity

```lean
def finiteEulerHatBoundaryDefect (n : ℕ) (s : ℂ) := ...

theorem conditionalExpectation_eulerToConditionalHat ... :
  C n (J (n+1) s (Psi (n+1) s)) =
    J n s (T n s (Psi n s)) + boundaryDefect n s
```

### Gate 5 — finite scale-detail Green identity

```lean
theorem finiteEulerConditionalScaleGreen ... :
  scaleDetailEnergy n s =
    finiteParameterWeightedFlux n s +
      boundaryEnergy (n+1) s - boundaryEnergy n s
```

### Gate 6 — completion

Use the proved covariance tower, uniform Fold completion, weighted theta
convergence, and global theta--Xi identity to obtain:

```lean
theorem completedEulerConditionalScaleGreen ... :
  completedScaleGreen s =
    parameterWeightedVisibleScaleFlux ... + centeredBoundaryEnergy s
```

### Gate 7 — zero, reflection, RH

```lean
theorem forwardHalfPlane_of_nativeXiZero ...
theorem criticalLine_of_nativeXiZero ...
theorem eep_riemannHypothesis : RiemannHypothesis := ...
```

Gate 7 is entered only after Gates 1--6 contain no zero-location or
centeredness premise except the final boundary specialization.

## Non-circular acceptance tests

The proof is accepted only if all of the following hold.

1. `J` is defined for every parameter before a zero is assumed.
2. Its address map comes from authenticated Hat substitution data.
3. Its arithmetic weights come from the already constructed finite Euler
   source, not from a desired norm defect.
4. The finite coarsening identity is proved occurrence by occurrence.
5. The positive term is an actual norm of a named Hat detail projection.
6. The exterior defect is constructed before being identified with \(\Xi\).
7. Compact convergence and tail vanishing are proved independently.
8. No theorem assumes nonnegative parameter-weighted flux, forward
   admission, critical-line location, or RH.

## Gate-4 execution finding

Gate 4 was executed in the strongest form supported by the existing
carriers.  The source-addressed current, two coarsenings, normalization seam,
and PF detail are all constructed independently.  Their exact finite energy
identity is proved.  What does **not** follow from those definitions is the
further identification of that PF detail with the parameter-weighted
Euler--Mellin radicand.

The formal classification is

```lean
HasFiniteConditionalGreenEulerMellinIdentification cutoff point state
  ↔
RoleSeparatedSourceOccurrenceEnergyMatch cutoff point state
```

and, at a closed finite Euler boundary, this becomes equality with the
weighted Mellin defect.  Hence an independent proof of the identification on
a nonzero closed mode immediately supplies the forward half-plane theorem.
The proposed proof does not fail because of missing complex positivity,
hierarchy coherence, or a normalization mistake; all three have now been
resolved.  It stops at the arithmetic-specific identification itself.

Primary new modules:

- `EEPRH/AnalyticEEP/NativeEEPConditionalFoldHermitianGreen.lean`
- `EEPRH/AnalyticEEP/NativeEEPConditionalGreenPFNormalizationBoundary.lean`
- `EEPRH/AnalyticEEP/NativeEEPSourceAddressedTwoCarrierIntertwiner.lean`
- `EEPRH/AnalyticEEP/NativeEEPSourceAddressedEulerHierarchy.lean`
- `EEPRH/AnalyticEEP/NativeEEPConditionalGreenEulerMellinFiniteBridge.lean`

All focused builds and axiom audits pass.  The audited theorems depend only
on Lean/Mathlib's standard `propext`, `Classical.choice`, and `Quot.sound`.

## Common-source residual execution

The next approved step has now also been executed.  Lean packages the three
canonical faces at one parameter into
`FiniteEulerHatMellinCommonSource`:

1. the source-addressed phase values and positive ten-occurrence Hat seed;
2. the full weighted theta--Mellin `L²` state; and
3. the completed paired Mellin Hat mode with its finite collar/tail split.

The package proves both existing intertwinings:

\[
  \mathsf{phaseSynthesis}
    (\mathsf{PFCoarsen}(X_{s,n}))
  =P_{s,n},
\]

and

\[
  \mathsf{weightedMellinHatSynthesis}(\Theta_s)
  =\Psi_s,
  \qquad
  \Psi_{s,L}^{\mathrm{visible}}+
  \Psi_{s,L}^{\mathrm{boundary}}=\Psi_s.
\]

This removes ambiguity about whether the analytic carrier or the finite Hat
carrier had still to be constructed.  Both exist and use the same spectral
parameter.  It does **not** identify their energies merely by placing them in
one record.

Lean now defines the exact residual

\[
  R_{n,s}(\psi)
  =20\,\mathcal G_H(X_{s,n})+\Delta^{\mathrm{norm}}_{s,n}
    -\mathsf{sourceFacingDetailRadicand}_{n,s}(\psi).
\]

It proves

\[
  R_{n,s}(\psi)=0
  \iff
  \mathsf{HasFiniteConditionalGreenEulerMellinIdentification}
    (n,s,\psi),
\]

and, at a closed finite Euler boundary,

\[
  R_{n,s}(\psi)
  =\|D^{\mathrm{PF}}_{s,n}\|^2
   -\bigl(1-m_s^2\bigr)\|\psi\|^2.
\]

The non-circularity audit is decisive.  The occurrence expression on the
left is independent of the visible input `ψ`.  If the same finite identity
were asserted for both `ψ = 0` and any nonzero `ψ`, Lean derives

\[
  (1-m_s^2)\|\psi\|^2=0,
  \qquad m_s=1,
  \qquad \operatorname{Re}(s)=\tfrac12.
\]

Therefore, away from the center line, no state-independent occurrence law
can prove the identification for every visible input.  This does not refute
a theorem for the one canonical Euler mode.  It proves that such a theorem
must use a genuine occurrence-level arithmetic--theta intertwiner; it cannot
follow from the PF occurrence norm, common parameter, or bounded Mellin
synthesis alone.

The planned telescoping and completion gates were consequently not entered:
doing so before proving `R_{n,s}(Ψ_s)=0` would transport the same unproved
identity to the limit.  The exact next mathematical object is a local map
whose **input cells carry the theta scale profile itself**, not only the ten
scalar finite-Euler values, and whose Hat coarsening is proved to produce the
Mellin multiplier on the canonical current.

Primary additional module:

- `EEPRH/AnalyticEEP/NativeEEPEulerHatMellinCommonSourceResidual.lean`

The focused source and audit builds pass, and all new endpoint theorems have
only the standard `propext`, `Classical.choice`, and `Quot.sound`
dependencies.
