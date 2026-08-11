# The positive Hat/CAP canonical connection: exact intended proof

![Proof roadmap](assets/eep-positive-hat-cap-canonical-connection-plan-v1.png)

## 1. Executive distinction

Several genuinely matrix- and operator-valued parts of the proposed EEP
spectral architecture are already formalized:

1. the authenticated five-role, twenty-two-occurrence Hat/CAP carrier;
2. the chirality-twisted positive metric
   \[
   P=JG=\begin{pmatrix}3&2\\2&3\end{pmatrix}>0;
   \]
3. the visible/detail scale-memory colligation and the full two-sided
   hierarchy unitary;
4. the authenticated cross-role Fold tangent and centered scale
   differential;
5. the full-carrier self-adjoint operator and its unitary Cayley package; and
6. the explicit arithmetic transfer
   \[
   \Theta_\omega(z)=
   \frac{\xi(\tfrac12-\omega-iz)}
        {\xi(\tfrac12+\omega-iz)}
   \]
   together with its modulo-Hat quotient/carry convolution.

What is not yet proved is that these are two descriptions of **one positive
causal system**.  Existing Lean theorems establish the geometric positive
transport and the arithmetic transfer separately.  The missing theorem must
identify the positive geometric connection's transfer function with
`Theta_omega` while preserving all roles, occurrences, chiralities, and
hierarchy details.

The cleanest formulation is a positive-kernel factorization.  It is
equivalent to constructing the desired canonical-system Hamiltonian, but it
states the non-circular acceptance condition more transparently.

## 2. The exact object to construct

For every regulator `omega > 0`, define the arithmetic Pick/de Branges
kernel

\[
\mathcal K_\omega(z,w)
=
\frac{1-\Theta_\omega(z)\overline{\Theta_\omega(w)}}
     {-i(z-\overline w)}.
\tag{1}
\]

Construct, without using a zero of `xi`, a critical-line hypothesis, or
innerness of `Theta_omega`, a multichannel Hat/CAP feature map

\[
\Phi_{\omega,n}(z):
\mathbb C
\longrightarrow
\mathcal C_n,
\tag{2}
\]

where `C_n` retains:

- all five arithmetic roles: prime, Archimedean, pole, collar, boundary;
- all twenty-two authenticated CAP occurrences;
- both chiral polarizations;
- visible and scale-memory components; and
- the remainder coordinate inside one modulo-Hat collar.

The feature map must be compiled from the already explicit mixed row
`h_omega`, its logarithmic kernel `k_omega`, and the quotient/carry rule.  It
must not be chosen by taking a square root of the desired kernel.

The target finite identity is

\[
\mathcal K_{\omega,N}(z,w)
=
\sum_{|n|\le N}
\Phi_{\omega,n}(w)^*P\Phi_{\omega,n}(z)
+\mathcal B_{\omega,N}(z,w),
\tag{3}
\]

where:

- `P` is the already proved chirality-twisted positive CAP metric;
- `B_{omega,N}` is exactly the pair of exposed outer collars;
- every internal collar cancels by the existing scale-memory colligation;
  and
- `K_{omega,N}` is the transfer kernel of the finite arithmetic cutoff, not
  a kernel defined from the right side.

The completed theorem is

\[
\boxed{
\mathcal K_\omega(z,w)
=
\sum_{n\in\mathbb Z}
\Phi_{\omega,n}(w)^*P\Phi_{\omega,n}(z)
}
\tag{4}
\]

for all `omega > 0` and all `z,w` in the upper half-plane.

Equation (4) is the genuinely nontrivial positive matrix/operator-valued CAP
connection.  It couples arithmetic roles and hierarchy scales because each
`Phi_{omega,n}` is a complete role-by-occurrence-by-chirality state at scale
`n`; it is not a common scalar multiplier.

## 3. Physical interpretation

The completed geometric work has built a lossless multichannel pipe network:
the pipes, valves, chiral return channels, local reservoirs, and scale
translation all conserve positive energy.

The arithmetic work has independently computed the exact frequency response
of the prime/gamma/pole input: `Theta_omega`.

Those facts do not yet show that the arithmetic signal is the signal carried
by the positive pipe network.  A lossless network can realize many transfer
functions, and a unimodular transfer function can have negative delay.

The feature map `Phi` is the missing wiring diagram.  It says exactly how a
prime pulse enters the five-role Hat junction, how gamma and pole
compensation occupy the paired channels, how the carry advances one collar,
and how the retained detail becomes positive stored energy.  Equation (3)
is conservation of energy for one finite piece of that wired network.

Multiplying both exposed endpoint energies by the same theta density did not
provide this wiring: the density cancels from their ratio.  The required
connection is off-diagonal.  It transfers energy between roles and between
successive collars.

## 4. Intended proof

### Step 1 — Define the primitive role feature

At one collar, arithmetize the explicit coefficients from:

- the prime-power coefficient `c_omega`;
- the gamma/pole kernel `g_omega`;
- their mixed row `h_omega`;
- the logarithmic kernel `k_omega`; and
- the modulo-Hat carry `kappa(r,rho)`.

Route these coefficients through the already authenticated role/occurrence
incidence table.  The result is a local vector

\[
\phi_{\omega,n,r}(z)
\in
\mathbb C^{5\times22\times2}\oplus\mathcal M_n.
\tag{5}
\]

The two-valued factor is chirality.  `M_n` is the existing scale-memory
channel.  No positivity or zero-location statement enters this definition.

### Step 2 — Prove the one-collar Green/Pick identity

Using only the Fold tangent, the CAP incidence boundary, conjugation, and the
local source coefficients, prove

\[
\mathcal K_{\omega,n+1}(z,w)
-\mathcal K_{\omega,n}(z,w)
=
\Phi_{\omega,n}(w)^*P\Phi_{\omega,n}(z)
+B_{\omega,n+1}(z,w)-B_{\omega,n}(z,w).
\tag{6}
\]

This is the load-bearing finite symbolic identity.  Its acceptance test is
strict: after expanding both sides, it must reduce to the authenticated CAP
incidence and the explicit quotient/carry coefficients.  It may not use
`Theta_omega` innerness, a zero-free region, endpoint admission, or a square
root of the left side.

### Step 3 — Obtain positivity locally

The matrix `P` is already proved positive definite.  Therefore, for every
finite list `z_j` and scalars `a_j`, equation (6) gives

\[
\sum_{j,k}\overline{a_j}a_k
\Phi_{\omega,n}(z_j)^*P\Phi_{\omega,n}(z_k)
=
\left\|\sum_j a_jP^{1/2}\Phi_{\omega,n}(z_j)\right\|^2
\ge0.
\tag{7}
\]

Lean need not introduce an arbitrary matrix square root: the existing
sum-of-squares normal form for `P` can prove (7) directly.

### Step 4 — Telescope through the Hat hierarchy

Sum (6) over `|n| <= N`.  The previously proved scale-memory unitary cancels
every internal collar.  Only the two genuine cutoff collars remain:

\[
\mathcal K_{\omega,N}(z,w)
=
\sum_{|n|\le N}
\Phi_{\omega,n}(w)^*P\Phi_{\omega,n}(z)
+\mathcal B_{\omega,N}(z,w).
\tag{8}
\]

This is precisely (3).  Unlike the earlier endpoint packet calculation, the
middle term is a scale-indexed positive Gram sum and therefore does not
cancel from a normalized ratio.

### Step 5 — Pass to the completed carrier

Use the already proved analytic tail decay and quotient/carry convergence to
show:

\[
\mathcal B_{\omega,N}(z,w)\to0,
\qquad
\mathcal K_{\omega,N}(z,w)\to\mathcal K_\omega(z,w),
\tag{9}
\]

and that the Gram series in (8) converges locally uniformly.  This proves
(4) without assuming its positivity.

### Step 6 — Recover the canonical Hamiltonian

The positive kernel (4) defines the completed CAP feature Hilbert space.
Ordering it by the Hat inflation filtration gives a nested family of
subspaces.  The Radon--Nikodym derivative of the associated matrix-valued
energy measure is the canonical Hamiltonian `H_omega(x)`, satisfying

\[
H_\omega(x)\succeq0,
\qquad
Y'(x,z)=zJH_\omega(x)Y(x,z).
\tag{10}
\]

The finite transfer matrices from (6) converge to the transfer of (10), and
the transfer identification in (4) proves that its boundary function is
exactly `Theta_omega`.

### Step 7 — Spectral conclusion

Positivity of (4) makes `Theta_omega` a Schur/inner transfer on the future
half-plane.  The established causal-kernel criterion then gives

\[
\zeta(s)\ne0
\quad\text{for}\quad
\operatorname{Re}s>\frac12+\omega.
\tag{11}
\]

If Steps 1--6 are proved uniformly for every `omega > 0`, then letting
`omega` decrease to zero gives the strict right-half critical-strip
zero-free region.  The functional equation supplies the reflected half, so
all nontrivial zeros lie on `Re(s)=1/2`.

This last implication is standard once (4) is independently established.
Constructing and proving (4) for all positive regulators is the RH-strength
part of the program.

## 5. Why this has not already been proved

| Existing construction | What it proves | What it does not prove |
|---|---|---|
| Positive chiral CAP metric | local positive energy on two chiral channels | arithmetic transfer equals its transfer function |
| Cross-role Fold incidence | exact coupling of five roles on each occurrence | positive causal continuation across all scales |
| Centered scale differential | nontrivial role/scale defect and signed Mellin coefficient | an all-plane positive Gram factorization |
| Scale-memory colligation | lossless visible/detail routing | canonical Euler current inhabits its future subspace |
| Full-carrier Cayley unitary | bounded packaging without scalar collapse | Xi-zero graph admission |
| Modulo-Hat carry formula | exact arithmetic convolution giving `Theta_omega` | positivity/innerness for every `omega > 0` |
| Scalar theta energy | positive common density | off-diagonal role/scale wiring; it cancels exactly |

Thus the proposed connection is familiar because all of its **marginals**
already exist.  What remains is the joint factorization (6)--(4).

## 6. Non-circular acceptance tests

The construction counts as an independent proof only if all of the following
hold:

1. `Phi` is defined before any Xi zero is introduced.
2. Every coefficient is traced to authenticated CAP incidence and the
   explicit prime/gamma/pole mixed row.
3. Positivity follows from the fixed chiral metric and a local sum of
   squares, not from assuming `Theta_omega` is Schur or inner.
4. The transfer identity is proved by finite algebra and telescoping.
5. Tail convergence is established independently of zero location.
6. The same construction works compatibly for every `omega > 0`.
7. Lean's final RH theorem contains no endpoint-admission, critical-line,
   zero-free, positive-Hamiltonian, or universal-completion hypothesis.

If the finite identity (6) fails, the failure will identify the exact
arithmetic role or scale seam that cannot be represented by the present CAP
incidence.  If it succeeds but positivity or convergence fails, that will
locate the obstruction equally precisely.  No outcome should be promoted to
an RH proof until all seven tests pass.

## 7. Execution result: signed connection promoted, positive compatibility isolated

The execution audit found that the long-form spike had already derived more
of Steps 1--4 than the earlier ledger recorded.  In particular, Sections
4.139 and 4.145--4.147 already contain:

1. the determinant-one projective Hat parent congruence;
2. the exact adjacent-regulator parent-plus-arithmetic-shell identity;
3. explicit signed Kolmogorov rows for each compensated prime--pole collar;
4. a candidate contraction obtained as a compression of the unsigned legal
   routing dilation;
5. the exact compatibility defect; and
6. the vanishing-defect promotion estimate.

These algebraic and functional-analytic steps are now promoted into Lean in
`NativeHatCAPSignedPickConnection.lean`.  Lean proves the projective
cross-difference identity, its Pick-numerator congruence, the exact signed
parent/shell decomposition, the finite defect bound

\[
-(2\|x\|\|e\|+\|e\|^2)
\leq
\|x\|^2-\|Qx+e\|^2,
\]

and the completed conclusion that bounded positive rows plus
\(e_n\to0\) force nonnegative limiting energy.

The execution also formalizes the logical separation: contractivity of the
ambient positive Hat/CAP routing does not by itself force compatibility with
an independently prescribed arithmetic negative row.  A one-dimensional
contractive countermodel has nonzero defect and negative signed energy.

Accordingly, the remaining part of (4) is not the finite parent/shell
factorization.  It is the arithmetic compatibility estimate

\[
\boxed{
\mathsf E_{J,L}\longrightarrow0
\text{ on every compact disk set, uniformly through }
\varepsilon_L\downarrow0.
}
\]

The scalar outer residual is already the exact compensated Chebyshev tail.
The unresolved statement is decay of the complete vector defect containing
the coarse, detail, gamma, parent, port-ordering, and outer-collar channels.
The long-form residue calculation shows why this is load-bearing: an
off-critical zero creates a nonvanishing expanding component of precisely
that vector defect.  Thus proving its uniform decay across the whole disk is
the RH-strength continuation theorem, not a consequence of the presently
authenticated finite incidence identities.
