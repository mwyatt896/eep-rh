# QECC physical Green execution: exact Dirichlet-to-Neumann gate

**Date:** 9 August 2026  
**Status:** physical boundary construction complete; positive interior current equation not yet constructed

## 1. What is now compiled

The physical Wave-18b QECC H-panel supplies one exact nondegenerate segment
traversed in opposite directions by the corrected scale and boundary-return
roles.  The current Lean chain is:

1. `CAPQECCPhysicalHBacktrack` identifies the same physical segment and its
   ordered `[-X,+X]` word.
2. `CAPQECCPhysicalHBacktrackRefinement` preserves the reverse-path relation
   through every AP refinement depth.
3. `CAPQECCPhysicalHBacktrackHierarchy` places the seed in a nonempty clopen
   stationary-H hierarchy cylinder.
4. `NativeCanonicalEulerQECCPhysicalBacktrackGreen` identifies the physical
   role word with the corrected coloured Green word.
5. `NativeCanonicalEulerQECCPhysicalRoleScaleIncidence` constructs the fixed
   parameter-independent endpoint incidence row and its positive Gram energy.
6. `NativeCanonicalEulerQECCPhysicalRoleScaleStokesBoundary` constructs the
   mixed Dirichlet/normal Green pairing and proves that it equals the existing
   corrected Green mismatch at every native-Xi zero.

These steps use no zero-location, passivity, critical-line, or RH premise.

## 2. The distinction that must be preserved

For a role current `u`, the incidence Gram is

\[
  \|\partial u\|^2
  =2\|u_{\rm scale}-u_{\rm return}\|^2\ge0.
\]

For independent Dirichlet and normal currents `u` and `n`, the physical Green
boundary is

\[
  \langle\partial u,\partial n\rangle
  =2\langle u_{\rm scale}-u_{\rm return},
             n_{\rm scale}-n_{\rm return}\rangle.
\]

The corrected Euler current supplies different canonical values for these
two currents.  At a native-Xi zero the return traces close, while

\[
  u_{\rm scale}=mC,
  \qquad
  n_{\rm scale}=(1-m)C.
\]

Hence the physical Green boundary is

\[
  2m(1-m)\|C\|^2,
\]

not the raw Gram energy `2m²‖C‖²`.

`NativeCanonicalEulerQECCPhysicalDirichletGramAudit` proves an especially
sharp acceptance test: if a native-Xi zero is centered, then `m=1`, the
corrected Green boundary is zero, and the raw Dirichlet incidence energy is
strictly positive because `C` is nonzero.  Therefore the two quantities are
not interchangeable even in the intended terminal case.

## 3. What the Hat-QECC theorem contributes—and what it does not

The Hat-QECC paper supplies an orbit-state Hilbert space, strong local
indistinguishability, nonsingular complement recovery, hierarchy structure,
and chirality sectors.  Its Section 5 explicitly leaves the relation between
rank-four hull cohomology and code logical operators open.  It does not define
a stabilizer Hamiltonian, a cellular Laplacian on the orbit code, or a
Dirichlet-to-Neumann operator for the Euler current.

The project's finite QECC controls similarly distinguish two constructions:
the Batle--Bednorz infinite orbit code and abstract AP cellular CSS codes.
The latter have boundary/coboundary maps, but the project correctly records
that no comparison theorem identifies those AP checks with the physical
orbit code or with the canonical Euler normal current.

Thus QECC recovery authenticates the physical state space and the seam; it
does not by itself prove the missing positive current equation.

## 4. Exact remaining construction

Construct, before inspecting any zero, a finite collared-Hat interior system
with:

1. a positive Hilbert space of interior role-labelled currents;
2. a fixed interior differential `d_N` and adjoint;
3. Dirichlet and outward-normal trace maps onto the compiled physical
   role/scale seam;
4. a canonical interior Euler current `J_N(s)` built from the same normalized
   tile-native source as Mellin and Xi;
5. trace identities
   
   \[
     \operatorname{Tr}_D J_N(s)=u_s,
     \qquad
     \operatorname{Tr}_N J_N(s)=n_s;
   \]
6. an exhaustive discrete Green--Stokes identity
   
   \[
     \langle\partial u_s,\partial n_s\rangle
     =\|d_NJ_N(s)\|^2+E_{\Xi,N}(s)
      +\Phi_{N+1}(s)-\Phi_N(s),
   \]
   with every AP/hull-cycle port named; and
7. independent tail convergence at native-Xi zeros.

The missing mathematical content is item 5: the canonical Fold normal trace
must be produced by the same positive interior current whose Dirichlet trace
is the canonical scale value.  Once that is proved, positivity, telescoping,
reflection, native/classical Xi agreement, and the final Mathlib RH reduction
are already available.

## 5. Non-circular acceptance rule

The current equation must be derived from primitive role-labelled
Hat/CAP/hull incidence and the arithmetic theta/Euler source.  It may not be
defined by requiring the corrected Green quantity to be nonnegative, by
restricting to already admitted zeros, or by storing a square root of the
desired defect.

The exact terminal sign statement is equivalent to the native critical-line
law; consequently the proof is complete only when the interior current and
its two trace identities are constructed without using that statement.
