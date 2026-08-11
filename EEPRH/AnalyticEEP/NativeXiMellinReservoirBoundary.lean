import EEPRH.AnalyticEEP.NativeXiMellinSelectionBoundary

/-!
# Native Xi paired-Mellin reservoir boundary

The concrete paired-Mellin mode selection predicate asks for a norm
contraction at every native Xi zero.  A tempting reformulation is to postulate
an orthogonal "missing-energy" reservoir.  This file makes that relationship
exact.

The scalar reservoir below is the second summand of the orthogonal direct sum
`SpectralHatHilbert × ℝ`.  Its energy ledger is therefore

`‖Tₚ ψₚ‖² + rₚ² = ‖ψₚ‖²`.

Such a reservoir exists at every native Xi zero if and only if the concrete
paired-Mellin mode selection predicate holds.  The converse construction uses
the square root of the desired energy deficit, so it is not an independent
arithmetic construction.

This boundary theorem prevents a circular proof: merely naming a reservoir
or defining it from `‖ψₚ‖² - ‖Tₚ ψₚ‖²` is exactly equivalent to assuming the
missing contractivity inequality.  A successful next theorem must construct
the reservoir independently from native theta reciprocity and Hat scale
change.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeXiMellinReservoirBoundary

open scoped Classical RealInnerProductSpace
open NativeCompletedXiEEP
open NativeXiMellinEnergy
open NativeXiMellinSelectionBoundary

noncomputable section

/--
At every native Xi zero, the parameterized forward transfer admits a
nonnegative scalar reservoir whose squared norm completes an exact lossless
energy ledger.

The scalar is interpreted as an orthogonal coordinate in the direct-sum
reservoir `SpectralHatHilbert × ℝ`.
-/
def NativeXiMellinScalarReservoirWitness : Prop :=
  ∀ σ τ : ℝ,
    nativeXiEEP σ τ = 0 →
      ∃ reservoir : ℝ,
        0 ≤ reservoir ∧
          ‖spectralForwardHierarchyTransfer (σ, τ)
              (pairedMellinHatMode σ τ)‖ ^ 2 +
              reservoir ^ 2 =
            ‖pairedMellinHatMode σ τ‖ ^ 2

/--
Concrete paired-Mellin mode selection constructs the formal scalar reservoir
as the square root of the norm deficit.

This direction is algebraically exact but deliberately not presented as an
independent theta-derived reservoir.
-/
theorem nativeXiMellinScalarReservoirWitness_of_selection
    (hselection : NativeXiMellinModeSelection) :
    NativeXiMellinScalarReservoirWitness := by
  intro σ τ hXi
  let outputNorm : ℝ :=
    ‖spectralForwardHierarchyTransfer (σ, τ)
        (pairedMellinHatMode σ τ)‖
  let inputNorm : ℝ :=
    ‖pairedMellinHatMode σ τ‖
  have hle : outputNorm ≤ inputNorm := by
    exact hselection σ τ hXi
  have houtputNonneg : 0 ≤ outputNorm := norm_nonneg _
  have hinputNonneg : 0 ≤ inputNorm := norm_nonneg _
  have hdeficit : 0 ≤ inputNorm ^ 2 - outputNorm ^ 2 := by
    nlinarith
  refine
    ⟨Real.sqrt (inputNorm ^ 2 - outputNorm ^ 2),
      Real.sqrt_nonneg _, ?_⟩
  rw [Real.sq_sqrt hdeficit]
  dsimp [outputNorm, inputNorm]
  ring

/--
Any exact nonnegative scalar reservoir energy ledger forces the concrete
paired-Mellin mode selection inequality.
-/
theorem nativeXiMellinModeSelection_of_scalarReservoirWitness
    (hwitness : NativeXiMellinScalarReservoirWitness) :
    NativeXiMellinModeSelection := by
  intro σ τ hXi
  obtain ⟨reservoir, _hreservoir, henergy⟩ :=
    hwitness σ τ hXi
  have houtputNonneg :
      0 ≤
        ‖spectralForwardHierarchyTransfer (σ, τ)
            (pairedMellinHatMode σ τ)‖ :=
    norm_nonneg _
  have hinputNonneg :
      0 ≤ ‖pairedMellinHatMode σ τ‖ :=
    norm_nonneg _
  nlinarith [sq_nonneg reservoir]

/--
An abstract lossless scalar-reservoir ledger is exactly equivalent to the
missing paired-Mellin mode selection law.
-/
theorem nativeXiMellinScalarReservoirWitness_iff_selection :
    NativeXiMellinScalarReservoirWitness ↔
      NativeXiMellinModeSelection :=
  ⟨nativeXiMellinModeSelection_of_scalarReservoirWitness,
    nativeXiMellinScalarReservoirWitness_of_selection⟩

/--
Consequently, the abstract scalar-reservoir ledger has exactly the native
critical-line content.  A non-circular proof must derive its reservoir from
additional arithmetic structure rather than from the norm deficit.
-/
theorem nativeXiMellinScalarReservoirWitness_iff_criticalLine :
    NativeXiMellinScalarReservoirWitness ↔
      (∀ σ τ : ℝ,
        nativeXiEEP σ τ = 0 →
          σ = (1 / 2 : ℝ)) := by
  rw [nativeXiMellinScalarReservoirWitness_iff_selection]
  exact nativeXiMellinModeSelection_iff_criticalLine

end

end NativeXiMellinReservoirBoundary
end AnalyticEEP
end HatHull
end EEPRH
