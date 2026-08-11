import EEPRH.AnalyticEEP.NativeEulerAPSourceAwareGreenBoundary

/-!
# Bounded symmetric perturbations of self-adjoint partial operators

The source-aware CAP junction is a bounded symmetric off-diagonal coupling.
This file proves, directly from the adjoint-domain definition, the bounded
perturbation theorem needed to attach that junction to a self-adjoint
unbounded scale channel.  No spectral parameter occurs in the statement.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeEulerAPBoundedSelfAdjointPerturbation

open scoped LinearPMap

noncomputable section

variable {E : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Add a bounded everywhere-defined operator to an unbounded operator while
retaining the unbounded operator's natural domain. -/
def boundedPerturbation
    (A : E →ₗ.[ℂ] E) (B : E →L[ℂ] E) : E →ₗ.[ℂ] E where
  domain := A.domain
  toFun := A.toFun + B.toLinearMap.comp A.domain.subtype

@[simp] theorem boundedPerturbation_apply
    (A : E →ₗ.[ℂ] E) (B : E →L[ℂ] E) (x : A.domain) :
    boundedPerturbation A B x = A x + B (x : E) := by
  rfl

/-- The adjoint domain is unchanged by a bounded symmetric perturbation of a
self-adjoint operator. -/
theorem boundedPerturbation_adjoint_domain_eq
    (A : E →ₗ.[ℂ] E) (B : E →L[ℂ] E)
    (hA : IsSelfAdjoint A) (hB : B.toLinearMap.IsSymmetric) :
    (boundedPerturbation A B).adjoint.domain = A.domain := by
  ext y
  rw [LinearPMap.mem_adjoint_domain_iff]
  have hAeq : A.adjoint = A :=
    LinearPMap.isSelfAdjoint_def.mp hA
  have hmemA :
      y ∈ A.domain ↔
        Continuous ((innerₛₗ ℂ y).comp A.toFun) := by
    calc
      y ∈ A.domain ↔ y ∈ A.adjoint.domain := by rw [hAeq]
      _ ↔ Continuous ((innerₛₗ ℂ y).comp A.toFun) :=
        LinearPMap.mem_adjoint_domain_iff A y
  rw [hmemA]
  change
    Continuous
        (fun x : A.domain =>
          inner ℂ y (A x + B (x : E))) ↔
      Continuous
        (fun x : A.domain => inner ℂ y (A x))
  have hBcont :
      Continuous
        (fun x : E => inner ℂ y (B x)) := by
    fun_prop
  have hBdomain :
      Continuous
        (fun x : A.domain => inner ℂ y (B (x : E))) :=
    hBcont.comp continuous_subtype_val
  constructor
  · intro hsum
    have hdecomp :
        (fun x : A.domain => inner ℂ y (A x)) =
          (fun x : A.domain =>
            inner ℂ y (A x + B (x : E))) -
          (fun x : A.domain => inner ℂ y (B (x : E))) := by
      funext x
      simp [inner_add_right]
    rw [hdecomp]
    exact hsum.sub hBdomain
  · intro hAcont
    have hsumMap :
        (fun x : A.domain =>
          inner ℂ y (A x + B (x : E))) =
          (fun x : A.domain => inner ℂ y (A x)) +
          (fun x : A.domain => inner ℂ y (B (x : E))) := by
      funext x
      simp [inner_add_right]
    rw [hsumMap]
    exact hAcont.add hBdomain

/-- Bounded symmetric perturbations preserve self-adjointness.  The proof is
by equality of adjoint domains followed by the defining Green identities. -/
theorem boundedPerturbation_isSelfAdjoint
    (A : E →ₗ.[ℂ] E) (B : E →L[ℂ] E)
    (hA : IsSelfAdjoint A) (hB : B.toLinearMap.IsSymmetric) :
    IsSelfAdjoint (boundedPerturbation A B) := by
  rw [LinearPMap.isSelfAdjoint_def]
  apply LinearPMap.ext
  · exact boundedPerturbation_adjoint_domain_eq A B hA hB
  · intro y hyAdj hyPert
    have hdomain :
        (boundedPerturbation A B).adjoint.domain = A.domain :=
      boundedPerturbation_adjoint_domain_eq A B hA hB
    have hyA : y ∈ A.domain := hdomain ▸ hyAdj
    let yA : A.domain := ⟨y, hyA⟩
    have hAdense : Dense (A.domain : Set E) := hA.dense_domain
    have hPertDense :
        Dense ((boundedPerturbation A B).domain : Set E) := by
      change Dense (A.domain : Set E)
      exact hAdense
    apply LinearPMap.adjoint_apply_eq hPertDense ⟨y, hyAdj⟩
    intro x
    have hxA : (x : E) ∈ A.domain := by
      exact x.2
    let xA : A.domain := ⟨x, hxA⟩
    have hAformal : A.IsFormalAdjoint A := by
      have hadj := LinearPMap.adjoint_isFormalAdjoint hAdense
      rw [LinearPMap.isSelfAdjoint_def.mp hA] at hadj
      exact hadj
    change
      inner ℂ (A yA + B y) (x : E) =
        inner ℂ y (A xA + B (x : E))
    rw [inner_add_left, inner_add_right]
    rw [hAformal yA xA]
    change
      inner ℂ y (A xA) + inner ℂ (B y) (x : E) =
        inner ℂ y (A xA) + inner ℂ y (B (x : E))
    exact congrArg
      (fun value : ℂ => inner ℂ y (A xA) + value)
      (hB y (x : E))

end

end NativeEulerAPBoundedSelfAdjointPerturbation
end AnalyticEEP
end HatHull
end EEPRH
