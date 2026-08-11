import EEPRH.HatHull.AffineGeometry
import EEPRH.HatHull.CAPReturnFourierModule

/-!
# Exact CAP shape and control-point source data

This file formalizes the source-visible metric data printed in
Baake--Gähler--Sadun for the self-similar CAP representative of the Hat
hull.  It contains two independent exact layers.

* The five edge-shape components, in the published `A,B,X,F,L`
  order, are

  `(3φ,3φ,1,φ+ξ,2φ)`.

  We prove their expression in the published Anderson--Putnam cocycles,
  their cohomological reduction, and the exact `φ²=η` substitution
  eigenlaw.

* Relative to the marked corners of the four reference metatiles
  `T,H,P,F`, the control points are

  `iφξ,-iφξ,iφ,iφ`.

  After removing the common global factor `iφ`, their integral CAP indices
  are exactly `ξ,-ξ,1,1`.  We realize the physical points in the exact
  nested quadratic algebra `Q(√3,φ)`, prove the printed coordinate table,
  and prove
  exact sixty-degree rotation and inflation covariance.

No displacement matrix, cut-and-project window, pure-point statement, or
hull/model-set identification is assumed here.  In particular, this file
does not manufacture the unpublished `24 × 24` displacement table needed
to derive the full colored control-point fixed point.
-/

namespace EEPRH
namespace HatHull
namespace CAPControlPointSource

open scoped BigOperators Matrix QuadraticAlgebra
open MetaTile
open CAPReturnFourierModule

noncomputable section

/-! ## The published CAP shape cochain -/

/--
The exact CAP edge shape in the paper's `A,B,X,F,L` order:

`(3φ,3φ,1,φ+ξ,2φ)`.
-/
def capShape : AP.Edge → CAPCoeff :=
  ![3 * capPhi, 3 * capPhi, 1,
    capPhi + capXi, 2 * capPhi]

@[simp] theorem capShape_A :
    capShape 0 = 3 * capPhi := rfl

@[simp] theorem capShape_B :
    capShape 1 = 3 * capPhi := rfl

@[simp] theorem capShape_X :
    capShape 2 = 1 := rfl

@[simp] theorem capShape_F :
    capShape 3 = capPhi + capXi := rfl

@[simp] theorem capShape_L :
    capShape 4 = 2 * capPhi := rfl

/-- Four-coordinate CAP expressions for every published edge vector. -/
theorem capShape_coordinates :
    capShape =
      ![capMk (-3) 3 0 0,
        capMk (-3) 3 0 0,
        capMk 1 0 0 0,
        capMk (-1) 1 1 0,
        capMk (-2) 2 0 0] := by
  funext edge
  fin_cases edge <;>
    ext <;>
    simp [capShape, capPhi, capEta, capXi, capMk]

/--
The exact source identity

`shape = μ₁ + (φ+ξ)μ₂ + 2φ μ₃`.
-/
theorem capShape_eq_published_cocycles :
    capShape =
      fun edge =>
        AP.mu1 edge +
          (capPhi + capXi) * AP.mu2 edge +
          (2 * capPhi) * AP.mu3 edge := by
  funext edge
  fin_cases edge <;>
    ext <;>
    simp [capShape, AP.mu1, AP.mu2, AP.mu3,
      AP.xi, capPhi, capEta, capXi, pow_succ]

/--
The reduced source representative

`(φ+1)μ₁ + (φ+ξ)μ₂`.
-/
def reducedCAPShape : AP.Edge → CAPCoeff :=
  fun edge =>
    (capPhi + 1) * AP.mu1 edge +
      (capPhi + capXi) * AP.mu2 edge

/--
The full and reduced shapes differ by the explicit coboundary
`φ ∂₁`.
-/
theorem capShape_sub_reduced_eq_coboundary :
    (fun edge =>
      capShape edge - reducedCAPShape edge) =
        fun edge => capPhi * AP.boundary1 edge := by
  rw [capShape_eq_published_cocycles]
  funext edge
  rw [AP.boundary1_eq_two_mu3_sub_mu1]
  simp [reducedCAPShape]
  ring

/--
The reduced CAP shape is an exact substitution eigen-cochain with
eigenvalue `η=φ²`.

This is the algebraic LIDS/self-similarity identity printed in the source;
it does not by itself construct the completed tiling hull.
-/
theorem reducedCAPShape_substitution :
    AP.rowMul reducedCAPShape AP.substitution1 =
      fun edge => capEta * reducedCAPShape edge := by
  funext edge
  fin_cases edge <;>
    ext <;>
    simp [AP.rowMul, reducedCAPShape,
      AP.substitution1, AP.mu1, AP.mu2,
      AP.xi, capPhi, capEta, capXi,
      Fin.sum_univ_succ, pow_succ]

/-! ## Published metatile frequencies -/

/-- Exact scalar ring `Q(φ)=Q(η)` for the source frequency vector. -/
abbrev CAPFrequencyScalar :=
  Hat.Coeff ℚ

/-- The golden coordinate in `Q(φ)`. -/
def frequencyPhi : CAPFrequencyScalar :=
  Hat.eta - 1

/--
The normalized BGS frequency vector, indexed in the repository's
`H,T,P,F` order:

`(1/3, 5/3-φ, 2φ-3, 2-φ)`.
-/
def capMetatileFrequency :
    MetaTile → CAPFrequencyScalar
  | H => Hat.mk (1 / 3) 0
  | T => Hat.mk (5 / 3) 0 - frequencyPhi
  | P => 2 * frequencyPhi - 3
  | F => 2 - frequencyPhi

/-- The four exact source frequencies sum to one. -/
theorem capMetatileFrequency_sum :
    capMetatileFrequency H +
      capMetatileFrequency T +
      capMetatileFrequency P +
      capMetatileFrequency F = 1 := by
  ext <;>
    norm_num [capMetatileFrequency,
      frequencyPhi, Hat.eta, Hat.mk]

/--
Transpose incidence action on metatile frequencies.

The source incidence convention has parents in rows and children in
columns, so this is the action relevant to asymptotic tile frequencies.
-/
def incidenceFrequencyAction
    (frequency : MetaTile → CAPFrequencyScalar)
    (child : MetaTile) : CAPFrequencyScalar :=
  match child with
  | H =>
      3 • frequency H + frequency T +
        2 • frequency P + 2 • frequency F
  | T => frequency H
  | P =>
      3 • frequency H + frequency P +
        frequency F
  | F =>
      3 • frequency H + 2 • frequency P +
        3 • frequency F

/--
The displayed transpose action is mechanically the action of the verified
`SourceData.incidence` table, in exhaustive `H,T,P,F` parent order.
-/
theorem incidenceFrequencyAction_eq_source_sum
    (frequency : MetaTile → CAPFrequencyScalar)
    (child : MetaTile) :
    incidenceFrequencyAction frequency child =
      ([H, T, P, F].map
        (fun parent =>
          incidence parent child •
            frequency parent)).sum := by
  cases child <;>
    simp [incidenceFrequencyAction,
      incidence, substitutionWord] <;>
    module

/--
The printed frequency vector is the exact Perron--Frobenius vector for
area inflation `φ⁴=η²`.
-/
theorem capMetatileFrequency_eigen
    (child : MetaTile) :
    incidenceFrequencyAction
        capMetatileFrequency child =
      (Hat.eta : CAPFrequencyScalar) ^ 2 *
        capMetatileFrequency child := by
  cases child <;>
    ext <;>
    norm_num [incidenceFrequencyAction,
      capMetatileFrequency, frequencyPhi,
      Hat.eta, Hat.mk, pow_two]

/-! ## Exact physical quadratic algebra for the printed control points -/

/--
Exact physical scalar algebra `Q(√3,φ)`, represented as
`Q(√3)[η]/(η²-3η+1)` with `φ=η-1`.
-/
abbrev CAPRoot3Scalar :=
  Hat.Coeff Root3

/-- The golden coordinate inside the exact physical scalar field. -/
def root3Phi : CAPRoot3Scalar :=
  Hat.eta - 1

/-- The exact scalar `√3` inside the physical scalar field. -/
def root3Sqrt3 : CAPRoot3Scalar :=
  Hat.mk sqrt3 0

/-- The rational scalar `1/2` inside the physical scalar field. -/
def root3Half : CAPRoot3Scalar :=
  Hat.mk (qroot (1 / 2) 0) 0

/-- Embed the integral Hat coefficient ring into `Q(√3,φ)`. -/
def integralHatToRoot3 :
    Hat.Coeff ℤ →+* CAPRoot3Scalar :=
  Hat.coeffMap (Int.castRingHom Root3)

@[simp] theorem integralHatToRoot3_eta :
    integralHatToRoot3 (Hat.eta : Hat.Coeff ℤ) =
      (Hat.eta : CAPRoot3Scalar) := by
  exact Hat.coeffMap_eta _

@[simp] theorem integralHatToRoot3_phi :
    integralHatToRoot3
        ((Hat.eta : Hat.Coeff ℤ) - 1) =
      root3Phi := by
  simp [root3Phi]

/-- An exact point in the CAP physical plane. -/
structure CAPPhysicalPoint where
  x : CAPRoot3Scalar
  y : CAPRoot3Scalar
  deriving DecidableEq

namespace CAPPhysicalPoint

instance : Zero CAPPhysicalPoint :=
  ⟨⟨0, 0⟩⟩

instance : Add CAPPhysicalPoint :=
  ⟨fun left right =>
    ⟨left.x + right.x, left.y + right.y⟩⟩

instance : Neg CAPPhysicalPoint :=
  ⟨fun point => ⟨-point.x, -point.y⟩⟩

instance : Sub CAPPhysicalPoint :=
  ⟨fun left right =>
    ⟨left.x - right.x, left.y - right.y⟩⟩

@[simp] theorem zero_x :
    (0 : CAPPhysicalPoint).x = 0 := rfl

@[simp] theorem zero_y :
    (0 : CAPPhysicalPoint).y = 0 := rfl

@[simp] theorem add_x
    (left right : CAPPhysicalPoint) :
    (left + right).x = left.x + right.x := rfl

@[simp] theorem add_y
    (left right : CAPPhysicalPoint) :
    (left + right).y = left.y + right.y := rfl

@[simp] theorem neg_x
    (point : CAPPhysicalPoint) :
    (-point).x = -point.x := rfl

@[simp] theorem neg_y
    (point : CAPPhysicalPoint) :
    (-point).y = -point.y := rfl

@[ext] theorem ext
    {left right : CAPPhysicalPoint}
    (hx : left.x = right.x)
    (hy : left.y = right.y) :
    left = right := by
  cases left
  cases right
  simp_all

end CAPPhysicalPoint

/--
Exact direct-space realization

`u+vξ ↦ (u+v/2, √3 v/2)`

with `ξ=(1+i√3)/2`.
-/
def capCoefficientPoint
    (coefficient : CAPCoeff) : CAPPhysicalPoint :=
  let realPart := integralHatToRoot3 coefficient.re
  let xiPart := integralHatToRoot3 coefficient.im
  ⟨realPart + root3Half * xiPart,
    root3Half * root3Sqrt3 * xiPart⟩

@[simp] theorem capCoefficientPoint_zero :
    capCoefficientPoint 0 = 0 := by
  apply CAPPhysicalPoint.ext <;>
    simp [capCoefficientPoint, root3Half,
      root3Sqrt3, integralHatToRoot3]

theorem capCoefficientPoint_add
    (left right : CAPCoeff) :
    capCoefficientPoint (left + right) =
      capCoefficientPoint left +
        capCoefficientPoint right := by
  apply CAPPhysicalPoint.ext <;>
    simp [capCoefficientPoint] <;>
    ring

/-- Exact multiplication-by-`ξ`, as a sixty-degree physical rotation. -/
def capRotate60
    (point : CAPPhysicalPoint) : CAPPhysicalPoint :=
  ⟨root3Half * point.x -
      root3Half * root3Sqrt3 * point.y,
    root3Half * root3Sqrt3 * point.x +
      root3Half * point.y⟩

/--
Multiplication by the CAP coordinate `ξ` is exactly the source's
sixty-degree rotation in `Q(√3,φ)`.
-/
theorem capCoefficientPoint_xi_mul
    (coefficient : CAPCoeff) :
    capCoefficientPoint (capXi * coefficient) =
      capRotate60 (capCoefficientPoint coefficient) := by
  rcases coefficient with
    ⟨⟨a, b⟩, ⟨c, d⟩⟩
  ext <;>
    simp [capCoefficientPoint, capRotate60,
      capXi, integralHatToRoot3,
      root3Half, root3Sqrt3, qroot,
      Hat.coeffMap, Hat.mk] <;>
    ring

/-- Multiplication by the common physical factor `iφ`. -/
def multiplyByIPhi
    (point : CAPPhysicalPoint) : CAPPhysicalPoint :=
  ⟨-(root3Phi * point.y),
    root3Phi * point.x⟩

/--
The integral normalized control-point indices:

`T ↦ ξ`, `H ↦ -ξ`, `P ↦ 1`, `F ↦ 1`.
-/
def normalizedControlIndex :
    MetaTile → CAPCoeff
  | T => capXi
  | H => -capXi
  | P => 1
  | F => 1

@[simp] theorem normalizedControlIndex_T :
    normalizedControlIndex T = capXi := rfl

@[simp] theorem normalizedControlIndex_H :
    normalizedControlIndex H = -capXi := rfl

@[simp] theorem normalizedControlIndex_P :
    normalizedControlIndex P = 1 := rfl

@[simp] theorem normalizedControlIndex_F :
    normalizedControlIndex F = 1 := rfl

/--
The physical control point is the normalized integral CAP index followed
by the one common global factor `iφ`.
-/
def referenceControlPoint
    (tile : MetaTile) : CAPPhysicalPoint :=
  multiplyByIPhi
    (capCoefficientPoint
      (normalizedControlIndex tile))

/--
The exact source coordinate `iφξ` for the reference `T` metatile.
-/
theorem referenceControlPoint_T :
    referenceControlPoint T =
      ⟨-(root3Half * root3Phi * root3Sqrt3),
        root3Half * root3Phi⟩ := by
  ext <;>
    simp [referenceControlPoint, multiplyByIPhi,
      normalizedControlIndex, capCoefficientPoint,
      capXi, integralHatToRoot3,
      root3Half, root3Sqrt3] <;>
    ring

/--
The exact source coordinate `-iφξ` for the reference `H` metatile.
-/
theorem referenceControlPoint_H :
    referenceControlPoint H =
      ⟨root3Half * root3Phi * root3Sqrt3,
        -(root3Half * root3Phi)⟩ := by
  ext <;>
    simp [referenceControlPoint, multiplyByIPhi,
      normalizedControlIndex, capCoefficientPoint,
      capXi, integralHatToRoot3,
      root3Half, root3Sqrt3] <;>
    ring

/-- The exact source coordinate `iφ` for the reference `P` metatile. -/
theorem referenceControlPoint_P :
    referenceControlPoint P =
      ⟨0, root3Phi⟩ := by
  ext <;>
    simp [referenceControlPoint, multiplyByIPhi,
      normalizedControlIndex, capCoefficientPoint,
      integralHatToRoot3, root3Half,
      root3Sqrt3]

/-- The exact source coordinate `iφ` for the reference `F` metatile. -/
theorem referenceControlPoint_F :
    referenceControlPoint F =
      ⟨0, root3Phi⟩ := by
  apply CAPPhysicalPoint.ext <;>
    simp [referenceControlPoint, multiplyByIPhi,
      normalizedControlIndex, capCoefficientPoint,
      integralHatToRoot3, root3Half,
      root3Sqrt3]

/-- The two printed `P/F` control-point offsets coincide. -/
theorem referenceControlPoint_P_eq_F :
    referenceControlPoint P =
      referenceControlPoint F := by
  rw [referenceControlPoint_P,
    referenceControlPoint_F]

/-- The printed `T/H` control-point offsets are exact opposites. -/
theorem referenceControlPoint_T_eq_neg_H :
    referenceControlPoint T =
      -referenceControlPoint H := by
  rw [referenceControlPoint_T,
    referenceControlPoint_H]
  apply CAPPhysicalPoint.ext <;> simp

/-! ## Orientation and inflation covariance -/

/--
The source's twenty-four translational prototile classes: four metatile
types in six orientations.
-/
abbrev CAPOrientedMetaTile :=
  MetaTile × Fin 6

theorem card_capOrientedMetaTile :
    Fintype.card CAPOrientedMetaTile = 24 := by
  decide

/-- The normalized control-point index in orientation `orientation`. -/
def orientedControlIndex
    (orientation : ℕ)
    (tile : MetaTile) : CAPCoeff :=
  capXi ^ orientation *
    normalizedControlIndex tile

/-- Normalized source index for one of the twenty-four oriented classes. -/
def orientedClassControlIndex
    (tile : CAPOrientedMetaTile) : CAPCoeff :=
  orientedControlIndex tile.2 tile.1

/-- Advancing one orientation is multiplication by `ξ`. -/
theorem orientedControlIndex_succ
    (orientation : ℕ)
    (tile : MetaTile) :
    orientedControlIndex (orientation + 1) tile =
      capXi * orientedControlIndex orientation tile := by
  simp [orientedControlIndex, pow_succ]
  ring

/-- Six source orientations close exactly. -/
theorem orientedControlIndex_add_six
    (orientation : ℕ)
    (tile : MetaTile) :
    orientedControlIndex (orientation + 6) tile =
      orientedControlIndex orientation tile := by
  simp [orientedControlIndex, pow_add,
    capXi, AP.xi_six]

/--
The physical representative of an oriented control index obeys the same
sixty-degree rotation law.
-/
theorem orientedControlPoint_succ
    (orientation : ℕ)
    (tile : MetaTile) :
    capCoefficientPoint
        (orientedControlIndex
          (orientation + 1) tile) =
      capRotate60
        (capCoefficientPoint
          (orientedControlIndex
            orientation tile)) := by
  rw [orientedControlIndex_succ,
    capCoefficientPoint_xi_mul]

/-- Scale a physical point by the exact Hat inflation unit `η=φ²`. -/
def inflatePhysicalPoint
    (point : CAPPhysicalPoint) : CAPPhysicalPoint :=
  ⟨(Hat.eta : CAPRoot3Scalar) * point.x,
    (Hat.eta : CAPRoot3Scalar) * point.y⟩

/--
The direct physical embedding intertwines CAP inflation and physical
`φ²` scaling.
-/
theorem capCoefficientPoint_inflate
    (coefficient : CAPCoeff) :
    capCoefficientPoint
        (capInflate coefficient) =
      inflatePhysicalPoint
        (capCoefficientPoint coefficient) := by
  rcases coefficient with
    ⟨⟨a, b⟩, ⟨c, d⟩⟩
  ext <;>
    simp [capCoefficientPoint, capInflate,
      capEta, inflatePhysicalPoint,
      integralHatToRoot3, Hat.coeffMap,
      root3Half, root3Sqrt3, Hat.mk] <;>
    ring

/--
Inflation commutes with the common control-point factor `iφ`.
-/
theorem inflatePhysicalPoint_multiplyByIPhi
    (point : CAPPhysicalPoint) :
    inflatePhysicalPoint (multiplyByIPhi point) =
      multiplyByIPhi (inflatePhysicalPoint point) := by
  ext <;>
    simp [inflatePhysicalPoint,
      multiplyByIPhi] <;>
    ring

end

end CAPControlPointSource
end HatHull
end EEPRH
