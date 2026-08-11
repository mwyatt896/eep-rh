import EEPRH.AnalyticEEP.NativeEulerCAPTileFirst

/-!
# Relative Euler--CAP ports before cellular closure

`NativeEulerCAPTileFirst` packages a finite Euler layer only after the sum of
its five cellular boundaries has vanished.  That is the right carrier for a
closed completed state, but it is too late for a finite factorization: the
unmatched outer port has already been quotiented away.

This file keeps the same authenticated face currents and the same five Euler
cell kinds, but retains their oriented AP-edge boundary as explicit data.
The occurrence-derived CAP substitution then acts simultaneously on faces
and ports.  The cellular chain-map identity proves that the two actions
commute.  Closure is recovered as the special case in which the exposed port
is zero.

No norm, Mellin multiplier, Xi zero, passivity statement, or critical-line
condition is used here.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeEulerCAPRelativePorts

open scoped BigOperators QuadraticAlgebra
open NativeEulerCAPTileFirst

noncomputable section

/-- A finite Euler--CAP layer before its outer AP-edge port is closed. -/
structure RelativeEulerCAPLayer (R : Type*) [CommRing R] where
  /-- Prime, Archimedean, pole, collar, and boundary face currents. -/
  cell : EulerCAPCellKind → EulerCAPFaceCurrent R

@[ext]
theorem RelativeEulerCAPLayer.ext
    {R : Type*} [CommRing R]
    {left right : RelativeEulerCAPLayer R}
    (hcell : left.cell = right.cell) :
    left = right := by
  cases left
  cases right
  cases hcell
  rfl

/-- Total face current before closure. -/
def RelativeEulerCAPLayer.totalCurrent
    {R : Type*} [CommRing R]
    (layer : RelativeEulerCAPLayer R) : EulerCAPFaceCurrent R :=
  ∑ kind, layer.cell kind

/-- The unmatched oriented AP-edge port of a relative finite layer. -/
def RelativeEulerCAPLayer.exposedPort
    {R : Type*} [CommRing R]
    (layer : RelativeEulerCAPLayer R) :
    AP.Edge → AP.XiCoeff R :=
  eulerCAPFaceBoundary layer.totalCurrent

/-- The exposed port is the sum of the five typed cell boundaries. -/
theorem RelativeEulerCAPLayer.exposedPort_eq_sum
    {R : Type*} [CommRing R]
    (layer : RelativeEulerCAPLayer R) :
    layer.exposedPort =
      ∑ kind, eulerCAPFaceBoundary (layer.cell kind) := by
  unfold RelativeEulerCAPLayer.exposedPort
    RelativeEulerCAPLayer.totalCurrent
    eulerCAPFaceBoundary
  rw [Matrix.mulVec_sum]

/-- Forget the closedness proof of an existing closed Euler layer. -/
def RelativeEulerCAPLayer.ofClosed
    {R : Type*} [CommRing R]
    (layer : EulerCAPLayer R) : RelativeEulerCAPLayer R where
  cell := layer.cell

@[simp]
theorem RelativeEulerCAPLayer.ofClosed_exposedPort
    {R : Type*} [CommRing R]
    (layer : EulerCAPLayer R) :
    (RelativeEulerCAPLayer.ofClosed layer).exposedPort = 0 := by
  exact layer.total_boundary_zero

/-- Close a relative layer once its actual outer port has been proved zero. -/
def RelativeEulerCAPLayer.close
    {R : Type*} [CommRing R]
    (layer : RelativeEulerCAPLayer R)
    (hclosed : layer.exposedPort = 0) : EulerCAPLayer R where
  cell := layer.cell
  total_boundary_zero := hclosed

@[simp]
theorem RelativeEulerCAPLayer.close_cell
    {R : Type*} [CommRing R]
    (layer : RelativeEulerCAPLayer R)
    (hclosed : layer.exposedPort = 0) :
    (layer.close hclosed).cell = layer.cell :=
  rfl

/-- One authenticated CAP substitution step before closure. -/
def RelativeEulerCAPLayer.refine
    {R : Type*} [CommRing R]
    (layer : RelativeEulerCAPLayer R) : RelativeEulerCAPLayer R where
  cell kind := refineEulerCAPFaceCurrent (layer.cell kind)

/-- Total face refinement commutes with summing the five Euler roles. -/
theorem RelativeEulerCAPLayer.refine_totalCurrent
    {R : Type*} [CommRing R]
    (layer : RelativeEulerCAPLayer R) :
    layer.refine.totalCurrent =
      refineEulerCAPFaceCurrent layer.totalCurrent := by
  exact
    (Matrix.mulVec_sum
      (capFaceSubstitutionOver R)
      Finset.univ layer.cell).symm

/--
The primitive finite port factorization: refine the face currents and then
take their exposed boundary, or refine the already exposed AP-edge port.
The two routes agree exactly by the authenticated cellular chain-map law.
-/
theorem RelativeEulerCAPLayer.exposedPort_refine
    {R : Type*} [CommRing R]
    (layer : RelativeEulerCAPLayer R) :
    layer.refine.exposedPort =
      (AP.substitution1 (R := R)).mulVec layer.exposedPort := by
  rw [RelativeEulerCAPLayer.exposedPort,
    RelativeEulerCAPLayer.refine_totalCurrent,
    eulerCAPFaceBoundary_refine]
  rfl

/-- Exact finite state carrying both a face current and its exposed port. -/
structure RelativeCAPPortState (R : Type*) [CommRing R] where
  /-- The five occurrence-refined Euler face currents. -/
  layer : RelativeEulerCAPLayer R
  /-- The explicit outer AP-edge port. -/
  port : AP.Edge → AP.XiCoeff R
  /-- The port is derived from the faces, not supplied independently. -/
  port_eq_boundary : port = layer.exposedPort

/-- Canonical port state of a relative layer. -/
def RelativeCAPPortState.ofLayer
    {R : Type*} [CommRing R]
    (layer : RelativeEulerCAPLayer R) : RelativeCAPPortState R where
  layer := layer
  port := layer.exposedPort
  port_eq_boundary := rfl

/-- Simultaneously refine the faces and their exposed AP-edge port. -/
def RelativeCAPPortState.refine
    {R : Type*} [CommRing R]
    (state : RelativeCAPPortState R) : RelativeCAPPortState R where
  layer := state.layer.refine
  port := (AP.substitution1 (R := R)).mulVec state.port
  port_eq_boundary := by
    rw [state.port_eq_boundary,
      RelativeEulerCAPLayer.exposedPort_refine]

/-- The explicit port component of a refined state is the substituted port. -/
@[simp]
theorem RelativeCAPPortState.refine_port
    {R : Type*} [CommRing R]
    (state : RelativeCAPPortState R) :
    state.refine.port =
      (AP.substitution1 (R := R)).mulVec state.port :=
  rfl

/-- The face component of a refined state is the occurrence CAP refinement. -/
@[simp]
theorem RelativeCAPPortState.refine_layer
    {R : Type*} [CommRing R]
    (state : RelativeCAPPortState R) :
    state.refine.layer = state.layer.refine :=
  rfl

/-- Closed finite states remain closed after every relative refinement. -/
theorem RelativeEulerCAPLayer.refine_exposedPort_eq_zero
    {R : Type*} [CommRing R]
    {layer : RelativeEulerCAPLayer R}
    (hclosed : layer.exposedPort = 0) :
    layer.refine.exposedPort = 0 := by
  rw [RelativeEulerCAPLayer.exposedPort_refine, hclosed]
  simp

/-- Iterated finite CAP refinement transports the exposed port functorially. -/
theorem RelativeEulerCAPLayer.exposedPort_iterate_refine
    {R : Type*} [CommRing R]
    (layer : RelativeEulerCAPLayer R) :
    ∀ depth : ℕ,
      ((RelativeEulerCAPLayer.refine^[depth]) layer).exposedPort =
        ((fun port => (AP.substitution1 (R := R)).mulVec port)^[depth])
          layer.exposedPort := by
  intro depth
  induction depth with
  | zero => rfl
  | succ depth ih =>
      rw [Function.iterate_succ_apply',
        Function.iterate_succ_apply',
        RelativeEulerCAPLayer.exposedPort_refine,
        ih]

end

end NativeEulerCAPRelativePorts
end AnalyticEEP
end HatHull
end EEPRH
