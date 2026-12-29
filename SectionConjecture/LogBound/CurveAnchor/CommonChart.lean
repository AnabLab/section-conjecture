import SectionConjecture.LogBound.CurveAnchor.Strict
import SectionConjecture.LogBound.CurveAnchor.Relative

/-!
# Mapping both Legendre factors to one marked chart

Use the same marking of the product projection for the two factors.
Only the underlying maps need agree with the supplied passes. The
change of marking will be absorbed into the endpoint corrections.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.CurveAnchor.Legendre

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Tangent FlagGeneration.CurveDetection
open Coefficients LegendreFamily Transport

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {D U : Hall} {e : Edge D.A U.A} {f : Pass U (line E).H}

private lemma chart_units (E : IntermediateField ℚ ℂ) :
    IsUnit ((chart E).X (some ())) ∧
    IsUnit (((chart E).X none * (chart E).X (some ()))^2 - 1) := by
  rw [← IsUnit.mul_iff]
  have h := (chart E).unit
  change IsUnit ((chart E).alg (MvPolynomial.X (some ()) *
    ((MvPolynomial.X none * MvPolynomial.X (some ())) ^ 2 - 1))) at h
  rw [map_mul, map_sub, map_one, map_pow, map_mul] at h
  exact h

/-- Fix one marking of the product map on the common chart. -/
structure Common (E : IntermediateField ℚ ℂ) [FiniteDimensional ℚ E] where
  π : Pass (chart E).U (line E).H
  proj : π.toHom = productMap E

theorem common (E : IntermediateField ℚ ℂ) [FiniteDimensional ℚ E] : Nonempty (Common E) := by
  obtain ⟨π,h⟩ := (productMap E).exists_pass
  exact ⟨π,h⟩

namespace Common
variable (M : Common E)

/-- The unit on the common chart is the second coordinate. -/
def coord : Coordinate (chart E).edge M.π where
  c := algebraMap E (chart E).A
  face x r := by
    change x ((chart E).base.ψ _) = _
    rw [show (chart E).base.ψ (algebraMap E (chart E).A r) =
      algebraMap E (chart E).face.A r from (chart E).base.comm r]
    exact x.commutes _
  constants r := ((chart E).loc.comm r).trans (M.π.comm r).symm
  u := (chart E).X (some ())
  unit := (chart_units E).1
  away := (chart_units E).2
  product := by
    change (chart E).loc.ψ ((chart E).X none * (chart E).X (some ())) = M.π.toHom.ψ _
    rw [M.proj, product_X, map_mul, (chart E).loc_X, (chart E).loc_X]

/-- A strict square which also respects the unit and the product. -/
structure Map (C : Coordinate e f) where
  g : Hom D (chart E).D
  p : Pass U (chart E).U
  square : Strict e (chart E).edge g p
  unit : square.q.ambient M.coord.u = C.u
  comp : (M.π.comp p).toHom = f.toHom

end Common

namespace Coordinate

variable (C : Coordinate e f) (le : E ≤ D.E)

private def faceMap : Hom D (chart E).D :=
  (chart E).face.liftHom D le (fun _ => e.base C.u) (by
    apply ((chart E).face.defined_iff ..).mpr
    intro s
    rw [(chart E).good_face, good_chart]
    simp [splice]
    exact ((C.unit.map e.base).map s.toRingHom).ne_zero)

private lemma onFace (h : ∀ r : E, e.base (C.c r) = Plain.fieldHom D le r) :
    (C.faceMap le).ψ.comp (chart E).base.ψ = e.base.comp C.ambient := by
  apply (chart E).ext_ring
  · intro r
    have b : (chart E).base.ψ (algebraMap E (chart E).A r) =
        algebraMap E (chart E).face.A r := (chart E).base.comm r
    rw [RingHom.comp_apply, b, RingHom.comp_apply, C.ambient_base, h]
    exact (C.faceMap le).comm _
  intro i
  rw [RingHom.comp_apply, (chart E).base_X, RingHom.comp_apply, C.ambient_X]
  cases i with
  | none => simp [splice, e.zero]
  | some => exact (chart E).face.liftHom_X ..

private def openMap : Hom U (chart E).U where
  ψ := C.square.openMap
  le := f.le
  comm r := by
    have b : (chart E).loc.ψ (algebraMap E (chart E).A r) =
        algebraMap E (chart E).open.A r := (chart E).loc.comm r
    change C.square.openMap (algebraMap E (chart E).open.A r) = _
    rw [← b, C.loc_square, C.ambient_base, C.constants]
    exact f.comm r

/-- For any choice of the marking of the common chart, lift the
map into its open part and retain the map on the whole face. -/
theorem map_exists (h : ∀ r : E, e.base (C.c r) = Plain.fieldHom D le r)
    (M : Common E) : Nonempty (M.Map C) := by
  obtain ⟨p, hp⟩ := C.openMap.exists_pass
  let q : e.Square (chart E).edge := {
    ambient := C.ambient
    face := (C.faceMap le).ψ
    openMap := C.square.openMap
    pos := zero_lt_one
    power := ((C.ambient_X none).trans (pow_one e.t).symm)
    onFace := C.onFace le h
    onOpen := C.square.onOpen
  }
  have b : C.square.openMap = p.ψ := congrArg Hom.ψ hp.symm
  refine ⟨⟨C.faceMap le, p, ⟨q, rfl, rfl, b⟩, C.ambient_X (some ()), ?_⟩⟩
  rw [Pass.comp_toHom, hp, M.proj]
  exact Hom.ext C.projection

end Coordinate
end SectionConjecture.LogBound.CurveAnchor.Legendre
