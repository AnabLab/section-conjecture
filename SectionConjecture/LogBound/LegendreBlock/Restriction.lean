import SectionConjecture.LogBound.LegendreBlock.Holes

/-!
# From the punctured line to the Legendre chart

The centred coordinate is the line coordinate minus the cusp section.
The map may be restricted to a line with additional holes. Its existence
uses the pointwise test for units in the coordinate ring of a hall.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LegendreBlock.Common

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink Transport
open OAI.NumberTheory.Transcendence.PeriodBounds MarkedSystems

variable {H : Hall} {P : Cage H} {I : Type} {y : I → H.A}
    {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {c : E}
    (d : Common P c y) (le : E ≤ H.E) (C : Cage H) (u : H.A)
    (inside : ∀ z ∈ P.holes, z + u ∈ C.holes)

omit [FiniteDimensional ℚ E] in
include d inside in
theorem defined (i : I) :
    (chart c).open.Defined C.W le
      (splice (fun _ => algebraMap H.A C.B (y i)) (C.w - algebraMap H.A C.B u)) := by
  apply ((chart c).open.defined_iff ..).mpr
  intro s
  let f := s.toRingHom.comp (algebraMap H.A C.B)
  have ha (h : ↥P.holes) : s.toRingHom (C.w - algebraMap H.A C.B u) ≠ f h := by
    have e := ((C.w_clear _ (inside h h.prop)).map s.toRingHom).ne_zero
    rw [map_sub, map_add, map_add, sub_ne_zero] at e
    rw [map_sub, Ne, sub_eq_iff_eq_add]
    exact e
  have he := d.regular f i _ ha
  convert he using 1
  funext j
  cases j <;> rfl

/-- The ring map for a line centred at the specified cusp. -/
def shifted (i : I) : Hom C.W (chart c).U :=
  (chart c).open.liftHom C.W le _ (d.defined le C u inside i)

theorem shifted_w (i : I) :
    (d.shifted le C u inside i).ψ ((chart c).open.X none) =
      C.w - algebraMap H.A C.B u :=
  (chart c).open.liftHom_X _ _ _ _ none

theorem shifted_y (i : I) :
    (d.shifted le C u inside i).ψ ((chart c).open.X (some ())) =
      algebraMap H.A C.B (y i) :=
  (chart c).open.liftHom_X _ _ _ _ (some ())

/-- The centred line itself needs no further choices. -/
def toChart (i : I) : Hom P.W (chart c).U :=
  d.shifted le P 0 (fun z hz => by simpa using hz) i

theorem toChart_w (i : I) : (d.toChart le i).ψ ((chart c).open.X none) = P.w := by
  rw [toChart, shifted_w, map_zero, sub_zero]

theorem toChart_y (i : I) : (d.toChart le i).ψ ((chart c).open.X (some ())) =
    algebraMap H.A P.B (y i) :=
  d.shifted_y _ _ _ _ i

end
end SectionConjecture.LogBound.LegendreBlock.Common
