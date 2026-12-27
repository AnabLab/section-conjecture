import SectionConjecture.LogBound.LegendreBlock.Section

/-!
# The marked Legendre block

The identity and its dual are actual integral sections at the
auxiliary point of the common family. Each has a single name across
all markings. Their transports along that same line span over ℚ.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LegendreBlock.Lines

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink Coefficients LegendreFamily Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds Groups Matrix Filter
open scoped Topology

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {c : E}
    {T : Type} [TopologicalSpace T] {P : MarkedLines T} {a : Pair c}
    (l : Lines P a) (aux : ∀ t, P.aux t = 1)

open Classical in
/-- Choose the identity (cold) or the trace (hot). -/
def bell (hot : Bool) : Bell P (Ix × Ix) where
  Name := Unit
  note _ x := if h : x ∈ P.landing then l.note aux hot x h else 0
  local_note _ x hx := by
    filter_upwards [change_local a.model.ok (a.x₁.lift.comp l.mark) (a.x₂.lift.comp l.mark)
      P.landing (l.agree aux) x hx] with z hz
    intro h
    rw [dite_eq_left h, dite_eq_left hx]
    have he : l.sectionZ aux z h = l.sectionZ aux x hx := hz h
    funext p
    unfold note
    rw [he]

theorem bell_note (hot : Bool) (x : P.Y) (hx : x ∈ P.landing) :
    (l.bell aux hot).note () x = l.note aux hot x hx := by
  simp [bell, hx]

theorem bell_move (hot : Bool) (x z : P.Y) (p : P.co x = P.co z) (hx : x ∈ P.landing) :
    (l.bell aux hot).note () z =
      (orient hot (l.move x z p)).val *ᵥ (l.bell aux hot).note () x := by
  have hz : z ∈ P.landing := by
    change (P.co z).2 = P.aux (P.co z).1
    rw [← p]; exact hx
  rw [l.bell_note aux hot z hz, l.bell_note aux hot x hx]
  exact l.note_move aux hot x z p hx hz

theorem moveQ (x z : P.Y) (p : P.co x = P.co z) (e) :
    GeneralLinearGroup.map (algebraMap ℤ ℚ) (l.move x z p) =
      a.variation.shift (l.mark x) (l.mark z) e :=
  changeQ _ _ _ _

theorem both : (l.bell aux false).Spans ∧ (l.bell aux true).Spans := by
  refine l.spans (B := l.bell aux false) (D := l.bell aux true) () () ?_ ?_ ?_ ?_
  · intro x z hx p e
    rw [l.bell_move aux false x z p hx, ← l.moveQ x z p e]
    exact funext (RingHom.map_mulVec (algebraMap ℤ ℚ) _ _)
  · intro x z hx p e
    rw [l.bell_move aux true x z p hx, ArithmeticSystem.dual_shift,
      ← l.moveQ x z p e, ← map_glDual]
    exact funext (RingHom.map_mulVec (algebraMap ℤ ℚ) _ _)
  · intro x hx
    rw [l.bell_note aux false x hx]
    exact l.note_ne aux false x hx
  · intro x hx
    rw [l.bell_note aux true x hx]
    exact l.note_ne aux true x hx

/-- A marked block with both spanning properties on the original
cover. All changes are the integral lifts of the specified shifts. -/
def marked : MarkedBlock P (Ix × Ix) where
  change := l.move
  change_same _ := change_same _ _
  change_trans _ _ _ _ _ := change_trans _ _ _ _ _ _
  change_local x z p :=
    change_local (hom_good _ a.x₁ a.x₂ a.model.ok)
      (l.mark.comp ⟨_,continuous_fst⟩) (l.mark.comp ⟨_,continuous_snd⟩)
      {r : P.Y × P.Y | P.co r.1 = P.co r.2} (fun r => l.overlaps r.1 r.2) (x,z) p
  gen := l.bell aux false
  dual := l.bell aux true
  spans := (l.both aux).1
  spans_dual := (l.both aux).2
  gen_move _ := l.bell_move aux false
  dual_move _ := l.bell_move aux true

end
end SectionConjecture.LogBound.LegendreBlock.Lines
