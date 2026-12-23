import SectionConjecture.LogBound.Construction.Arrays

/-!
# Finite geodesic expressions on a board

Lemma 21.3 (`lem:sampled`) and addendum Proposition `prop:array`.
Work in physical coordinates. A terminal gate may act on an
input in the completion. Its finite presentations give continuous
families and actual arrays, with simultaneous approximation of
the column values and the amplified output.
-/

namespace SectionConjecture.LogBound.Construction

noncomputable section

open Filter Topology MeasureTheory
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds.FourierGates
open Schanuel Presentation Window Circuit ShiftedLattice CAT
open scoped OAI.Analysis.Harmonic

variable {ι : Type} {w : Board ι} {τ : ι → Circle}

variable [InterpolationSystem] {F : Pod ι} {c : Pitch F} {s : c.Stock}
  {X : Safe F.C.mood}
open scoped unitInterval

/-- A fixed expression of geodesic operations, evaluated on the
circle and on the board of actual samples. The terminal condition
allows the input to be approximated by small presentations as in
addendum Proposition `prop:array`. -/
inductive Built (s : c.Stock) (X : Safe F.C.mood) (w : Board ι) (τ : ι → Circle) :
    (Circle → s.P X) → s.P (w.Belt F ◇ X) → Prop where
  | gate {f a} (h : ∀ ε > (0 : ℝ), ∃ (g : Circle → s.P X) (b : s.P (w.Belt F ◇ X)),
      Continuous g ∧ ArrayOf (w.Belt F) (pick F.b.U w.all (fun i j => τ i * sample j) g) b ∧
      (∀ z, dist (f z) (g z) ≤ ε) ∧ dist a b ≤ ε) : Built s X w τ f a
  | step {f g a b} (t : I) (left : Built s X w τ f a) (right : Built s X w τ g b) :
      Built s X w τ (fun z => chord (f z) (g z) t) (chord a b t)

/-- Lemma 21.3 (`lem:sampled`), addendum Proposition `prop:array`.
For a terminal use uniform approximation for continuity and the
closure in the definition of `ArrayOf`. At a geodesic step use
`compactArrayLaws` to form the array of the interpolated family.
`sampled` determines its two squared endpoint distances. Apply
`CAT.eq_chord` for uniqueness. -/
theorem Built.captures {f : Circle → s.P X} {a : s.P (w.Belt F ◇ X)}
    (h : Built s X w τ f a) (hc : Batch.Cheap F.W.toPace w.all)
    (hn : Tendsto w.N F.b.U atTop) :
    Continuous f ∧ ArrayOf (w.Belt F) (pick F.b.U w.all (fun i j => τ i * sample j) f) a := by
  sorry

end
end SectionConjecture.LogBound.Construction
