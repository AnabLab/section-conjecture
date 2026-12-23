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
  induction h with
  | @gate f a h =>
    constructor
    · refine Metric.continuous_iff.mpr fun x ε hε => ?_
      have he : 0 < ε / 3 := by positivity
      obtain ⟨g, _, hg, _, hfg, _⟩ := h _ he
      obtain ⟨δ, hδ, hd⟩ := Metric.continuous_iff.mp hg x _ he
      refine ⟨δ, hδ, fun y hy => ?_⟩
      have ht := dist_triangle (f y) (g y) (f x)
      have ht' := dist_triangle (g y) (g x) (f x)
      rw [dist_comm (g x) (f x)] at ht'
      linarith [hd y hy, hfg x, hfg y]
    · intro ε hε
      obtain ⟨g, b, _, hb, hfg, hab⟩ := h _ (half_pos hε)
      obtain ⟨u, v, huv, hgu, hbv⟩ := hb _ (half_pos hε)
      refine ⟨u, v, huv, fun j => ?_, ?_⟩
      · exact (dist_triangle _ _ _).trans ((add_le_add (hfg _) (hgu j)).trans (add_halves ε).le)
      · exact (dist_triangle _ _ _).trans ((add_le_add hab hbv).trans (add_halves ε).le)
  | @step f g a b t _ _ ihf ihg =>
    obtain ⟨hf, ha⟩ := ihf
    obtain ⟨hg, hb⟩ := ihg
    have ht : Continuous (fun z => chord (f z) (g z) t) :=
      continuous_chord hf hg continuous_const
    refine ⟨ht, ?_⟩
    obtain ⟨d, hd⟩ := (compactArrayLaws (s := s) (A := w.Belt F) (X := X)
      (fun i j => τ i * sample j) hc).exists_array _ ht
    have he : d = chord a b t := by
      have hab := sampled hc hn hf hg ha hb
      apply eq_chord
      · apply le_of_sq_le_sq _ (mul_nonneg t.property.1 dist_nonneg)
        rw [sampled hc hn ht hf hd ha, mul_pow, hab, ← integral_const_mul]
        simp only [dist_chord_left, mul_pow, le_refl]
      · apply le_of_sq_le_sq _ (mul_nonneg (sub_nonneg.mpr t.property.2) dist_nonneg)
        rw [sampled hc hn ht hg hd hb, mul_pow, hab, ← integral_const_mul]
        simp only [dist_chord_right, mul_pow, le_refl]
    exact he ▸ hd

end
end SectionConjecture.LogBound.Construction
