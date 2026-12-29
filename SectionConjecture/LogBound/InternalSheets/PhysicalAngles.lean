import SectionConjecture.LogBound.InternalSheets.GateEndpoints
import SectionConjecture.LogBound.TraceRows.Perturbation

/-!
# Physical angles of a marked trace slice

Lemma 22.4, addendum Proposition 42, trmean 316–323, trperiod 981–998 and §23.8, item 4.
The perturbation uses the ordinary slots carried by the marked rows. A single
winding reads those slots for every label at the fixed outer observation.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.InternalSheets

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison PeriodBounds Puiseux
open OAI.Analysis.Harmonic PriceRows RowLaws SignedSamples TraceRows
open scoped OAI.Analysis.Harmonic

attribute [local instance] MarkedRows.fintype MarkedRows.field MarkedRows.number

variable {κ : ℝ} {hk : 2 ≤ κ} {b j n g : ℕ} {q : ℝ} {c : Parameters}

/-- The selected coordinates give a fixed embedding in the ordinary slots. -/
theorem exists_ordinary_slots
    (r : MarkedRows hk b j n q (c.ordinary + c.privateDim)) (axis : Fin g ↪ r.L)
    (h : ∀ i, ∃ d : Fin c.ordinary, r.slot (axis i) = finSumFinEquiv (.inl d)) :
    ∃ e : Fin g ↪ Fin c.ordinary, ∀ i, r.slot (axis i) = finSumFinEquiv (.inl (e i)) := by
  classical
  choose e he using h
  refine ⟨⟨e, ?_⟩, he⟩
  intro i i' h'
  apply axis.injective
  apply r.slot.injective
  rw [he i, he i', h']

/-- The selected perturbation variables of a reference block determine the ordinary-slot
partition and one winding. Every block that uses the same slots, powers and shifts on those
variables has the same restricted palette at the recovered observation. See Lemma 22.4
and the actual endpoint perturbation in trperiod 981–998. -/
theorem exists_shared_slice_palette {A I : Type}
    (r : MarkedRows hk b j n q (c.ordinary + c.privateDim)) (refAxis : Fin g ↪ r.L)
    (m : A → MarkedRows hk b j n q (c.ordinary + c.privateDim))
    (axis : ∀ a, Fin g → (m a).L)
    (hordinary : ∀ i, ∃ d : Fin c.ordinary,
      r.slot (refAxis i) = finSumFinEquiv (.inl d))
    (hslot : ∀ a i, (m a).slot (axis a i) = r.slot (refAxis i))
    (hwind : ∀ a i, (m a).wind (axis a i) = r.wind (refAxis i))
    (hshift : ∀ a i, (m a).shift (axis a i) = r.shift (refAxis i)) :
    ∃ (e : Fin g ↪ Fin c.ordinary) (w : Winding g),
      (∀ i, r.slot (refAxis i) = finSumFinEquiv (.inl (e i))) ∧
      (∀ i, w.powers i = r.wind (refAxis i) ∧ w.shift i = r.shift (refAxis i)) ∧
      ∀ (o : (Slots.ofEmbedding e).Outer b) (t : UnitAddTorus (Fin g))
        (a : A) (i i₀ : I),
        (let z := palette (m a) ((Slots.ofEmbedding e).recover b (o, i, t))
         (z.1, z.2 ∘ axis a)) =
          ((palette r ((Slots.ofEmbedding e).recover b (o, i₀, t))).1,
            fun d => Circle.exp (w.radians t d)) := by
  obtain ⟨e, hphysical⟩ := exists_ordinary_slots r refAxis hordinary
  let w : Winding g := ⟨fun i => r.wind (refAxis i), fun i => r.shift (refAxis i)⟩
  refine ⟨e, w, hphysical, fun _ => ⟨rfl, rfl⟩, ?_⟩
  intro o t a i i₀
  apply Prod.ext
  · rfl
  · funext d
    apply palette_moving (m a) (Slots.ofEmbedding e) w o i t (axis a d) d
    · rw [Slots.ofEmbedding_order]
      exact (hslot a d).trans (hphysical d)
    · exact hwind a d
    · exact hshift a d

/-- Two variables using the same physical slot, winding, shift, root order and depth
have the same complex argument on the recovered slice. The two local variable types and
the two labels can differ. This is the input equality for substituting into the original
scalar gates in trperiod 981–998. -/
theorem tint_recover_eq {I J : Type} (s : Slots c g) (o : s.Outer b)
    (t : UnitAddTorus (Fin g)) (i₁ i₂ : I)
    (m₁ m₂ : MarkedRows hk b j n q (c.ordinary + c.privateDim))
    (u₁ : J → m₁.L) (u₂ : J → m₂.L)
    (hslot : ∀ d, m₁.slot (u₁ d) = m₂.slot (u₂ d))
    (hwind : ∀ d, m₁.wind (u₁ d) = m₂.wind (u₂ d))
    (hshift : ∀ d, m₁.shift (u₁ d) = m₂.shift (u₂ d))
    (he : ∀ d, m₁.e (u₁ d) = m₂.e (u₂ d))
    (hdepth : ∀ d, m₁.S (u₁ d) = m₂.S (u₂ d)) :
    tint m₁.e m₁.S (palette m₁ (s.recover b (o, i₁, t))).2 ∘ u₁ =
      tint m₂.e m₂.S (palette m₂ (s.recover b (o, i₂, t))).2 ∘ u₂ := by
  funext d
  have hc : (palette m₁ (s.recover b (o, i₁, t))).2 (u₁ d) =
      (palette m₂ (s.recover b (o, i₂, t))).2 (u₂ d) := by
    rw [palette_apply, palette_apply, hslot d, hwind d, hshift d]
    rfl
  simp only [Function.comp_apply, Puiseux.tint, Puiseux.rad, hc, he d, hdepth d]

/-- At fixed outer data, a variable outside the selected ordinary slots keeps its actual
angle for the whole inner integral. This includes every private slot. See trmean 316–323
and §23.8, item 4. -/
theorem palette_recover_eq_of_avoids {I : Type} (s : Slots c g) (o : s.Outer b)
    (m : MarkedRows hk b j n q (c.ordinary + c.privateDim)) (l : m.L)
    (h : ∀ d : Fin g, m.slot l ≠ finSumFinEquiv (.inl (s.order (.inr d))))
    (i₁ i₂ : I) (t₁ t₂ : UnitAddTorus (Fin g)) :
    (palette m (s.recover b (o, i₁, t₁))).2 l =
      (palette m (s.recover b (o, i₂, t₂))).2 l := by
  obtain ⟨slot, hs⟩ := finSumFinEquiv.surjective (m.slot l)
  cases slot with
  | inl a =>
    obtain ⟨slot, he⟩ := s.order.surjective a
    cases slot with
    | inl k =>
      have hk' : m.slot l = finSumFinEquiv (.inl (s.order (.inl k))) := by
        rw [he]
        exact hs.symm
      rw [palette_fixed m s o i₁ t₁ l k hk', palette_fixed m s o i₂ t₂ l k hk']
    | inr d =>
      exfalso
      apply h d
      rw [he]
      exact hs.symm
  | inr a =>
    rw [palette_private m s o i₁ t₁ l a hs.symm, palette_private m s o i₂ t₂ l a hs.symm]

end
end SectionConjecture.LogBound.InternalSheets
