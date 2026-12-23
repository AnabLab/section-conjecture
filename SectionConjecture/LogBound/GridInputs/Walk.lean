import SectionConjecture.LogBound.GridInputs.Orbit

/-!
# Conservation along the antidiagonals

[A, §§G.3, G.8]. Compute the squared distance across one
cell by its two lower sides. This gives the sublinear distance
test in the sweep theorem for the actual representatives.
-/

namespace SectionConjecture.LogBound.GridInputs

noncomputable section

open Filter Topology OAI.NumberTheory.Transcendence
open PeriodBounds LimitStates Schanuel.MovingFlags

local instance : FullBandLaws := FullBandLaws.holds

variable [Digit] {α : Type} {B : Batch α} [B.VanishingBatch] {K : LogScale B.U}
  {t : Therm} {P : PairGauge} {N : ℕ} {s : ℕ → ℝ} {W : Square B t}
  {i j : ℤ × ℤ}

omit [Digit] [B.VanishingBatch] in
/-- The meet of consecutive nodes lies one step below each. -/
theorem corner (h : Grid.Diag N i j) :
    Grid.In N (i ⊓ j) ∧ i = (i ⊓ j) + (0, 1) ∧ j = (i ⊓ j) + (1, 0) := by
  obtain ⟨hi, hj, rfl⟩ := h
  simp only [Grid.In, Prod.fst_add, Prod.snd_add, Prod.fst_inf, Prod.snd_inf] at hi hj ⊢
  refine ⟨by omega, ?_, ?_⟩ <;> ext <;> simp

/-- The squared distance across the antidiagonal in macroscopic
units is twice the squared width. -/
theorem across_sq (g : Grid.Core P K N s W) (h : Grid.Diag N i j) :
    (W.node i).sq (W.node j) = algebraMap ℝ _ (2 * t.width ^ 2) := by
  obtain ⟨hm, hi, hj⟩ := corner h
  rw [FullBand.sq_via_inf, g.meet h.1 h.2.1, (g.up hm h.1 hi).sq, (g.right hm h.2.1 hj).sq,
    two_mul, map_add]

/-- Convert the macroscopic equality into a pointwise limit for
the original representatives. -/
theorem short (ht : B.Trace K) (g : Grid.Core P K N s W) (h : Grid.Diag N i j) :
    Tendsto (fun k => dist (W.raw i k) (W.raw j k) / Real.log (K.height k)) B.U (𝓝 0) := by
  have hs : Tendsto (fun k => B.weight k * dist (W.raw i k) (W.raw j k) ^ 2)
      B.U (𝓝 (2 * t.width ^ 2)) :=
    trim_tendsto_iff.mp (((g.good h.1).shows.sq (g.good h.2.1).shows).trans (across_sq g h))
  have lim := (ht.weight_tendsto.mul hs).sqrt
  rw [zero_mul, Real.sqrt_zero] at lim
  apply lim.congr
  intro k
  rw [← mul_assoc, ← sq, ← mul_pow, Real.sqrt_sq
    (mul_nonneg (ht.weight_pos k).le dist_nonneg), ht.weight, div_eq_mul_inv, mul_comm]

/-- Antidiagonals meet all seven hypotheses of the sweep law. -/
theorem cheap (ht : B.Trace K) (g : Grid.Core P K N s W) (h : Grid.Diag N i j) :
    Grid.Cheap P K (W.raw i) (W.raw j) := by
  obtain ⟨b, loc⟩ := g.uniform
  obtain ⟨_, hv⟩ := (Variation.inputs g).1.rate i j h.1 h.2.1
  exact ⟨g.good h.1, g.good h.2.1, ⟨b, loc i h.1⟩, ⟨b, loc j h.2.1⟩,
    hv.mono fun _ v => ⟨_, v⟩, g.energy h, short ht g h⟩

/-- The transported defect, with arbitrary admissible dilations
and two independent choices of antidiagonal. -/
theorem transport (ht : B.Trace K) (g : Grid.Core P K N s W) (hc : Grid.Conserves B P K)
    {i' j' : ℤ × ℤ} (h : Grid.Diag N i i') (h' : Grid.Diag N j j') (z : α → ℝ)
    (hz : ∃ C, ∀ᶠ k in B.U, |z k| ≤ C * K.height k) :
    ((W.node i).dial z).D (W.node j) = ((W.node i').dial z).D (W.node j') :=
  hc g.width (cheap ht g h) (cheap ht g h') z hz

end
end SectionConjecture.LogBound.GridInputs
