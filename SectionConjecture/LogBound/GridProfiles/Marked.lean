import SectionConjecture.LogBound.GridProfiles.Widen

/-!
# The marked nodes of weights zero and two

[A, G.10 and Corollary G.11, lines 13339–13366]. The
starting profiles use the same four marked nodes and the
same original representatives as the grid core.
-/

namespace SectionConjecture.LogBound.GridProfiles

noncomputable section

open Filter Topology OAI.NumberTheory.Transcendence
open PeriodBounds LimitStates Schanuel.MovingFlags
open scoped Alphabet

local instance : FullBandLaws := FullBandLaws.holds
local instance : FullBand.Nesting := FullBand.Nesting.holds

variable [Digit] {α : Type} {B : Batch α} [B.VanishingBatch] {t : Therm}

variable {P : PairGauge} {K : LogScale B.U} {N : ℕ} {s : ℕ → ℝ}
  {W : Square B t} {x y : ℤ × ℤ}

/-- The two antidiagonals used to begin finite resolution. -/
structure Bases (N : ℕ) (W : Square B t) : Prop where
  zero ⦃i⦄ : Grid.In N i → Grid.total i = 0 → (W.node i).Profile 0
  two ⦃i⦄ : Grid.In N i → Grid.total i = 2 → (W.node i).Profile (-1)

variable {m z v w : ComplexBand B t Unit}

/-- The transition on the marked square uses both complex
coordinates and the full unit of band width. -/
theorem shifted (ht : B.Trace K) (g : Grid.Core P K N s W)
    (c : Grid.Center m z v w) (h : Grid.Mark W m z v w) : z.Profile (-1) := by
  have h₀ := Grid.in_zero N
  have h₁ := Grid.in_one_one g.size
  obtain ⟨L, hb, hr⟩ := c.band
  refine move (ht.place_at (-1)) ?_ c.profile hb hr ?_
  · rw [← h.marker_eq, ← h.red_eq]
    exact g.mono h₀ h₁ (by decide)
  · rw [← h.marker_eq, ← h.red_eq, g.length_sub h₁ h₀]
    congr 1
    norm_num [Grid.total, Nat.card_prod]
    ring

/-- The rank-two transport of Lemma G.10 proves the first two
conclusions of G.11 at every position, including the boundary. -/
theorem bases (ht : B.Trace K) (rk : Grid.RankTwo B P K) (g : Grid.Core P K N s W)
    (c : Grid.Center m z v w) (h : Grid.Mark W m z v w) : Bases N W where
  zero _ hx he := propagate ht rk g (Grid.in_zero N) hx (by rw [he]; rfl)
    (by rw [h.marker_eq]; exact c.profile)
  two _ hx he := propagate ht rk g (Grid.in_one_one g.size) hx (by rw [he]; rfl)
    (by rw [h.red_eq]; exact shifted ht g c h)

end
end SectionConjecture.LogBound.GridProfiles
