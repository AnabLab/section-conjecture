import SectionConjecture.LogBound.GridProfiles.Split

/-!
# Recovering purity from the anchor restrictions

[A, Corollary G.11]. The equality with an anchor on a band
contained to one side of a fixed threshold is the property
transported by rank-two monodromy.
-/

namespace SectionConjecture.LogBound.GridProfiles

noncomputable section

open Filter Topology OAI.NumberTheory.Transcendence
open PeriodBounds LimitStates Schanuel.MovingFlags
open scoped Alphabet

local instance : FullBandLaws := FullBandLaws.holds
local instance : FullBand.Nesting := FullBand.Nesting.holds

variable [Digit] {α : Type} {B : Batch α} [B.VanishingBatch] {t : Therm}
  {I : Type} [Finite I] {J : α → Region} {j : α → ℤ} {θ l u : ℝ}
  {a b : FullBand B t I}

/-- Away from the break point, length alone identifies the
anchor. This uses the bounds by the two original caps. -/
theorem sides (h : a.Profile θ) : a.Sides θ := by
  intro J l u hJ
  have p := (h hJ).2
  change a.gain J = _ at p
  constructor
  · intro hc
    rw [cold_iff, p, min_eq_left hc, max_eq_right hJ.le, sub_self, mul_zero, map_zero]
  · intro hh
    rw [hot_iff a hJ, p, max_eq_left ((min_le_right _ _).trans hh)]

/-- Reconstruct the full profile, including purity on a band
crossing the threshold. Only the anchor equalities are needed. -/
theorem profile (hj : B.AtDigit j θ) (h : a.Sides θ) : a.Profile θ := by
  intro J l u hJ
  have hl := hJ.le
  by_cases hc : u ≤ θ
  · have e := (h hJ).1 hc
    refine ⟨e.symm ▸ Obj.pureOn_cold t.le, ?_⟩
    rw [e, sub_self, min_eq_left hc, max_eq_right hl, sub_self, mul_zero, map_zero]
  by_cases hh : θ ≤ l
  · have e := (h hJ).2 hh
    refine ⟨e.symm ▸ Obj.pureOn_hot t.le, ?_⟩
    rw [max_eq_left ((min_le_right _ _).trans hh)]
    exact (hot_iff a hJ).mp e
  have hlθ : l ≤ θ := le_of_not_ge hh
  have hθu : θ ≤ u := le_of_not_ge hc
  have lo := hJ.low hj
  have hi := hJ.high hj
  rw [min_eq_right hθu, max_eq_right hlθ] at lo hi
  have h₀ := (h lo).1 le_rfl
  have h₁ := (h hi).2 le_rfl
  refine ⟨cut_pure a J j ?_ ?_, ?_⟩
  · rw [h₀]
    exact Obj.pureOn_cold t.le
  · rw [h₁]
    exact Obj.pureOn_hot t.le
  · change a.gain J = _
    rw [← cut_gain a J j, (cold_iff ..).mp h₀, (hot_iff a hi).mp h₁,
      zero_add, min_eq_right hθu, max_eq_right hlθ]

variable {P : PairGauge} {K : LogScale B.U} {N : ℕ} {s : ℕ → ℝ}
  {W : Square B t} {x y : ℤ × ℤ}

omit [B.VanishingBatch] in
/-- Along an antidiagonal, equality on the given finite band
propagates in both directions. There is no ordering assumption on
the chosen endpoints. -/
theorem anchors (rk : Grid.RankTwo B P K) (g : Grid.Core P K N s W)
    (hx : Grid.In N x) (hy : Grid.In N y) (e : Grid.total x = Grid.total y)
    (hJ : B.Box J l u) {r : ℝ} (hr : r = t.l ∨ r = t.u) :
    (W.node x).onBand J = Obj.anchor _ _ r ↔ (W.node y).onBand J = Obj.anchor _ _ r := by
  apply Iff.of_eq
  refine Grid.along_same (fun i => (W.node i).onBand J = Obj.anchor _ _ r) hx ?_ hy e
  intro v w h _
  exact propext (rk (g.good h.left) (g.good h.right) ⟨_, g.speed_pair h.left h.right⟩
    (g.energy h) J hJ.narrow_word r hr)

/-- Transport the whole profile by transporting only the two
anchor tests. The band restriction can cross the break point. -/
theorem propagate (ht : B.Trace K) (rk : Grid.RankTwo B P K)
    (g : Grid.Core P K N s W) (hx : Grid.In N x) (hy : Grid.In N y)
    (e : Grid.total x = Grid.total y) (h : (W.node x).Profile θ) :
    (W.node y).Profile θ := by
  apply profile (ht.place_at θ)
  intro J l u hJ
  have h₀ := sides h hJ
  exact ⟨fun h => (anchors rk g hx hy e hJ (.inl rfl)).mp (h₀.1 h),
    fun h => (anchors rk g hx hy e hJ (.inr rfl)).mp (h₀.2 h)⟩

end
end SectionConjecture.LogBound.GridProfiles
