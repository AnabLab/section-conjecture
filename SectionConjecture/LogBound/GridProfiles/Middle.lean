import SectionConjecture.LogBound.GridProfiles.Marked

/-!
# Finite resolution in the three central weights

[A, Corollary G.11]. Compute the two known lengths directly
on the given band, then use both neighbours to recover each
weight-one vertex.
-/

namespace SectionConjecture.LogBound.GridProfiles

noncomputable section

open Filter Topology OAI.NumberTheory.Transcendence
open PeriodBounds LimitStates Schanuel.MovingFlags
open scoped Alphabet

local instance : FullBandLaws := FullBandLaws.holds

variable [Digit] {α : Type} {B : Batch α} [B.VanishingBatch] {t : Therm}

variable {P : PairGauge} {K : LogScale B.U} {N : ℕ} {s : ℕ → ℝ}
  {W : Square B t} {x y : ℤ × ℤ}
  {J : α → Region} {l u : ℝ}

omit [Digit] in
/-- Every vertex of weight one has a predecessor and a successor
in the box, even at the boundary. -/
theorem neighbours (hx : Grid.In N x) (hw : Grid.total x = 1) :
    ∃ v w, Grid.In N v ∧ Grid.In N w ∧ v ≤ x ∧ x ≤ w ∧
      Grid.total v = 0 ∧ Grid.total w = 2 := by
  obtain ⟨i,j⟩ := x
  by_cases h : i < N
  · refine ⟨(i - 1,j), (i + 1,j), ?_⟩
    simp only [Grid.In, Grid.total, Prod.mk_le_mk] at *
    omega
  · refine ⟨(i - 1,j), (i,j + 1), ?_⟩
    simp only [Grid.In, Grid.total, Prod.mk_le_mk] at *
    omega

namespace Bases

variable (b : Bases N W) (g : Grid.Core P K N s W)
include b g

omit [B.VanishingBatch] in
/-- Compare any of the two known profiles to the origin in
the square. This also covers incomparable endpoints. -/
theorem ends (h : B.Box J l u) (lo : l ≤ -2) (hi : 2 ≤ u)
    (hx : Grid.In N x) (he : Grid.total x = 0 ∨ Grid.total x = 2) :
    (W.node (0,0)).Resolved (W.node x) J := by
  have z := (b.zero (Grid.in_zero N) (by rfl) h).2
  have m : max l (min u 0) = 0 := by rw [min_eq_right (by linarith), max_eq_right (by linarith)]
  have n : max l (min u (-1)) = -1 := by rw [min_eq_right (by linarith), max_eq_right (by linarith)]
  rw [FullBand.Resolved, g.length_sub hx (Grid.in_zero N),
    ← sub_sub_sub_cancel_right _ _ (Obj.anchor B (fun i => Labels ((J i).all (Unit × Bool))) t.l).length, z]
  rcases he with e|e
  · rw [(b.zero hx e h).2, e]
    simp [Grid.total]
  · rw [(b.two hx e h).2, e, m, n, ← map_sub]
    congr 1
    norm_num [Grid.total, Nat.card_prod]
    ring

/-- The two known profiles bracket each weight-one vertex.
A restriction that keeps the full length between the endpoints
keeps the length at the intermediate vertex too. -/
theorem middle (h : B.Box J l u) (lo : l ≤ -2) (hi : 2 ≤ u)
    (hx : Grid.In N x) (he : Grid.total x = 1) :
    (W.node (0,0)).Resolved (W.node x) J := by
  obtain ⟨v, w, hv, hw, hvx, hxw, h₀, h₂⟩ := neighbours hx he
  have p := b.ends g h lo hi hv (.inl h₀)
  have q := b.ends g h lo hi hw (.inr h₂)
  have a := g.mono hv hx hvx
  have d := g.mono hx hw hxw
  exact p.trans ((p.symm.trans q).sub ⟨le_rfl, a.trans d⟩ ⟨a, d⟩)

end Bases

end
end SectionConjecture.LogBound.GridProfiles
