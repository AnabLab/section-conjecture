import SectionConjecture.LogBound.GridProfiles.Radius
import SectionConjecture.LogBound.GridProfiles.Middle

/-!
# Transversality at opposite corners

[A, §§G.7–8]. A marked grid has the three-wire speed bounds
needed at each corner. Apply the two orientation tests to the
same two neighbours.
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

omit [B.VanishingBatch] in
/-- The speed hypothesis for transversality uses just these
three entries of the given square. -/
theorem triple (g : Grid.Core P K N s W) {z : ℤ × ℤ}
    (hx : Grid.In N x) (hy : Grid.In N y) (hz : Grid.In N z) :
    Grid.JointLocality K (W.raw x) (W.raw y) (W.raw z) := by
  let f : Fin 3 → ℤ × ℤ := ![x, y, z]
  have h : ∀ i, Grid.In N (f i) := by
    intro i
    fin_cases i
    · exact hx
    · exact hy
    · exact hz
  have e : (fun i => W.raw (f i)) = ![W.raw x, W.raw y, W.raw z] := by
    funext i
    fin_cases i <;> rfl
  have p := g.rate f h
  rw [e] at p
  exact ⟨_, p⟩

omit [Digit] in
/-- The other corner of an antidiagonal step. -/
theorem upper (d : Grid.Diag N x y) :
    Grid.In N (x ⊔ y) ∧ x ⊔ y = x + (1, 0) ∧ x ⊔ y = y + (0, 1) := by
  refine ⟨d.left.sup d.right, ?_, ?_⟩ <;>
    rw [d.eq] <;> ext <;> simp

/-- The two transversality conclusions on this cell use the same
diagonal and are oriented at opposite corners. -/
theorem separates (g : Grid.Core P K N s W) (q : Grid.Signs P B K t)
    (d : Grid.Diag N x y) :
    Grid.Separates K (W.node (x ⊓ y)) (W.node y) (W.node x) ∧
    Grid.Separates K (W.node (x ⊔ y)) (W.node x) (W.node y) := by
  obtain ⟨ha, ax, ay⟩ := GridInputs.corner d
  obtain ⟨hb, xb, yb⟩ := upper d
  have hx := d.left
  have hy := d.right
  exact ⟨(q.leaving (g.good ha) (g.good hy) (g.good hx) (triple g ha hy hx)
    (g.saturated ha hy inf_le_right) (g.saturated ha hx inf_le_left)
    (g.right ha hy ay).signed (g.up ha hx ax).signed).2,
    (q.entering (g.good hb) (g.good hx) (g.good hy) (triple g hb hx hy)
      (g.saturated hx hb le_sup_left) (g.saturated hy hb le_sup_right)
      (g.right hx hb xb).signed (g.up hy hb yb).signed).2⟩

end
end SectionConjecture.LogBound.GridProfiles
