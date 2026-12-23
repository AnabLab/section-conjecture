import SectionConjecture.LogBound.GridProfiles.Corners

/-!
# One enlargement at both ends

[A, Corollary G.11]. Compare each vertex to the marked origin
to control its restricted length. Both orientations give the
same enlargement.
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

/-- Compare with the original marked vertex. This is a length
identity and does not assume that the two vertices are comparable. -/
def Seen (W : Square B t) (J : α → Region) (x : ℤ × ℤ) : Prop :=
  (W.node (0,0)).Resolved (W.node x) J

/-- If the two neighbours and either corner have retained their
lengths on L, both corners retain their difference on J. The
comparison is enlarged before passing to the ambient band. -/
theorem cell (g : Grid.Core P K N s W) (q : Grid.Signs P B K t)
    (d : Grid.Diag N x y) {L : α → Region} (incl : Grid.enlarged K L ≤ᶠ[B.U] J)
    (hx : Seen W L x) (hy : Seen W L y)
    (h : Seen W L (x ⊓ y) ∨ Seen W L (x ⊔ y)) :
    (W.node (x ⊓ y)).Resolved (W.node (x ⊔ y)) J := by
  have le := g.mono (d.left.inf d.right) (d.left.sup d.right) inf_le_sup
  have h₀ := separates g q d
  unfold Seen at hx hy h
  rw [← g.meet d.left d.right, ← g.join d.left d.right] at le ⊢
  rcases h with h|h
  · have w := (h₀.1.restriction (h.symm.trans hy) (h.symm.trans hx)).1
    rw [inf_comm, sup_comm] at w
    exact w.enlarge le incl
  · exact (h₀.2.restriction (h.symm.trans hx) (h.symm.trans hy)).1.enlarge le incl

/-- The weights at distance at most n from the initial range. -/
def Within (n : ℕ) (x : ℤ × ℤ) : Prop :=
  -(n : ℤ) ≤ Grid.total x ∧ Grid.total x ≤ n + (2 : ℤ)

omit [Digit] in
/-- Each new extreme vertex is the meet or the join of two
neighbours on the preceding weights. The opposite corner also
belongs to the preceding range. -/
theorem step {n : ℕ} (hx : Grid.In N x) (he : Within (n + 1) x) (out : ¬ Within n x) :
    ∃ i j, Grid.Diag N i j ∧ Within n i ∧ Within n j ∧
      ((x = i ⊓ j ∧ Within n (i ⊔ j)) ∨ (x = i ⊔ j ∧ Within n (i ⊓ j))) := by
  obtain ⟨i, j⟩ := x
  by_cases h : i + j < -(n : ℤ)
  · refine ⟨(i, j + 1), (i + 1, j), ?_⟩
    simp only [Grid.Diag, Within, Grid.total, Grid.In, Prod.mk_add_mk, Prod.ext_iff,
      Prod.fst_inf, Prod.snd_inf, Prod.fst_sup, Prod.snd_sup, true_and] at *
    omega
  · refine ⟨(i - 1, j), (i, j - 1), ?_⟩
    simp only [Grid.Diag, Within, Grid.total, Grid.In, Prod.mk_add_mk, Prod.ext_iff,
      Prod.fst_inf, Prod.snd_inf, Prod.fst_sup, Prod.snd_sup] at *
    omega

end
end SectionConjecture.LogBound.GridProfiles
