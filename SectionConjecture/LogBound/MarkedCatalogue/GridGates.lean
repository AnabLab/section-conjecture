import SectionConjecture.LogBound.MarkedCatalogue.EntryGates
import SectionConjecture.LogBound.MarkedCatalogue.GridScores

/-!
# Gates at the exact column scores

Lemma 22.1 and trchoice 218–225. Reserve one rounding error
in the leaf and fill bounds. Rounding both expressions and both
fills then keeps the number of columns and the restoration weight.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison PeriodBounds Puiseux
open Schanuel.Presentation Schanuel.Pairing Pivot
open PriceRows FullRows CostedLists PriceBounds

namespace PriceRows

variable {α : Type}

theorem alignTerm_equations (p : ℕ) (δ : ℝ) (u : Term α) :
    Fintype.card (Branch.compile (alignTerm p δ u)).E = Fintype.card (Branch.compile u).E := by
  induction u with
  | leaf a t => rfl
  | sup u v hu hv =>
    exact Fintype.card_congr (Equiv.sumCongr (Fintype.equivOfCardEq hu)
      (Fintype.equivOfCardEq hv))
  | inf u v hu hv =>
    exact Fintype.card_congr (Equiv.optionCongr (Equiv.sumCongr (Fintype.equivOfCardEq hu)
      (Fintype.equivOfCardEq hv)))

theorem alignTerm_rows (p : ℕ) (δ : ℝ) (u v : Term α) :
    Fintype.card (Rows (alignTerm p δ u) (alignTerm p δ v)) = Fintype.card (Rows u v) := by
  simp only [Rows, Fintype.card_sum, Fintype.card_option, alignTerm_equations]

theorem alignTerm_cols (p : ℕ) (δ : ℝ) (u v : Term α) :
    Fintype.card (Cols (alignTerm p δ u) (alignTerm p δ v)) = Fintype.card (Cols u v) := by
  simp only [Cols, Fintype.card_sum, Branch.card_leaves, alignTerm_size]

theorem alignTerm_weight (p : ℕ) (δ : ℝ) (u v : Term α) (P : ℝ) :
    Output.Family.weight (alignTerm p δ u) (alignTerm p δ v) P =
      Output.Family.weight u v P :=
  congrArg (fun n : ℕ => (n : ℝ) * P) (alignTerm_rows p δ u v)

variable {p : ℕ} [Fact p.Prime] {δ B : ℝ}

theorem align_le (hd : 0 < δ) {t : ℝ} (ht : |t| ≤ B) : |align p δ t| ≤ B + δ := by
  have h := abs_add_le t (align p δ t - t)
  rw [add_sub_cancel] at h
  exact h.trans (add_le_add ht (align_error p hd _))

theorem alignTerm_le (hd : 0 < δ) {u : Term α}
    (h : ∀ l, |((Branch.compile u).label l).2| ≤ B)
    (l : (Branch.compile (alignTerm p δ u)).L) :
    |((Branch.compile (alignTerm p δ u)).label l).2| ≤ B + δ := by
  induction u with
  | leaf a t => exact align_le hd (h ())
  | sup u v hu hv | inf u v hu hv =>
    cases l with
    | inl i => exact hu (fun a => h (.inl a)) i
    | inr i => exact hv (fun a => h (.inr a)) i

end PriceRows

namespace FullRows.RowData

variable {L K : Type} [Fintype L] [Field K] [NumberField K] {e : L → ℕ+}
  {p : ℕ} [Fact p.Prime] {δ : ℝ} {d : Level} {N M : ℝ} {s : GrowthBudget K e} {R : ℕ}
  {r : RowData L K}

/-- One error in signal units suffices independently of tree depth. -/
theorem AtMesh.rounded (g : r.AtMesh d N (M + δ / d.R) s R) (hδ : 0 < δ) :
    (r.rounded p δ).AtMesh d N M s R := by
  have h : d.R * (N - (M + δ / d.R)) + δ = d.R * (N - M) := by
    rw [mul_sub, mul_add, mul_div_cancel₀ _ d.R_pos.ne', mul_sub]
    ring
  refine ⟨g.point, g.left, g.right, ?_, g.flags, g.rad, g.flag_rad, g.dim,
    fun i => (alignTerm_le (p := p) hδ g.first i).trans_eq h,
    fun i => (alignTerm_le (p := p) hδ g.second i).trans_eq h,
    (align_le (p := p) hδ g.fill₁).trans_eq h,
    (align_le (p := p) hδ g.fill₂).trans_eq h, ?_⟩
  · exact (congrArg (fun n : ℕ => (n : ℝ) + 2) (alignTerm_cols p δ r.u r.v)).trans_le g.cols
  · exact (alignTerm_rows p δ r.u r.v).le.trans g.rows

end FullRows.RowData

namespace SignedSamples.GateBlock

attribute [local instance] fintype field number

variable {κ : ℝ} {hk : 2 ≤ κ} {b j h o : ℕ} {M δ : ℝ}
  (p : ℕ) [Fact p.Prime] (hδ : 0 < δ)
  (g : GateBlock hk b j h o (M + δ / (units hk b j).R))

/-- Round the whole block before evaluating any of its strikes. -/
def rounded : GateBlock hk b j h o M :=
  { g with rows := fun i => (g.rows i).rounded p δ
           bound := fun i => (g.bound i).rounded hδ }

theorem onGrid {w : ℝ} (hw : 0 < w) (hi : ∃ n : ℕ, w = n) (i : Fin h) :
    ((g.rounded p hδ).rows i).OnGrid p w :=
  (g.rows i).rounded_onGrid p δ hw hi

theorem common_iff {W A x y : ℝ} (g : GateBlock hk b j h o M)
    (hx : |x| ≤ M) (hy : |y| ≤ M) {env : Envelope} {offset H rate σ : ℝ} :
    (g.marked A W hx).CommonBudget env offset H rate σ ↔
      (g.marked A W hy).CommonBudget env offset H rate σ := Iff.rfl

end SignedSamples.GateBlock
end
end SectionConjecture.LogBound
