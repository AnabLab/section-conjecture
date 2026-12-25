import SectionConjecture.LogBound.FullRows.Row

/-!
# The canonical column scores of a full row

trmean.tex, `eq:sign5` and the row system after it: the full row for the threshold `q` compares
`A₁` with `Ã₂ = A₂[-q]`, with the fills `E = Π_{1,>} B₁ ⊕ (Π₂ + Π_{2,>}) B₂[-q]`. Here `B_l` is
the upper bound `G_b[C]` of `lem:compile5`, with `C = C₂ R_*`. So the column scores are

* the leaf shifts of the first operand;
* the leaf shifts of the second operand, minus `q`;
* `C₁` on the first fill and `C₂ - q` on the second.

The two upper bounds are taken separately: the radii of the two operands can differ, and a seal
(`Term.Sealed`) is syntactic, so it is not enlarged by an inequality. They agree when one outer
guard is put on both operands. This matches the two independent fill scores of a window
(`Stack.Window.floor`), of which the strike shifts only the second by `-q` (`ValuedWindow.strike`).
The scores are the same for both signs (#1312: the score function is shared across both signs).

* `canonicalScore q C₁ C₂`: these scores on `Cols u v ⊕ Fills`.
* `abs_canonicalScore_le`: if the leaf shifts, `C₁` and `C₂` are at most `A` in absolute value,
  the scores are at most `A + |q|`.
* `canonicalScore_mem`: if the leaf shifts, `q`, `C₁` and `C₂` lie in an additive subgroup `G` of
  `ℝ` (for example the grid `ℚ · weight · log p` of #1312), so do all the scores.
-/

namespace SectionConjecture.LogBound.FullRows

noncomputable section

open OAI.NumberTheory.Transcendence Schanuel.Pairing Pivot

variable {α : Type} {u v : Term α}

variable (u v) in
/-- **The canonical column scores** of the full row for the threshold `q`, with the upper
bounds at `C₁` for the first operand and `C₂` for the second. -/
def canonicalScore (q C₁ C₂ : ℝ) : Cols u v ⊕ Fills → ℝ
  | .inl (.inl l) => ((Branch.compile u).label l).2
  | .inl (.inr l) => ((Branch.compile v).label l).2 - q
  | .inr false => C₁
  | .inr true => C₂ - q

@[simp] theorem canonicalScore_left (q C₁ C₂ : ℝ) (l : (Branch.compile u).L) :
    canonicalScore u v q C₁ C₂ (.inl (.inl l)) = ((Branch.compile u).label l).2 := rfl

@[simp] theorem canonicalScore_right (q C₁ C₂ : ℝ) (l : (Branch.compile v).L) :
    canonicalScore u v q C₁ C₂ (.inl (.inr l)) = ((Branch.compile v).label l).2 - q := rfl

@[simp] theorem canonicalScore_fill₁ (q C₁ C₂ : ℝ) :
    canonicalScore u v q C₁ C₂ (.inr false) = C₁ := rfl

@[simp] theorem canonicalScore_fill₂ (q C₁ C₂ : ℝ) :
    canonicalScore u v q C₁ C₂ (.inr true) = C₂ - q := rfl

/-- The scores are bounded by the range of the leaf shifts and of the upper bounds, plus the
threshold. -/
theorem abs_canonicalScore_le {q C₁ C₂ A : ℝ}
    (hu : ∀ l, |((Branch.compile u).label l).2| ≤ A)
    (hv : ∀ l, |((Branch.compile v).label l).2| ≤ A) (hC₁ : |C₁| ≤ A) (hC₂ : |C₂| ≤ A)
    (c : Cols u v ⊕ Fills) : |canonicalScore u v q C₁ C₂ c| ≤ A + |q| := by
  have hq := abs_nonneg q
  rcases c with (l | l) | (_ | _)
  · exact (hu l).trans (le_add_of_nonneg_right hq)
  · exact (abs_sub _ _).trans (add_le_add (hv l) le_rfl)
  · exact hC₁.trans (le_add_of_nonneg_right hq)
  · exact (abs_sub _ _).trans (add_le_add hC₂ le_rfl)

/-- If the leaf shifts, the threshold and the upper bounds lie on an additive grid, so do all the
column scores. -/
theorem canonicalScore_mem {q C₁ C₂ : ℝ} (G : AddSubgroup ℝ)
    (hu : ∀ l, ((Branch.compile u).label l).2 ∈ G) (hv : ∀ l, ((Branch.compile v).label l).2 ∈ G)
    (hq : q ∈ G) (hC₁ : C₁ ∈ G) (hC₂ : C₂ ∈ G) (c : Cols u v ⊕ Fills) :
    canonicalScore u v q C₁ C₂ c ∈ G := by
  rcases c with (l | l) | (_ | _)
  · exact hu l
  · exact G.sub_mem (hv l) hq
  · exact hC₁
  · exact G.sub_mem hC₂ hq

end

end SectionConjecture.LogBound.FullRows
