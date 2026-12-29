import OAI.AlgebraicGeometry.ZilberPink.Coefficients.ModerateGrowth

/-!
# Growth of a relative period matrix and its inverse
-/

set_option autoImplicit false
noncomputable section

open Matrix OAI.AlgebraicGeometry.ZilberPink.Coefficients

namespace SectionConjecture.LogBound.AbelianPanel

variable {ι X : Type} [Fintype ι] [DecidableEq ι] {g : Growth X}

private lemma inverse_row (P : GL (Unit ⊕ ι) ℂ) (r : Matrix Unit ι ℂ) (Ω : GL ι ℂ)
    (h : P.val = fromBlocks 1 r 0 Ω.val) :
    (P⁻¹).val = fromBlocks 1 (r * -(Ω⁻¹).val) 0 (Ω⁻¹).val := by
  have e : P.val * fromBlocks (1 : Matrix Unit Unit ℂ) (r * -(Ω⁻¹).val) 0 (Ω⁻¹).val = 1 := by
    rw [h, fromBlocks_multiply]
    simp [fromBlocks_one]
  exact (left_inv_eq_right_inv (Units.inv_mul P) e)

/-- Only the logarithmic row needs an estimate. The absolute periods
and the inverse absolute periods are constant. -/
theorem pair_of_row (P : X → GL (Unit ⊕ ι) ℂ) (r : X → Matrix Unit ι ℂ) (Ω : GL ι ℂ)
    (h : ∀ x, (P x).val = fromBlocks 1 (r x) 0 Ω.val) (hr : g.Mat r) : g.Pair P := by
  have hi := hr.mul (Growth.mat_const (-(Ω⁻¹).val))
  constructor
  · intro i j
    simp only [h]
    cases i <;> cases j
    · exact Growth.const _
    · exact hr _ _
    · exact Growth.const _
    · exact Growth.const _
  · intro i j
    simp only [fun x => inverse_row _ _ _ (h x)]
    cases i <;> cases j
    · exact Growth.const _
    · exact hi _ _
    · exact Growth.const _
    · exact Growth.const _

end SectionConjecture.LogBound.AbelianPanel
