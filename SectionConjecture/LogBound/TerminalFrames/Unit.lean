import SectionConjecture.LogBound.TerminalFrames.Expansion

/-!
# Read the terminal gate on the tapped register

Lemmas 21.4 and 21.5. The second mode is outermost
in the tensor calculation. Keep both modes passive when
writing the gate in the order used by the tapped generator.
-/

namespace SectionConjecture.LogBound.TerminalFrames

noncomputable section

open Matrix
variable {L : Type} [Fintype L] [DecidableEq L] {D E : ℕ}

/-- The change in the order of the three tensor factors. -/
def order : (L × Fin E × Fin D) ≃ (Fin E × Fin D × L) where
  toFun u := (u.2.1, u.2.2, u.1)
  invFun u := (u.2.2, u.1, u.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Reindexing both factors preserves the product identity. -/
theorem cancel_slots {A B : Matrix (Fin E × Fin D × L) (Fin E × Fin D × L) ℂ}
    (h : A * B = 1) : slots D E A * slots D E B = 1 := by
  change A.submatrix order order * B.submatrix order order = _
  rw [submatrix_mul_equiv, h, submatrix_one_equiv]

/-- Reindex the whole matrix unit, retaining the actual inverse. -/
def unit (g : GL (Fin E × Fin D × L) ℂ) : GL (L × Fin E × Fin D) ℂ where
  val := slots D E g.val
  inv := slots D E g⁻¹.val
  val_inv := cancel_slots g.val_inv
  inv_val := cancel_slots g.inv_val

end
end SectionConjecture.LogBound.TerminalFrames
