import SectionConjecture.LogBound.TorusCovariance.Parallel

/-!
# Repeated matrices through reordering the mode slots

Section 21 (`sec:fivechecks`). The frequency stays fixed
when a Taylor variable is added. Compare the entries of the
two operators after passing to the resulting order of labels.
-/

namespace SectionConjecture.LogBound.FrequencySlots

noncomputable section
open Matrix
open scoped Kronecker

variable {L M R : Type} [DecidableEq R] {A : Type*}

/-- A repeated operator, allowing the frequency label to be
located anywhere in the original coordinates. -/
def Blocks [Zero A] (e : M ≃ R × L) (b : Matrix M M A) (a : Matrix L L A) : Prop :=
  ∀ i j x y, b (e.symm (i, x)) (e.symm (j, y)) = if i = j then a x y else 0

namespace Blocks

variable {e : M ≃ R × L} [Semiring A] {b d : Matrix M M A} {a c : Matrix L L A}

/-- Composition keeps the same passive slot and does not
introduce a factor of its size. -/
theorem mul [Fintype R] [Fintype L] [Fintype M] (h : Blocks e b a) (k : Blocks e d c) :
    Blocks e (b * d) (a * c) := by
  intro i j x y
  rw [Matrix.mul_apply, ← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  by_cases hij : i = j
  · subst j
    rw [ite_eq_left rfl, Matrix.mul_apply, Finset.sum_eq_single i]
    · exact Finset.sum_congr rfl fun z _ => by rw [h, k, ite_eq_left rfl, ite_eq_left rfl]
    · intro l _ hl
      exact Finset.sum_eq_zero fun z _ => by rw [h, ite_eq_right (Ne.symm hl), zero_mul]
    · simp
  · rw [ite_eq_right hij]
    refine Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun z _ => ?_
    rw [h, k]
    by_cases hil : i = l
    · subst l
      rw [ite_eq_right hij, mul_zero]
    · rw [ite_eq_right hil, zero_mul]

/-- The equivalence which leaves the old frequency in front
and puts the new Taylor index next to the label. -/
def step (e : M ≃ R × L) (D : ℕ) :
    (Fin D × M) ≃ R × Fin D × L where
  toFun x := ((e x.2).1, x.1, (e x.2).2)
  invFun x := (x.2.1, e.symm (x.1, x.2.2))
  left_inv x := by simp
  right_inv x := by simp

/-- A tensor with the same mode matrix on both registers. -/
theorem tensor {D : ℕ} (h : Blocks e b a) (f : Matrix (Fin D) (Fin D) A) :
    Blocks (step e D) (f ⊗ₖ b) (f ⊗ₖ a) := by
  rintro i j ⟨x,y⟩ ⟨z,t⟩
  change f x z * b (e.symm (i, y)) (e.symm (j, t)) = if i = j then f x z * a y t else 0
  rw [h, mul_ite, mul_zero]

/-- A repeated identity. -/
theorem one [DecidableEq L] [DecidableEq M] :
    Blocks e (1 : Matrix M M A) (1 : Matrix L L A) := by
  intro i j x y
  simp only [Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, ite_and]

end Blocks

end
end SectionConjecture.LogBound.FrequencySlots
