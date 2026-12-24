import SectionConjecture.LogBound.FrequencySlots.Blocks

/-!
# The extra passive factor in the marked order

Section 21. The active operator on the old labels and the
permutation of moving inputs both leave the last two mode
labels untouched.
-/

namespace SectionConjecture.LogBound.WindowReindex

noncomputable section
open Matrix
open scoped Kronecker

variable {F L N : Type} [DecidableEq F] [DecidableEq L] [DecidableEq N]

omit [DecidableEq L] in
/-- Repeat the old operator on the full frequency register,
retaining a final passive factor. -/
theorem tail (A : Matrix L L ℂ) :
    FrequencySlots.Blocks (Equiv.prodAssoc F L N)
      (((1 : Matrix F F ℂ) ⊗ₖ A) ⊗ₖ (1 : Matrix N N ℂ))
      (A ⊗ₖ (1 : Matrix N N ℂ)) := by
  rintro i j ⟨x, a⟩ ⟨y, b⟩
  change ((1 : Matrix F F ℂ) i j * A x y) * (1 : Matrix N N ℂ) a b =
    if i = j then A x y * (1 : Matrix N N ℂ) a b else 0
  rw [Matrix.one_apply, ite_mul, ite_mul, one_mul, zero_mul, zero_mul]

/-- A relabelling of moving inputs keeps both passive factors. -/
theorem perm (f : Equiv.Perm (F × L)) (g : Equiv.Perm L)
    (he : ∀ i x, f (i, x) = (i, g x)) :
    FrequencySlots.Blocks (Equiv.prodAssoc F L N)
      ((f.prodCongr (Equiv.refl N)).pmat ℂ)
      ((g.prodCongr (Equiv.refl N)).pmat ℂ) := by
  rintro i j ⟨x, a⟩ ⟨y, b⟩
  by_cases hij : i = j <;>
    simp [Equiv.pmat_apply', he, hij, Ne.symm]

end
end SectionConjecture.LogBound.WindowReindex
