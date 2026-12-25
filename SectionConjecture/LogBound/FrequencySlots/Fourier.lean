import SectionConjecture.LogBound.FrequencySlots.Blocks

/-!
# The passive index in a Fourier frame

Section 21 and the shared correction of §18. Each permutation
in the Fourier projector acts on a single frequency at a time.
Consequently the character matrix at any system of formal roots
has the same structure over the series ring.
-/

namespace SectionConjecture.LogBound.FrequencySlots

noncomputable section
open Matrix Equiv OAI.Analysis.Fourier
open scoped Kronecker

variable {L M R : Type} [DecidableEq R] [DecidableEq L] [DecidableEq M]
    {e : M ≃ R × L} {N : ℕ} [NeZero N] {J : Type} [Fintype J] [DecidableEq J]
    {p : (J → ZMod N) → Perm M} {q : (J → ZMod N) → Perm L}

/-- The character sum acts on the label and fixes the extra index. -/
theorem projectors (h : ∀ u i x, p u (e.symm (i, x)) = e.symm (i, q u x))
    (ζ : ℂ) (k : J → ZMod N) :
    Blocks e (spectralProjector ζ p k) (spectralProjector ζ q k) := by
  intro i j x y
  by_cases hij : i = j
  · subst j
    simp only [spectralProjector, Matrix.smul_apply, Matrix.sum_apply, Equiv.pmat_apply',
      h, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, true_and, ite_true]
  · simp only [spectralProjector, Matrix.smul_apply, Matrix.sum_apply, Equiv.pmat_apply',
      h, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, hij, false_and, ite_false, smul_zero,
      Finset.sum_const_zero]

/-- The identity persists under the functional calculus of [S].
The same proof works for both the frame and its inverse. -/
theorem characters {A : Type*} [CommSemiring A] [Algebra ℂ A]
    (h : ∀ u i x, p u (e.symm (i, x)) = e.symm (i, q u x))
    (ζ : ℂ) (w : J → A) :
    Blocks e (characterMatrix ζ p w) (characterMatrix ζ q w) := by
  intro i j x y
  by_cases hij : i = j
  · subst j
    simp only [characterMatrix, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply,
      projectors h ζ _ i i x y, ite_true]
  · simp only [characterMatrix, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply,
      projectors h ζ _ i j x y, hij, ite_false, map_zero, smul_zero, Finset.sum_const_zero]

end
end SectionConjecture.LogBound.FrequencySlots
