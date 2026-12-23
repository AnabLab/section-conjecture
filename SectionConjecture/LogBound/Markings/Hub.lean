import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.Kronecker
/-!
# The hub identity at the receiving place

Lemma 21.4 (`lem:permfix`), addendum Lemma 25. The tensor is written in
the standard product basis, with the tap indices collected into one
dependent function. For column vectors Mathlib's `g.permMatrix` acts by
precomposition with g, so the manuscript's P_g is `(g⁻¹).permMatrix`.
-/

open Matrix
open scoped Kronecker Classical

namespace SectionConjecture.LogBound.Hub

noncomputable section

variable {R X Z I : Type*} {Q : I → Type*}

/-- Legs of the generator, in order hub, zero, M, and the remaining taps. -/
abbrev Legs (X Z : Type*) (Q : I → Type*) :=
  (X × Z) × (X × Z) × X × ((i : I) → Q i)

/-- Coefficients of the generator T in Lemma 21.4 for partition maps π. -/
def generator (R Z : Type*) [CommRing R] (π : ∀ i, X → Q i) : Legs X Z Q → R :=
  fun (a, b, x, q) => if a = b ∧ b.1 = x ∧ (∀ i, q i = π i x) then 1 else 0

/-- **Open.** Lemma 21.4 (`lem:permfix`), addendum Lemma 25
(`lem:hub`). Moving the action from the hub to the other legs transposes
the mode matrix and inverts all the induced permutations. No freeness of
the action or invertibility of the mode matrix is required. -/
theorem move [CommRing R] [Fintype X] [Fintype Z] [Fintype I] [∀ i, Fintype (Q i)]
    (π : ∀ i, X → Q i) (g : Equiv.Perm X) (p : ∀ i, Equiv.Perm (Q i))
    (h : ∀ i x, π i (g x) = p i (π i x)) (B : Matrix Z Z R) :
    (((g⁻¹).permMatrix R ⊗ₖ B) ⊗ₖ
      (1 : Matrix ((X × Z) × X × (∀ i, Q i)) _ R)) *ᵥ generator R Z π =
    ((1 : Matrix (X × Z) _ R) ⊗ₖ
      ((g.permMatrix R ⊗ₖ Bᵀ) ⊗ₖ
        (g.permMatrix R ⊗ₖ Equiv.Perm.permMatrix R (Equiv.piCongrRight p)))) *ᵥ
        generator R Z π := by
  funext ⟨⟨x, z⟩, ⟨y, w⟩, x', q⟩
  simp only [mulVec, dotProduct, kroneckerMap_apply, Fintype.sum_prod_type, generator,
    PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq,
    one_apply, Prod.mk.injEq, transpose_apply]
  simp only [ite_and, ite_mul, mul_ite, zero_mul, mul_zero, one_mul, mul_one, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  rw [Fintype.sum_eq_single y (fun b hb => by simp [Ne.symm hb]),
    Fintype.sum_eq_single w (fun b hb => by simp [Ne.symm hb]),
    Fintype.sum_eq_single q (fun b hb => by simp [Ne.symm hb]),
    Fintype.sum_eq_single x (fun b hb => by simp [Ne.symm hb]),
    Fintype.sum_eq_single z (fun b hb => by simp [Ne.symm hb]),
    Fintype.sum_eq_single (Equiv.piCongrRight p q) (fun b hb => by simp [Ne.symm hb])]
  simp only [ite_true]
  by_cases hy : g y = x
  · subst hy
    simp [h]
  · have hy' : g.symm x ≠ y := fun e => hy (by rw [← e]; simp)
    simp [hy, hy']

end

end SectionConjecture.LogBound.Hub
