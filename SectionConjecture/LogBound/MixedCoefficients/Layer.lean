import SectionConjecture.LogBound.MixedCoefficients.Data

/-!
# Recover the coefficient in one weighted layer

Theorem C.2 (`thm:many`). Several monomials can have the same
degree on a line. The tuple of all directions still separates them.
-/

namespace SectionConjecture.LogBound.MixedCoefficients

noncomputable section

open OAI.NumberTheory.Transcendence
open Schanuel.Places PadicSchanuel
open scoped Classical

variable {m : ℕ}

/-- Theorem C.2 (`thm:many`), finite Laurent sum in the direction
variables. The given index belongs to the layer because every
weight is positive. The exponent map is injective, so there is
just one summand at this exponent, even for nonzero pole orders. -/
theorem slice_coeff {w : Fin m → ℕ} (hw : ∀ i, 0 < w i)
    (p : Fin m → ℕ) (c : (Fin m → ℕ) → ℂ) (a : Fin m → ℕ) :
    (slice w p c (degree w a)).coeff (exponent p a) = c a := by
  have ha : a ∈ layer w (degree w a) := by
    rw [layer, Finset.mem_filter]
    refine ⟨Fintype.mem_piFinset.mpr fun i => ?_, rfl⟩
    rw [Finset.mem_range, Nat.lt_succ_iff]
    exact (Nat.le_mul_of_pos_left (a i) (hw i)).trans
      (Finset.single_le_sum (f := fun j => w j * a j)
        (fun j _ => Nat.zero_le _) (Finset.mem_univ i))
  have hinj : Function.Injective (exponent p) := by
    intro b d hbd
    funext i
    have hi := congrFun hbd i
    dsimp only [exponent] at hi
    omega
  rw [slice, AddMonoidAlgebra.coeff_sum, Finset.sum_apply', Finset.sum_eq_single_of_mem a ha]
  · rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
  · intro b _ hba
    rw [AddMonoidAlgebra.coeff_single]
    exact Finsupp.single_eq_of_ne' (fun h => hba (hinj h))

end
end SectionConjecture.LogBound.MixedCoefficients
