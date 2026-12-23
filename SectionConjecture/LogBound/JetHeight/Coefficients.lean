import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Mv
import SectionConjecture.LogBound.Complexity.Mass

/-!
# The joint affine height of a family of coefficients

For the specialization estimate in Lemma 12.2 (`lem:equations`),
work at all places at once. At each place bound every coefficient
of every row in terms of the same constants. The count of summands
costs only at the infinite places. Neither the number of rows nor
the chosen coefficient indices enter the bound.
-/

open MvPolynomial Real OAI.NumberTheory.Transcendence.Arith

namespace SectionConjecture.LogBound.JetHeight

open Complexity

noncomputable section

variable {k σ τ : Type} [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k]

variable {p : MvPolynomial σ k} {x : τ → k} {N m : ℕ} {w : σ → ℕ}

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] in
/-- One coefficient at one place. The summand count is at most
two to the number of leaves in the expression. -/
theorem local_bound (hx : (Set.range x).Finite) (hp : Built (Set.range x) w p N m)
    (v : Emb k) (d : σ →₀ ℕ) :
    v.abv (AddMonoidAlgebra.coeff p d) ≤ exp (v.arch (N * log 2) + N * v.logsAff x) := by
  classical
  let E := hp.expansion.some
  rw [E.read]
  apply v.abv_sum_le_of_card
  · rw [Finset.card_univ, exp_nat_mul, exp_log (by norm_num : (0 : ℝ) < 2)]
    exact_mod_cast E.count
  intro i _
  split
  · rw [exp_nat_mul]
    apply E.size v.abv _ (one_le_exp (v.logsAff_nonneg hx)) _ i
    rintro _ ⟨j, rfl⟩
    exact v.abv_le_exp_logsAff hx j
  · rw [map_zero]
    exact (exp_pos _).le

/-- Any selection of coefficients, possibly with repetitions, in
any family built from one finite set of constants. -/
theorem coefficients {ι : Type} (hx : (Set.range x).Finite) {f : ι → MvPolynomial σ k}
    (hf : ∀ i, Built (Set.range x) w (f i) N m) (d : ι → σ →₀ ℕ) :
    affineHeight (fun i => AddMonoidAlgebra.coeff (f i) (d i)) ≤
      N * (log 2 + affineHeight x) := by
  rw [mul_add]
  have h : 0 ≤ (N : ℝ) * log 2 :=
    mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by norm_num))
  apply ((Emb.budget_arch h).add ((Emb.budget_logsAff hx).mul (Nat.cast_nonneg N))).aff
  exact fun v i => local_bound hx (hf i) v (d i)

end
end SectionConjecture.LogBound.JetHeight
