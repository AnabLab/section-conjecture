import SectionConjecture.LogBound.Branches.Rescale
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Roots

/-!
# Heights of the unmarked coordinates at algebraic parameter values

Proposition 12.1(3), (11.1). Apply the integer-polynomial estimate of
`Arith/AlgHeight/GridInterpolation.lean` to all the coefficients at
each place before taking heights. Only the fixed number of graph
coordinates is charged. The leading coefficient will be kept nonzero
on the chosen open.
-/

open OAI.NumberTheory.Transcendence.Arith
open MvPolynomial Emb Elim

namespace SectionConjecture.LogBound.Branches

noncomputable section

variable {K ι κ : Type} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
  [Fintype ι] [Fintype κ] {d : ℝ}

/-- Cost of a root of one nonvanishing specialization. -/
theorem root_height {P : MvPolynomial (Option ι) ℤ} (hp : IntMvSize d d P)
    (hd : 0 ≤ d) {x : ι → K} {z : K} (hz : Holds x P z) :
    height z ≤ Real.log 2 + (Nat.card ι * d + d + d * affineHeight x) := by
  apply (height_root_le hz.1 hz.2).trans
  gcongr
  refine (projectiveHeight_le_affineHeight _).trans ?_
  have hf := Set.finite_range x
  apply ((budget_arch (by positivity)).add ((budget_logsAff hf).mul hd)).aff
  intro v j
  rw [coeff_atTuple]
  exact GridInterpolation.embedding_aeval_le v (hp.optionCoeff j)
    (v.logsAff_nonneg hf) (v.abv_le_exp_logsAff hf)

/-- A fixed constant, uniform in the field of the sample and the scale. -/
def cost (ι κ : Type) (c : ℚ) : ℝ :=
  1 + Nat.card κ * (height c + Real.log 2 + Nat.card ι + 2)

theorem cost_pos (ι κ : Type) (c : ℚ) : 0 < cost ι κ c := by
  unfold cost
  have := height_nonneg c
  have : 0 < Real.log 2 := Real.log_pos (by norm_num)
  positivity

omit [Fintype ι] in
private theorem absorb {h b d : ℝ} (hh : 0 ≤ h) (hb : 0 ≤ b) (hd : 1 ≤ d) :
    h + Real.log 2 + (Nat.card ι * d + d + d * b) ≤
      (h + Real.log 2 + Nat.card ι + 2) * d * (1 + b) := by
  have hd' : 0 ≤ d := by linarith
  have hl : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h₁ := mul_le_mul_of_nonneg_left hd (add_nonneg hh hl)
  have h₂ : 0 ≤ (h + Real.log 2 + Nat.card ι + 1) * d * b := by positivity
  linarith only [h₁, h₂, hd']

/-- Joint affine height after undoing a fixed rational scaling. -/
theorem tuple_height (c : ℚ) {x : ι → K} {w : κ → K} (hd : 1 ≤ d)
    (hp : ∀ i, ∃ (P : MvPolynomial (Option ι) ℤ) (y : K),
      IntMvSize d d P ∧ Holds x P y ∧ w i = algebraMap ℚ K c * y) :
    1 + affineHeight w ≤ cost ι κ c * d * (1 + affineHeight x) := by
  have bound (i : κ) :
      height (w i) ≤ (height c + Real.log 2 + Nat.card ι + 2) * d * (1 + affineHeight x) := by
    obtain ⟨P, y, hP, hy, eq⟩ := hp i
    rw [eq]
    apply (height_mul_le _ _).trans
    rw [height_map]
    have h := root_height hP (by linarith) hy
    exact (add_le_add_right h _).trans (by
      rw [← add_assoc]
      exact absorb (ι := ι) (height_nonneg c) (affineHeight_nonneg x) hd)
  have sum := (affineHeight_le_sum w).trans (Finset.sum_le_sum (fun i _ => bound i))
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card] at sum
  have hpos : 0 ≤ d * affineHeight x := mul_nonneg (by linarith) (affineHeight_nonneg x)
  unfold cost
  linarith only [hd, hpos, sum]

end
end SectionConjecture.LogBound.Branches
