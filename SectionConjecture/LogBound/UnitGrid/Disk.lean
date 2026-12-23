import SectionConjecture.LogBound.UnitGrid.Integral
import SectionConjecture.LogBound.UnitGrid.Scale

/-!
# Evaluations on a translated unit sphere

Lemma 23.3 (`lem:mass`), the paragraph after (23.6).
A Taylor coefficient of order r costs one factor of the
inverse radius for each of its r degrees.
-/

open MvPolynomial

namespace SectionConjecture.LogBound.UnitGrid

noncomputable section

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
variable {n : ℕ}

/-- Recover a Taylor coefficient from evaluations at points at
distance exactly ‖ρ‖ in each coordinate. -/
theorem disk_coeff [IsAlgClosed K] (hn : 0 < n) (D : ℕ) (x : Fin n → K)
    (b : Fin n →₀ ℕ) {ρ : K} (hρ : 0 < ‖ρ‖) :
    ∃ (y : Power n D → Fin n → K) (c : Power n D → K),
      (∀ j i, ‖y j i - x i‖ = ‖ρ‖) ∧ (∀ j, ‖c j‖ * ‖ρ‖ ^ order b ≤ 1) ∧
      ∀ P : MvPolynomial (Fin n) K, P.totalDegree ≤ D →
        (shift x P).coeff b = ∑ j, c j * eval (y j) P := by
  obtain ⟨u, c, hu, hc, h⟩ := unit_coeff (K := K) hn D b
  let y (j : Power n D) (i : Fin n) := x i + ρ * u j i
  have hpow : ρ ^ order b ≠ 0 := pow_ne_zero _ (norm_pos_iff.mp hρ)
  refine ⟨y, fun j => c j / ρ ^ order b, ?_, ?_, ?_⟩
  · intro j i
    unfold y
    rw [add_sub_cancel_left, norm_mul, hu, mul_one]
  · intro j
    rw [norm_div, norm_pow, div_mul_cancel₀ _ (pow_pos hρ _).ne']
    exact hc j
  · intro P hP
    have he := h (stretch ρ (shift x P))
      ((degree_stretch _ _).trans ((degree_shift _ _).trans hP))
    rw [coeff_stretch] at he
    apply mul_right_cancel₀ hpow
    rw [he, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [eval_stretch, eval_shift, mul_right_comm, div_mul_cancel₀ _ hpow]

end
end SectionConjecture.LogBound.UnitGrid
