import SectionConjecture.Masser.S8.Core.Denominator
import SectionConjecture.Masser.S8.Core.Liouville
import SectionConjecture.Masser.S4.Uniformization

/-!
# S8a. Theta functions at the points `s v`

At a point `z` the theta functions are a nonzero multiple of the normalized representative
of `ι (exp z)`: `θ(z) = θ(z)_i • w` with `w = nrep (ι (exp z))` and `i = idx (ι (exp z))`.
So linear forms in `θ(z)` are multiples of linear forms in `w`, their ratios are ratios of
linear forms in `w`, and `|θ(z)_i| = ‖θ(z)‖ / ‖w‖`.
-/

open scoped SectionConjecture.Masser.PS SectionConjecture.Masser.Hilbert

open OAI.NumberTheory.Transcendence Arith Real

namespace SectionConjecture.Masser.S8a

noncomputable section

variable {σ : Type} [Fintype σ]

theorem lin_ne_zero_iff (a : σ → ℤ) (x : PS σ) : PS.lin a x ≠ 0 ↔ lf a (nrep x) ≠ 0 := by
  rw [lin_eq, lf]
  exact ⟨fun h h' => h (by rw [h', mul_zero]), fun h => mul_ne_zero (rep_idx_ne_zero x) h⟩

theorem lin_div_lin (a b : σ → ℤ) (x : PS σ) :
    PS.lin a x / PS.lin b x = lf a (nrep x) / lf b (nrep x) := by
  rw [lin_eq, lin_eq, lf, lf, mul_div_mul_left _ _ (rep_idx_ne_zero x)]

theorem lf_smul (a : σ → ℤ) (c : ℂ) (w : σ → ℂ) : lf a (c • w) = c * lf a w := by
  simp only [lf, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem norm_lf_le (a : σ → ℤ) {A : ℝ} (hA : 0 ≤ A) (ha : ∀ i, |(a i : ℝ)| ≤ A)
    (w : σ → ℂ) : ‖lf a w‖ ≤ Fintype.card σ * A * ‖w‖ := by
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i, ‖(a i : ℂ) * w i‖ ≤ ∑ _i : σ, A * ‖w‖ := Finset.sum_le_sum fun i _ => by
        rw [norm_mul, show ‖(a i : ℂ)‖ = |(a i : ℝ)| by simp]
        exact mul_le_mul (ha i) (norm_le_pi_norm w i) (norm_nonneg _) hA
    _ = _ := by simp [mul_assoc]

variable {E : ProjGroup σ} (U : Uniformization E)

/-- `θ(z)` is a nonzero multiple of the normalized representative. -/
theorem theta_eq (z : Fin U.g → ℂ) :
    U.θ z (idx (E.ι (U.exp z))) ≠ 0 ∧
      U.θ z = U.θ z (idx (E.ι (U.exp z))) • nrep (E.ι (U.exp z)) := by
  obtain ⟨h0, he⟩ := nrep_eq (U.coords z)
  refine ⟨h0, funext fun i => ?_⟩
  rw [Pi.smul_apply, he, smul_eq_mul, mul_div_cancel₀ _ h0]

theorem lf_theta (a : σ → ℤ) (z : Fin U.g → ℂ) :
    lf a (U.θ z) = U.θ z (idx (E.ι (U.exp z))) * lf a (nrep (E.ι (U.exp z))) := by
  conv_lhs => rw [(theta_eq U z).2]
  exact lf_smul _ _ _

theorem lf_theta_div (a b : σ → ℤ) (z : Fin U.g → ℂ) :
    lf a (U.θ z) / lf b (U.θ z) = lf a (nrep (E.ι (U.exp z))) / lf b (nrep (E.ι (U.exp z))) := by
  rw [lf_theta, lf_theta, mul_div_mul_left _ _ (theta_eq U z).1]

/-- `|θ(z)_i| ‖w‖ = ‖θ(z)‖`. -/
theorem norm_theta (z : Fin U.g → ℂ) :
    ‖U.θ z‖ = ‖U.θ z (idx (E.ι (U.exp z)))‖ * ‖nrep (E.ι (U.exp z))‖ := by
  conv_lhs => rw [(theta_eq U z).2]
  exact norm_smul _ _

/-- Masser's Lemma 13: a lower bound for a nonvanishing linear form in `θ(z)`. -/
theorem le_norm_lf_theta (a : σ → ℤ) (z : Fin U.g → ℂ) {r m t : ℝ}
    (hθ : exp (-m) ≤ ‖U.θ z‖) (hw : ‖nrep (E.ι (U.exp z))‖ ≤ exp r)
    (hl : exp (-t) ≤ ‖lf a (nrep (E.ι (U.exp z)))‖) :
    exp (-(m + r + t)) ≤ ‖lf a (U.θ z)‖ := by
  rw [lf_theta, norm_mul]
  have hw0 : 0 < ‖nrep (E.ι (U.exp z))‖ := norm_pos_iff.mpr (nrep_ne_zero _)
  have hc : exp (-(m + r)) ≤ ‖U.θ z (idx (E.ι (U.exp z)))‖ := by
    have h := norm_theta U z
    have : exp (-m) ≤ ‖U.θ z (idx (E.ι (U.exp z)))‖ * exp r :=
      hθ.trans (h.le.trans (mul_le_mul_of_nonneg_left hw (norm_nonneg _)))
    rw [neg_add, exp_add, exp_neg r]
    rw [← div_le_iff₀ (exp_pos r)] at this
    simpa [div_eq_mul_inv] using this
  rw [neg_add, exp_add]
  exact mul_le_mul hc hl (exp_pos _).le (norm_nonneg _)

end

end SectionConjecture.Masser.S8a
