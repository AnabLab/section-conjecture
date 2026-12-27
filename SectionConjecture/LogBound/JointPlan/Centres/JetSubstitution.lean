import SectionConjecture.LogBound.JointPlan.Centres.OutputInverses

/-!
# Uniform coefficient bound for a substitution of jets

The estimate used for the ordinary matrices of Lemma 17.1 and the change to logarithmic
coordinates (`trrank.tex` 185–227).
-/

namespace SectionConjecture.LogBound.JointPlan.Centres

open Equations.Jet MvPolynomial

/-- Bounds on the images of the displacement generators give a polynomial bound on the
image of the unit coefficient ball. The exponent is the largest surviving monomial degree
and the constant is independent of the particular substitution (`trrank.tex` 185–227). -/
theorem jetBound_of_delta {σ : Type} [Finite σ] {n : ℕ} {K : ℝ} (hK : 1 ≤ K)
    (f : Ambient.Space ℂ σ (n + 1) →ₐ[ℂ] Ambient.Space ℂ σ (n + 1))
    (hf : ∀ j, JetBound K (f (Ambient.delta ℂ σ (n + 1) j)))
    {x : Ambient.Space ℂ σ (n + 1)} (hx : JetBound 1 x) :
    JetBound ((Fintype.card (Low σ (n + 1)) : ℝ) *
      (((Fintype.card (Low σ (n + 1)) : ℝ) + 1) * K) ^ n) (f x) := by
  classical
  let D : ℝ := Fintype.card (Low σ (n + 1))
  let B : ℝ := (D + 1) * K
  let g := f.comp (Ambient.proj ℂ σ (n + 1))
  have hD : 0 ≤ D := Nat.cast_nonneg _
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hB : 1 ≤ B := one_le_mul_of_one_le_of_one_le (by linarith) hK
  have hgen (j : σ) : ‖jetCoeff σ (n + 1) (g (X j))‖ ≤ K :=
    norm_jetCoeff_le_of_jetBound hK₀ (hf j)
  have hmon (k : ℕ) (s : σ →₀ ℕ) (hs : s.degree = k) :
      ‖jetCoeff σ (n + 1) (g (monomial s (1 : ℂ)))‖ ≤ B ^ k := by
    induction k generalizing s with
    | zero =>
      rw [(Finsupp.degree_eq_zero_iff s).mp hs, monomial_zero', C_1, map_one, pow_zero]
      exact norm_jetCoeff_one_le
    | succ k ih =>
      obtain ⟨j, hj⟩ : s.support.Nonempty := by
        rw [Finsupp.support_nonempty_iff]
        rintro rfl
        simp at hs
      have hle : Finsupp.single j 1 ≤ s := by
        rw [Finsupp.single_le_iff]
        exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hj)
      have hs' : s = (s - Finsupp.single j 1) + Finsupp.single j 1 :=
        (tsub_add_cancel_of_le hle).symm
      have hdeg : (s - Finsupp.single j 1).degree = k := by
        rw [hs', map_add, Finsupp.degree_single] at hs
        omega
      rw [hs', monomial_add_single, pow_one, map_mul]
      calc
        _ ≤ D * (‖jetCoeff σ (n + 1) (g (monomial (s - Finsupp.single j 1) 1))‖ *
            ‖jetCoeff σ (n + 1) (g (X j))‖) := norm_jetCoeff_mul_le _ _
        _ ≤ D * (B ^ k * K) := by
          gcongr
          · exact ih _ hdeg
          · exact hgen j
        _ ≤ (D + 1) * (B ^ k * K) :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
            (mul_nonneg (pow_nonneg (zero_le_one.trans hB) _) hK₀)
        _ = B ^ (k + 1) := by
          rw [pow_succ]
          dsimp only [B]
          ring
  have hsum : f x = ∑ m : Low σ (n + 1),
      jetCoeff σ (n + 1) x m • g (monomial m.val (1 : ℂ)) := by
    calc
      f x = f (∑ m : Low σ (n + 1),
          jetCoeff σ (n + 1) x m • Ambient.proj ℂ σ (n + 1) (monomial m.val (1 : ℂ))) :=
        congrArg f (Outputs.sum_jetCoeff_smul_proj x).symm
      _ = _ := by simp only [map_sum, map_smul, g, AlgHom.comp_apply]
  apply jetBound_of_norm_le
  rw [hsum, map_sum]
  calc
    _ ≤ ∑ _m : Low σ (n + 1), B ^ n := by
      refine norm_sum_le_of_le _ fun m _ => ?_
      rw [map_smul, norm_smul]
      calc
        _ ≤ 1 * ‖jetCoeff σ (n + 1) (g (monomial m.val (1 : ℂ)))‖ :=
          mul_le_mul_of_nonneg_right ((jetBound_iff x).mp hx m) (norm_nonneg _)
        _ ≤ _ := by
          rw [one_mul]
          exact (hmon _ _ rfl).trans (pow_le_pow_right₀ hB (Nat.le_of_lt_succ m.prop))
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]

end SectionConjecture.LogBound.JointPlan.Centres
