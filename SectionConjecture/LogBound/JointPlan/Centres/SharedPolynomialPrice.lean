import SectionConjecture.LogBound.JointPlan.Centres.ReservedPolynomialSize
import SectionConjecture.LogBound.JointPlan.Centres.LogTaylorColumns

/-!
# Uniform error for shared polynomials

Trrank 184–196. The chart conversion is priced at the unit centre
and at the fixed Tate period. Only forward norms of the moving
point variables and the two ramp factors will be used.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres.FactorialColumns

open Equations.Jet MvPolynomial
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {σ : Type} {S : MarkedWires.Shape} {h d R : ℕ} {H : Ranks.Hodge h d R}
    {Q B E : ℝ}

private theorem self_exp (x : ℝ) : x ≤ Real.exp x :=
  (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)

theorem size_input_monomial (m : σ →₀ ℕ) (hm : (m.degree : ℝ) ≤ Q) :
    PolynomialSize Q (monomial m 1) := by
  have he : (monomial m (1 : ℂ)).totalDegree = m.degree := by
    rw [totalDegree_monomial _ one_ne_zero, Finsupp.degree_apply]
    rfl
  rw [PolynomialSize, he, MvPolynomial.norm_monomial, norm_one]
  exact ⟨hm, Real.one_le_exp ((Nat.cast_nonneg _).trans hm)⟩

theorem size_liePolynomial (A : HodgeData S H) (μ : Request h d) (hd : (d : ℝ) ≤ Q) :
    PolynomialSize Q (liePolynomial A μ) := by
  let v (j : Fin h) := (X (A.jets.torusAndLie (.inr j)) - 1 :
    MvPolynomial A.jets.pointVariables.α ℂ)
  have hv (j) : ‖v j‖ ≤ 2 := (norm_sub_le _ _).trans (by simp only [norm_X, norm_one]; norm_num)
  have dv (j) : (v j).totalDegree ≤ 1 := (totalDegree_sub _ _).trans (by simp)
  change PolynomialSize Q (∏ j, v j ^ μ.exp j)
  constructor
  · refine le_trans (Nat.cast_le.mpr ?_) hd
    refine (totalDegree_finsetProd _ _).trans (le_trans ?_ μ.bound)
    refine Finset.sum_le_sum fun j _ => (totalDegree_pow _ _).trans ?_
    simpa only [mul_one] using Nat.mul_le_mul_left (μ.exp j) (dv j)
  calc
    _ ≤ ∏ j, ‖v j ^ μ.exp j‖ := Finset.norm_prod_le _ _
    _ ≤ ∏ j, Real.exp 1 ^ μ.exp j := by
      refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ =>
        (norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) ?_ _)
      exact (hv j).trans (by linarith [Real.add_one_le_exp 1])
    _ = Real.exp ((∑ j, μ.exp j : ℕ) : ℝ) := by
      rw [Finset.prod_pow_eq_pow_sum, ← Real.exp_nat_mul, mul_one]
    _ ≤ Real.exp Q := Real.exp_le_exp.mpr ((Nat.cast_le.mpr μ.bound).trans hd)

private theorem ramp_size (R : ℕ) (u f : σ) :
    (rampPolynomial R u f).totalDegree ≤ 1 + R ∧
      ‖rampPolynomial R u f‖ ≤ (R.factorial : ℝ) := by
  unfold rampPolynomial
  constructor
  · refine (totalDegree_mul _ _).trans (Nat.add_le_add ?_ ?_)
    · exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X, zero_add])
    · exact (totalDegree_X_pow _ _).le
  refine (norm_mul_le _ _).trans ?_
  have h₁ := norm_mul_le (C (R.factorial : ℂ) : MvPolynomial σ ℂ) (X u)
  have h₂ := norm_pow_le (X f : MvPolynomial σ ℂ) R
  simpa only [MvPolynomial.norm_C, Complex.norm_natCast, MvPolynomial.norm_X,
    one_pow, mul_one] using mul_le_mul h₁ h₂ (norm_nonneg _) (by positivity)

theorem size_sharedPolynomial (A : HodgeData S H) (u f : A.outputVariables.α)
    (g : MvPolynomial A.jets.pointVariables.α ℂ) (hg : PolynomialSize Q g)
    (hR : 1 + (R : ℝ) ≤ Q) (hf : (R.factorial : ℝ) ≤ Q) :
    PolynomialSize (2 * Q) (sharedPolynomial A u f g) := by
  obtain ⟨hd, hm⟩ := ramp_size R u f
  rw [two_mul]
  constructor
  · refine le_trans (Nat.cast_le.mpr (totalDegree_mul _ _)) ?_
    rw [Nat.cast_add]
    exact add_le_add ((Nat.cast_le.mpr hd).trans (by simpa using hR))
      ((Nat.cast_le.mpr (totalDegree_rename_le _ _)).trans hg.1)
  rw [Real.exp_add]
  exact (norm_mul_le _ _).trans (mul_le_mul (hm.trans (hf.trans (self_exp Q)))
    ((norm_rename_le _ _).trans hg.2) (norm_nonneg _) (Real.exp_pos _).le)

/-- Fixed bound for both directions of the Tate period. -/
def periodCost (τ : ℂˣ) := max 1 (max ‖τ.val‖ ‖τ⁻¹.val‖)

/-- A single threshold for all the fixed factors. The norm of the
original polynomial is estimated before adjoining the ramp. -/
def sharedThreshold (σ : Type) [Finite σ] (R : ℕ) (τ : ℂˣ) : ℝ :=
  max (max (1 + (R : ℝ)) (R.factorial : ℝ))
    (max (logChangeConstant σ R * periodCost τ ^ (R * R))
      (∑ i : Fin R, logTaylorRadius σ i.val 3))

private theorem chart_radius [Finite σ] (i : Fin R) (τ : ℂˣ)
    (hQ : sharedThreshold σ R τ ≤ Q) (hB : Q ≤ B) :
    logTaylorRadius σ i.val (3 * Real.exp B) ≤ Real.exp (B + B) := by
  have hl : logTaylorRadius σ i.val 3 ≤ Q := by
    refine (Finset.single_le_sum (f := fun j : Fin R => logTaylorRadius σ j.val 3)
      (fun _ _ => by unfold logTaylorRadius; positivity) (Finset.mem_univ i)).trans ?_
    exact (le_max_right _ _).trans ((le_max_right _ _).trans hQ)
  rw [Real.exp_add]
  refine le_trans (b := logTaylorRadius σ i.val 3 * Real.exp B) ?_
    (mul_le_mul_of_nonneg_right (hl.trans (hB.trans (self_exp B))) (Real.exp_pos _).le)
  unfold logTaylorRadius
  exact le_of_eq (by ring)

private theorem chart_mass (P : MvPolynomial σ ℂ)
    (hp : PolynomialSize (2 * Q) P) (hQ : 0 ≤ Q) :
    Complexity.mass (NormedField.toAbsoluteValue ℂ) P * P.totalDegree * Q ≤
      Real.exp (5 * Q) := by
  have hm : Complexity.mass (NormedField.toAbsoluteValue ℂ) P = ‖P‖ :=
    (MvPolynomial.norm_eq_sum _).symm
  rw [hm, show 5 * Q = (2 * Q + 2 * Q) + Q by ring, Real.exp_add, Real.exp_add]
  exact mul_le_mul (mul_le_mul hp.2 (hp.1.trans (self_exp _)) (Nat.cast_nonneg _)
    (Real.exp_pos _).le) (self_exp _) hQ (by positivity)

variable (A : HodgeData S H) (i : Fin R) (τ : ℂˣ)
    (y z : A.outputVariables.α → ℂˣ) (u f : A.outputVariables.α)

set_option maxHeartbeats 400000 in
theorem jetBound_sharedPolynomial (hQ : sharedThreshold A.outputVariables.α R τ ≤ Q)
    (hB : Q ≤ B) (hE : 0 ≤ E)
    (hz : ∀ j, ‖(z j).val‖ ≤ Real.exp B)
    (hd : ∀ j, ‖(y j).val - (z j).val‖ ≤ Real.exp (-E))
    (g : MvPolynomial A.jets.pointVariables.α ℂ) (hg : PolynomialSize Q g) :
    JetBound (Real.exp (-E + 9 * Q * B))
      (logTaylor i.val τ y (sharedPolynomial A u f g) -
        logTaylor i.val τ z (sharedPolynomial A u f g)) := by
  have hR : 1 + (R : ℝ) ≤ Q := (le_max_left _ _).trans ((le_max_left _ _).trans hQ)
  have hf : (R.factorial : ℝ) ≤ Q := (le_max_right _ _).trans ((le_max_left _ _).trans hQ)
  have hQ₁ : 1 ≤ Q := (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans hR
  have hQ₀ := zero_le_one.trans hQ₁
  have hB₁ := hQ₁.trans hB
  have he := Real.one_le_exp (hQ₀.trans hB)
  have price : logChangePrice A.outputVariables.α i.val (periodCost τ) ≤ Q :=
    (logChangePrice_uniform _ R (show 1 ≤ periodCost τ from le_max_left _ _) i).trans
      ((le_max_left _ _).trans ((le_max_right _ _).trans hQ))
  have ht : unitBound (periodCost τ) τ :=
    ⟨(le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩
  have hy (j) : 1 + ‖(y j).val‖ ≤ 3 * Real.exp B := by
    have hh : ‖(y j).val‖ ≤ ‖(y j).val - (z j).val‖ + ‖(z j).val‖ := by
      simpa only [sub_add_cancel] using norm_add_le ((y j).val - (z j).val) (z j).val
    linarith only [hh, hd j, hz j, he, Real.exp_le_one_iff.mpr (neg_nonpos.mpr hE)]
  let P := sharedPolynomial A u f g
  have hp := size_sharedPolynomial A u f g hg hR hf
  have bound := jetBound_logTaylor_sub_exp (n := i.val) (le_max_left _ _) ht hQ₀ price
    (by linarith only [he] : 1 ≤ 3 * Real.exp B) hy
    (fun j => by linarith only [he, hz j]) hd P le_rfl (chart_mass P hp hQ₀)
    (chart_radius i τ hQ hB)
  refine bound.mono (Real.exp_le_exp.mpr ?_)
  have hdg : (P.totalDegree : ℝ) ≤ 2 * Q := hp.1
  linarith only [mul_le_mul_of_nonneg_right hdg (zero_le_one.trans hB₁),
    mul_le_mul_of_nonneg_left hB₁ hQ₀]

end SectionConjecture.LogBound.JointPlan.Centres.FactorialColumns
