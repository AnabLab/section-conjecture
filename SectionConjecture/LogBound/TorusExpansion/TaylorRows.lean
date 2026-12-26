import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPowerSeries.Trunc

/-!
# Ordinary Taylor jets in the scalar torus coordinates

Trperiod 946–969. A multilinear Taylor coefficient on the diagonal is
a homogeneous polynomial. Keep all of its coefficients in a single
multivariate series so that every total truncation gives the same jet.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusExpansion

noncomputable section

open Filter Topology MvPolynomial

variable {h : ℕ} {x : Fin h → ℂ} {f : (Fin h → ℂ) → ℂ}
    {F : MvPowerSeries (Fin h) ℂ}

/-- Evaluation of each jet gives the partial sum of the complex Taylor series. -/
def TaylorAt (f : (Fin h → ℂ) → ℂ) (x : Fin h → ℂ) (F : MvPowerSeries (Fin h) ℂ) : Prop :=
  ∃ P : FormalMultilinearSeries ℂ (Fin h → ℂ) ℂ, HasFPowerSeriesAt f P x ∧
    ∀ n u, eval u (F.truncTotal n) = ∑ i ∈ Finset.range n, P i (fun _ => u)

namespace TaylorAt

variable (P : FormalMultilinearSeries ℂ (Fin h → ℂ) ℂ)

private def term (n : ℕ) : MvPolynomial (Fin h) ℂ :=
  ∑ a : Fin n → Fin h, C (P n (fun i => Pi.single (a i) 1)) * ∏ i, X (a i)

private theorem homogeneous (n : ℕ) : (term P n).IsHomogeneous n := by
  refine IsHomogeneous.sum _ _ _ fun a _ => IsHomogeneous.C_mul ?_ _
  simpa using IsHomogeneous.prod Finset.univ (fun i => X (a i) : Fin n → MvPolynomial (Fin h) ℂ)
    (fun _ => 1) (fun i _ => isHomogeneous_X ℂ _)

private theorem eval_term (n : ℕ) (u : Fin h → ℂ) :
    eval u (term P n) = P n (fun _ => u) := by
  have hu : ∑ j, u j • (Pi.single j 1 : Fin h → ℂ) = u := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply]
  have he := (P n).map_sum (α := fun _ => Fin h)
    (fun _ j => u j • (Pi.single j 1 : Fin h → ℂ))
  simp only [hu, ContinuousMultilinearMap.map_smul_univ, smul_eq_mul] at he
  simp only [term, map_sum, map_mul, eval_C, map_prod, eval_X]
  rw [he]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private def series : MvPowerSeries (Fin h) ℂ := fun d => (term P d.degree).coeff d

private theorem trunc (n : ℕ) :
    (series P).truncTotal n = ∑ i ∈ Finset.range n, term P i := by
  ext d : 1
  rw [MvPowerSeries.coeff_truncTotal_eq_ite, coeff_sum]
  split_ifs with hd
  · exact (Finset.sum_eq_single_of_mem (f := fun i => (term P i).coeff d)
      d.degree (Finset.mem_range.mpr hd)
      (fun i _ hi => (homogeneous P i).coeff_eq_zero (d := d) (Ne.symm hi))).symm
  · symm
    refine Finset.sum_eq_zero fun i hi => (homogeneous P i).coeff_eq_zero ?_
    intro e
    apply hd
    rw [e]
    exact Finset.mem_range.mp hi

theorem of_analyticAt (hf : AnalyticAt ℂ f x) : ∃ F, TaylorAt f x F := by
  obtain ⟨Q, hQ⟩ := hf
  refine ⟨series Q, Q, hQ, fun n u => ?_⟩
  rw [trunc, map_sum]
  exact Finset.sum_congr rfl fun i _ => eval_term Q i u

theorem constant (hF : TaylorAt f x F) : MvPowerSeries.constantCoeff F = f x := by
  obtain ⟨Q, hQ, ht⟩ := hF
  simpa only [eval_zero, MvPowerSeries.constantCoeff_truncTotal_eq_ite, zero_lt_one,
    ite_true, Finset.sum_range_one, hQ.coeff_zero] using ht 1 0

theorem converges (hF : TaylorAt f x F) :
    ∀ᶠ y in 𝓝 x, Tendsto (fun n => eval (y - x) (F.truncTotal n)) atTop (𝓝 (f y)) := by
  obtain ⟨Q, hQ, ht⟩ := hF
  filter_upwards [hQ.eventually_hasSum_sub] with y hy
  simp_rw [ht]
  exact hy.tendsto_sum_nat

end TaylorAt
end
end SectionConjecture.LogBound.TorusExpansion
