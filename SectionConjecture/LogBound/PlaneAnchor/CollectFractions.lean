import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Algebra
import Mathlib.Analysis.Complex.Basic

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor

/-- Take a common time pole and denominator before evaluation.
The identities also hold where an individual denominator vanishes. -/
theorem collect_fractions {A I X : Type} [CommRing A] [Finite I]
    (σ : X → A →+* ℂ) (r : X → ℂ) (f : X → I → ℂ)
    (hf : ∀ i, ∃ (p h : Polynomial A) (k : ℕ), IsUnit (h.coeff 0) ∧
      ∀ x, (p.map (σ x)).eval (r x) =
        r x ^ k * (h.map (σ x)).eval (r x) * f x i) :
    ∃ (P : I → Polynomial A) (H : Polynomial A) (k : ℕ), IsUnit (H.coeff 0) ∧
      ∀ x i, ((P i).map (σ x)).eval (r x) =
        r x ^ k * (H.map (σ x)).eval (r x) * f x i := by
  classical
  have := Fintype.ofFinite I
  choose p h k hu hp using hf
  -- Clear the other denominators and time poles from each numerator.
  refine ⟨fun i => p i * ∏ j ∈ Finset.univ.erase i, (Polynomial.X ^ k j * h j), ∏ j, h j,
    ∑ j, k j, ?_, fun x i => ?_⟩
  · have hc : (∏ j, h j).coeff 0 = ∏ j, (h j).coeff 0 := by
      simp only [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
    rw [hc]
    exact ⟨∏ j, (hu j).unit, by rw [Units.coe_prod]; rfl⟩
  · simp only [Polynomial.map_mul, Polynomial.map_prod, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_pow, Polynomial.eval_X, hp]
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    ring

end SectionConjecture.LogBound.PlaneAnchor
