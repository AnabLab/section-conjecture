import SectionConjecture.LogBound.PlaneAnchor.AdjointUniversal
import Mathlib.Analysis.Analytic.Polynomial

/-!
# The chosen numerators are analytic in the plane coefficients

Every coefficient of the universal column is a rational polynomial over a power of the
denominator, so its specialization is a quotient of polynomial functions on the infinity open.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.PlaneEquation

open MvPolynomial PlaneTest

/-- A polynomial over the localization away from `D` evaluates analytically, jointly in the
point and the coefficients, under every specialization that extends evaluation at `c`. -/
private theorem analytic_eval_away {σ : Type} [Fintype σ] (D : MvPolynomial σ ℚ)
    (P : MvPolynomial (Fin 2) (Localization.Away D)) :
    ∃ f : (σ → ℂ) × ℂ × ℂ → ℂ, ∀ c : σ → ℂ, ∀ φ : Localization.Away D →+* ℂ,
      φ.comp (algebraMap (MvPolynomial σ ℚ) _) = (aeval c).toRingHom → ∀ z : ℂ × ℂ,
        AnalyticAt ℂ f (c, z) ∧ f (c, z) = eval ![z.1, z.2] (MvPolynomial.map φ P) := by
  choose n a ha using fun m : Fin 2 →₀ ℕ => IsLocalization.Away.surj D (P.coeff m)
  refine ⟨fun x => ∑ m ∈ P.support,
    aeval x.1 (a m) / aeval x.1 D ^ n m * (x.2.1 ^ m 0 * x.2.2 ^ m 1), fun c φ hφ z => ?_⟩
  have hφ' : ∀ p, φ (algebraMap _ _ p) = aeval c p := fun p => DFunLike.congr_fun hφ p
  have hD : aeval c D ≠ 0 := by
    rw [← hφ']
    exact ((IsLocalization.Away.algebraMap_isUnit D).map φ).ne_zero
  constructor
  · refine Finset.analyticAt_fun_sum _ fun m _ => ?_
    have hc : ∀ i, AnalyticAt ℂ (fun x : (σ → ℂ) × ℂ × ℂ => x.1 i) (c, z) := fun i =>
      ((ContinuousLinearMap.proj i).comp
        (ContinuousLinearMap.fst ℂ (σ → ℂ) (ℂ × ℂ))).analyticAt _
    refine ((AnalyticAt.aeval_mvPolynomial hc (a m)).div
      ((AnalyticAt.aeval_mvPolynomial hc D).pow _) (pow_ne_zero _ hD)).mul ?_
    have h1 : AnalyticAt ℂ (fun x : (σ → ℂ) × ℂ × ℂ => x.2.1) (c, z) :=
      analyticAt_fst.comp analyticAt_snd
    have h2 : AnalyticAt ℂ (fun x : (σ → ℂ) × ℂ × ℂ => x.2.2) (c, z) :=
      analyticAt_snd.comp analyticAt_snd
    exact (h1.pow _).mul (h2.pow _)
  · rw [MvPolynomial.eval_map, MvPolynomial.eval₂_eq']
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Fin.prod_univ_two]
    congr 1
    · dsimp only
      rw [div_eq_iff (pow_ne_zero _ hD), ← hφ', ← hφ', ← map_pow, ← map_mul, ha]

/-- C2.12–15 of trperiod, Lemma `lem:gen`. Evaluate one of the chosen
numerators analytically in the plane coefficients on the infinity open,
including at a nodal curve. No smoothness hypothesis on the curve. -/
theorem analytic_column {d : ℕ} (hd : 3 ≤ d) (i : FrameLabels d) :
    ∃ f : (Terms d → ℂ) × ℂ × ℂ → ℂ, ∀ c : Terms d → ℂ,
      ∀ h : IsUnit (infinityTest c), ∀ z : ℂ × ℂ,
        AnalyticAt ℂ f (c, z) ∧
          f (c, z) = eval ![z.1, z.2] (frameColumn (chosenSplits hd c h) i) := by
  obtain ⟨f, hf⟩ := analytic_eval_away (denominator d)
    (frameColumn (chosenSplits hd (coeffs d) (coeffs_good d)) i)
  refine ⟨f, fun c h z => ?_⟩
  rw [← frameColumn_natural hd (coeffs d) (coeffs_good d) c h (coeffMap c h)
    (coeffMap_apply c h) i]
  exact hf c (coeffMap c h) (by unfold coeffMap; exact IsLocalization.Away.lift_comp _ _) z

end SectionConjecture.LogBound.PlaneAnchor.PlaneEquation
