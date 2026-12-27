import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.PeriodSystem
import SectionConjecture.LogBound.PlaneAnchor.AlgebraicFace
import SectionConjecture.LogBound.PlaneAnchor.MatrixAtFace

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open Filter Topology
open scoped KaehlerDifferential

/-- Recover a single algebraic one-form from a removable pole in
the direction of every marked plot. Here the coefficient at the pole
order is taken after applying the plot to the numerator. -/
theorem tangent_coefficient {B : Hall} {I : Type} [Fintype I]
    (ω : I → Ω[B.A⁄ℚ]) (P : I → Polynomial B.A) (H : Polynomial B.A)
    (k : ℕ) (hu : IsUnit (H.coeff 0)) :
    ∃ η : Ω[B.A⁄ℚ], ∀ (g : Plot B) (f : ℂ → ℂ), ContinuousAt f 0 →
      (∀ᶠ r in 𝓝[≠] (0 : ℂ),
        (∑ i, ((P i).map (B.eval (g.pt 0))).eval r * g.hit (ω i)) =
        r ^ k * (H.map (B.eval (g.pt 0))).eval r * f r) →
      f 0 = g.hit η := by
  -- The form is the coefficient at the pole order divided by the unit term of `H`.
  refine ⟨∑ i, (↑hu.unit⁻¹ * (P i).coeff k) • ω i, fun g f hf h => ?_⟩
  set σ := B.eval (g.pt 0)
  have hg : ContinuousAt (fun r => (H.map σ).eval r * f r) 0 :=
    (H.map σ).continuous.continuousAt.mul hf
  have hev : ∀ᶠ r in 𝓝[≠] (0 : ℂ),
      (∑ i, (P i).map σ * Polynomial.C (g.hit (ω i))).eval r =
        r ^ k * ((H.map σ).eval r * f r) := by
    filter_upwards [h] with r hr
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
    rw [hr, mul_assoc]
  have key := coeff_eq_of_eventually_eval hg hev
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_mul_C, Polynomial.coeff_map,
    ← Polynomial.coeff_zero_eq_eval_zero] at key
  simp only [map_sum, map_smulₛₗ, smul_eq_mul, map_mul]
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum, key, ← mul_assoc, ← map_mul, IsUnit.val_inv_mul, map_one, one_mul]

end SectionConjecture.LogBound.PlaneAnchor
