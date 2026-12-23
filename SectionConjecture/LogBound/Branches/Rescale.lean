import SectionConjecture.LogBound.Branches.Approximation

/-!
# Restricting the local branch to the arithmetic coordinates

Proposition 12.1. Undo the fixed power of p in the approximating
tuple and drop the auxiliary coordinate. The resulting exponential
estimate holds over any algebraic coefficient extension at once.
-/

open Filter
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds

namespace SectionConjecture.LogBound

noncomputable section

namespace Branches

variable {E K ι κ : Type} [Field E] [NormedField K] [Algebra E K]

/-- Keep the parameters, then restrict to a rescaled subtuple. -/
theorem rescale {a z : ι → K} {w : Option κ → K} {v : κ → K} {r : ℝ}
    (c : E) (hv : ∀ i, v i = algebraMap E K c * w (some i))
    (u : Algebra.adjoin E (Set.range a ∪ Set.range w) →ₐ[E] K)
    (hu : ∀ i h, u ⟨a i,h⟩ = z i) (hd : ∀ i h, ‖u ⟨w i,h⟩ - w i‖ ≤ r) :
    ∃ f : Algebra.adjoin E (Set.range a ∪ Set.range v) →ₐ[E] K,
      (∀ i h, f ⟨a i,h⟩ = z i) ∧
        ∀ j h, ‖f ⟨v j,h⟩ - v j‖ ≤ ‖algebraMap E K c‖ * r := by
  let V := Algebra.adjoin E (Set.range a ∪ Set.range w)
  have hw (j) : w j ∈ V := Algebra.subset_adjoin (Or.inr (Set.mem_range_self j))
  have le : Algebra.adjoin E (Set.range a ∪ Set.range v) ≤ V := by
    apply Algebra.adjoin_le
    rintro y (ha | ⟨i,rfl⟩)
    · exact Algebra.subset_adjoin (Or.inl ha)
    · rw [hv]
      exact V.mul_mem (V.algebraMap_mem c) (hw _)
  refine ⟨u.comp (Subalgebra.inclusion le), fun i h => hu i (le h), ?_⟩
  intro j h
  have eq : Subalgebra.inclusion le ⟨v j,h⟩ =
      algebraMap E V c * ⟨w (some j), hw _⟩ := Subtype.ext (hv j)
  rw [AlgHom.comp_apply, eq, map_mul, u.commutes, hv, ← mul_sub, norm_mul]
  exact mul_le_mul_of_nonneg_left (hd _ _) (norm_nonneg _)

end Branches

namespace Approximation.Centres

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] {x : ι → ℂ_[p]} (s : Centres x)

/-- The point of the unmarked ring chosen over any prescribed
parameter value in the approximation disk. -/
theorem unmarked :
    ∀ᶠ n in atTop, ∀ (E : Type) [Field E] [CharZero E] [Algebra.IsAlgebraic ℚ E]
      [Algebra E ℂ_[p]], ∀ z ∈ omega s.base (s.scale n),
      ∃ u : Algebra.adjoin E (Set.range s.base ∪ Set.range (s.point n)) →ₐ[E] ℂ_[p],
        (∀ i h, u ⟨s.base i, h⟩ = z i) ∧
          ∀ j h, ‖u ⟨s.point n j, h⟩ - s.point n j‖ ≤ Real.exp (-(s.scale n : ℝ) / 4) := by
  have hg := (tendsto_natCast_atTop_atTop (R := ℝ)).comp s.scales
  have he := Real.tendsto_exp_atTop.comp (hg.atTop_div_const (by norm_num : (0 : ℝ) < 4))
  filter_upwards [s.normalized, he.eventually (eventually_ge_atTop ‖((p : ℂ_[p]) ^ s.b)⁻¹‖)]
    with n hb he
  intro E _ _ _ _ z hz
  obtain ⟨u,hu,hd⟩ := hb E z hz
  let c : E := ((p : E) ^ s.b)⁻¹
  have hc : algebraMap E ℂ_[p] c = ((p : ℂ_[p]) ^ s.b)⁻¹ := by
    simp [c]
  have hv (i) : s.point n i = algebraMap E ℂ_[p] c * s.family.w n (some i) := by
    rw [hc, point, recover, div_eq_mul_inv, mul_comm]
  obtain ⟨f,hf,h⟩ := Branches.rescale c hv u hu hd
  refine ⟨f,hf,fun j hj => (h j hj).trans ?_⟩
  rw [hc]
  change _ ≤ Real.exp ((s.scale n : ℝ) / 4) at he
  refine (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, show (s.scale n : ℝ) / 4 + -(s.scale n : ℝ) / 2 =
    -(s.scale n : ℝ) / 4 by ring]

end Approximation.Centres

end
end SectionConjecture.LogBound
