import SectionConjecture.Masser.S4.Uniformization
import SectionConjecture.Masser.S0.Embedded

/-!
# S4. Theta functions modulo periods

For a uniformization `U` of `E` and a form `p` of degree `ν`, the normalized value
`‖p(θ(z))‖ / ‖θ(z)‖ ^ ν` is invariant under the periods `ker exp` (by `U.coords`, `θ(z + ω)`
is a nonzero multiple of `θ(z)`), bounded by the `ℓ¹`-norm of `p`, and its values are all
attained on the ball `‖z‖ ≤ r` given by `U.cocompact`. A form vanishing at every `θ(z)`
vanishes on `E`.
-/

open scoped SectionConjecture.Masser.PS SectionConjecture.Masser.Hilbert

open MvPolynomial

namespace SectionConjecture.Masser

noncomputable section

namespace Uniformization

variable {σ : Type} [Fintype σ] {E : ProjGroup σ} (U : Uniformization E)

theorem exists_theta_add_eq_smul (z ω : Fin U.g → ℂ) (hω : ω ∈ U.exp.ker) :
    ∃ a : ℂˣ, U.θ (z + ω) = a • U.θ z := by
  have h : PS.mk (U.θ (z + ω)) (U.ne_zero _) = PS.mk (U.θ z) (U.ne_zero z) := by
    rw [U.coords, U.coords, map_add, AddMonoidHom.mem_ker.mp hω, add_zero]
  obtain ⟨a, ha⟩ := (PS.mk_eq_mk_iff _ _).mp h
  exact ⟨a, ha.symm⟩

/-- The normalized value `‖p(θ(z))‖ / ‖θ(z)‖ ^ ν`. -/
def ratio (p : MvPolynomial σ ℂ) (ν : ℕ) (z : Fin U.g → ℂ) : ℝ :=
  ‖eval (U.θ z) p‖ / ‖U.θ z‖ ^ ν

theorem norm_theta_pos (z : Fin U.g → ℂ) : 0 < ‖U.θ z‖ :=
  norm_pos_iff.mpr (U.ne_zero z)

theorem ratio_nonneg (p : MvPolynomial σ ℂ) (ν : ℕ) (z : Fin U.g → ℂ) : 0 ≤ U.ratio p ν z :=
  div_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg _) _)

theorem ratio_add_period {p : MvPolynomial σ ℂ} {ν : ℕ} (hp : p.IsHomogeneous ν)
    (z ω : Fin U.g → ℂ) (hω : ω ∈ U.exp.ker) : U.ratio p ν (z + ω) = U.ratio p ν z := by
  obtain ⟨a, ha⟩ := U.exists_theta_add_eq_smul z ω hω
  have ha0 : ‖(a : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr a.ne_zero
  have hθ := (U.norm_theta_pos z).ne'
  rw [ratio, ratio, ha, Units.smul_def, eval_smul_of_isHomogeneous hp, norm_mul, norm_pow,
    norm_smul, mul_pow]
  field_simp

theorem norm_eval_le {p : MvPolynomial σ ℂ} {ν : ℕ} (hp : p.IsHomogeneous ν) (v : σ → ℂ) :
    ‖eval v p‖ ≤ (∑ d ∈ p.support, ‖p.coeff d‖) * ‖v‖ ^ ν := by
  rw [eval_eq', Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd => ?_)
  rw [norm_mul, norm_prod]
  gcongr
  have hdeg : ∑ i, d i = ν := by
    have := hp (mem_support_iff.mp hd)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at this
    simpa using this
  calc ∏ i, ‖v i ^ d i‖ ≤ ∏ i, ‖v‖ ^ d i := by
        gcongr with i
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v i) _
    _ = ‖v‖ ^ ν := by rw [Finset.prod_pow_eq_pow_sum, hdeg]

theorem ratio_le {p : MvPolynomial σ ℂ} {ν : ℕ} (hp : p.IsHomogeneous ν) (z : Fin U.g → ℂ) :
    U.ratio p ν z ≤ ∑ d ∈ p.support, ‖p.coeff d‖ := by
  rw [ratio, div_le_iff₀ (pow_pos (U.norm_theta_pos z) _)]
  exact norm_eval_le hp _

/-- The values of the normalized value are attained on a fixed ball. -/
theorem exists_ratio_eq :
    ∃ r : ℝ, 1 ≤ r ∧ ∀ {p : MvPolynomial σ ℂ} {ν : ℕ}, p.IsHomogeneous ν →
      ∀ z, ∃ z', ‖z'‖ ≤ r ∧ U.ratio p ν z = U.ratio p ν z' := by
  obtain ⟨c, hc⟩ := U.cocompact
  refine ⟨max c 1, le_max_right _ _, fun hp z => ?_⟩
  obtain ⟨ω, hω, hz⟩ := hc z
  refine ⟨z - ω, hz.trans (le_max_left _ _), ?_⟩
  have := U.ratio_add_period hp (z - ω) ω hω
  rw [sub_add_cancel] at this
  linarith

theorem eval_theta_eq_zero_of_ratio {p : MvPolynomial σ ℂ} {ν : ℕ} (z : Fin U.g → ℂ)
    (h : U.ratio p ν z = 0) : eval (U.θ z) p = 0 := by
  rw [ratio, div_eq_zero_iff] at h
  rcases h with h | h
  · exact norm_eq_zero.mp h
  · exact absurd h (pow_ne_zero _ (U.norm_theta_pos z).ne')

/-- A form vanishing at every `θ(z)` vanishes on `E`. -/
theorem mem_vanishing_of_eval_theta {ν : ℕ} (p : homogeneousSubmodule σ ℂ ν)
    (h : ∀ z, eval (U.θ z) (p : MvPolynomial σ ℂ) = 0) :
    p ∈ PS.vanishing (Set.range E.ι) ν := by
  have hp := (mem_homogeneousSubmodule _ _).mp p.2
  simp only [PS.vanishing, Submodule.mem_iInf, LinearMap.mem_ker, PS.evalLin,
    LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype, AlgHom.toLinearMap_apply]
  rintro _ ⟨x, rfl⟩
  obtain ⟨z, rfl⟩ := U.surjective x
  change eval _ _ = 0
  rw [PS.eval_rep_eq_zero_iff hp (U.coords z)]
  exact h z

end Uniformization

end

end SectionConjecture.Masser
