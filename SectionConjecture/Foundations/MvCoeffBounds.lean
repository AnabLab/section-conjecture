import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.RingTheory.MvPowerSeries.Substitution

/-!
# Coefficient bounds for substitution into multivariate power series

For the proof of `eq:multival` in Lemma 2.2 (`intnorms.tex`, lines 134–140): if a tuple `Δ`
without constant term has coefficients of norm at most `ρ < 1` in `ℂ_p`, and `ℓ = ∑ c_J X^J`
has `v_p(c_J) ≥ -v_p(|J|)`, then the coefficients of `ℓ(Δ)` are bounded by a constant that
depends only on `p` and `ρ`, as `inf_{j ≥ 1} (j/e - v_p(j)) > -∞` for `ρ = p^(-1/e)`.

* `MvPowerSeries.norm_coeff_mul_le`, `MvPowerSeries.norm_coeff_prod_le`,
  `MvPowerSeries.norm_coeff_finsuppProd_le`: over an ultrametric ring, bounds for the
  coefficients multiply.
* `SectionConjecture.CpExt.exists_pow_le_mul_norm_natCast`: for `0 ≤ ρ < 1` there is `B` with
  `ρ^j ≤ B ‖j‖` in `ℂ_p` for every `j ≥ 1`.
* `SectionConjecture.CpExt.norm_coeff_subst_le`: the bound for the coefficients of `ℓ(Δ)`.
-/

noncomputable section

namespace MvPowerSeries

section Ultrametric

variable {σ R : Type*} [NormedCommRing R] [NormOneClass R] [IsUltrametricDist R]

omit [NormOneClass R] in
/-- Over an ultrametric ring, if the coefficients of `f` and `g` have norms at most `a` and `b`,
then those of `f g` have norms at most `a b`. -/
theorem norm_coeff_mul_le {f g : MvPowerSeries σ R} {a b : ℝ} (hf : ∀ J, ‖coeff J f‖ ≤ a)
    (hg : ∀ J, ‖coeff J g‖ ≤ b) (J : σ →₀ ℕ) : ‖coeff J (f * g)‖ ≤ a * b := by
  classical
  have ha : 0 ≤ a := (norm_nonneg _).trans (hf 0)
  rw [coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (mul_nonneg ha ((norm_nonneg _).trans (hg 0))) fun x _ => ?_
  exact (norm_mul_le _ _).trans (mul_le_mul (hf _) (hg _) (norm_nonneg _) ha)

/-- Over an ultrametric ring, if the coefficients of each `f i` have norm at most `a i`, then
those of `∏ i ∈ s, f i` have norm at most `∏ i ∈ s, a i`. -/
theorem norm_coeff_prod_le {ι : Type*} (s : Finset ι) {f : ι → MvPowerSeries σ R} {a : ι → ℝ}
    (hf : ∀ i ∈ s, ∀ J, ‖coeff J (f i)‖ ≤ a i) (J : σ →₀ ℕ) :
    ‖coeff J (∏ i ∈ s, f i)‖ ≤ ∏ i ∈ s, a i := by
  classical
  induction s using Finset.induction_on generalizing J with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty, coeff_one]
    split_ifs <;> simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact norm_coeff_mul_le (hf i (Finset.mem_insert_self i s))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj)) J

/-- Over an ultrametric ring, if the coefficients of every `Δ i` have norm at most `ρ`, then
those of `Δ^d = ∏ Δ_i^(d_i)` have norm at most `ρ^|d|`. -/
theorem norm_coeff_finsuppProd_le {τ : Type*} {Δ : τ → MvPowerSeries σ R} {ρ : ℝ}
    (hΔ : ∀ i J, ‖coeff J (Δ i)‖ ≤ ρ) (d : τ →₀ ℕ) (J : σ →₀ ℕ) :
    ‖coeff J (d.prod fun i n => Δ i ^ n)‖ ≤ ρ ^ d.degree := by
  classical
  rw [Finsupp.prod, Finsupp.degree_apply, ← Finset.prod_pow_eq_pow_sum]
  refine norm_coeff_prod_le _ (fun i _ J => ?_) J
  induction d i generalizing J with
  | zero =>
    rw [pow_zero, pow_zero, coeff_one]
    split_ifs <;> simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact norm_coeff_mul_le ih (hΔ i) J

end Ultrametric

end MvPowerSeries

namespace SectionConjecture.CpExt

open MvPowerSeries

variable (p : ℕ) [Fact p.Prime]

/-- `‖j‖ ≥ 1/j` in `ℂ_p`: `p^(v_p(j))` divides `j`. -/
theorem one_le_mul_norm_natCast {j : ℕ} (hj : j ≠ 0) : 1 ≤ (j : ℝ) * ‖(j : ℂ_[p])‖ := by
  have h₁ := PadicComplex.norm_extends' p (j : ℚ_[p])
  simp only [map_natCast, PadicComplex.coe_natCast] at h₁
  rw [h₁, Padic.norm_eq_zpow_neg_valuation (by exact_mod_cast hj), Padic.valuation_natCast,
    zpow_neg, zpow_natCast, ← div_eq_mul_inv,
    one_le_div (pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) _)]
  exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hj) pow_padicValNat_dvd

/-- For `0 ≤ ρ < 1` there is `B > 0` with `ρ^j ≤ B ‖j‖` in `ℂ_p` for every `j ≥ 1`, since
`ρ^j / ‖j‖ ≤ j ρ^j` tends to `0`. For `ρ = p^(-1/e)` this is
`inf_{j ≥ 1} (j/e - v_p(j)) > -∞` (`intnorms.tex`, lines 134–140). -/
theorem exists_pow_le_mul_norm_natCast {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ j : ℕ, j ≠ 0 → ρ ^ j ≤ B * ‖(j : ℂ_[p])‖ := by
  obtain ⟨B, hB⟩ := (tendsto_self_mul_const_pow_of_lt_one hρ₀ hρ₁).bddAbove_range
  refine ⟨max B 1, by positivity, fun j hj => ?_⟩
  have h₁ := one_le_mul_norm_natCast p hj
  have h₂ : (j : ℝ) * ρ ^ j ≤ max B 1 := (hB ⟨j, rfl⟩).trans (le_max_left _ _)
  calc ρ ^ j ≤ ρ ^ j * ((j : ℝ) * ‖(j : ℂ_[p])‖) := le_mul_of_one_le_right (by positivity) h₁
    _ = ((j : ℝ) * ρ ^ j) * ‖(j : ℂ_[p])‖ := by ring
    _ ≤ max B 1 * ‖(j : ℂ_[p])‖ := by gcongr

/-- **The logarithm of a small tuple** (`intnorms.tex`, lines 134–140). Let `f = ∑ c_J X^J` be a
power series over `ℂ_p` in `g` variables without constant term and with `‖|J| c_J‖ ≤ 1`, and let
`Δ` be a `g`-tuple of power series without constant term whose coefficients have norm at most
`ρ`. If `ρ^j ≤ B ‖j‖` for every `j ≥ 1`, then every coefficient of `f(Δ)` has norm at most `B`:
it is a finite sum of terms `c_J [X^I] Δ^J`, of norm at most `ρ^|J| / ‖|J|‖ ≤ B`. -/
theorem norm_coeff_subst_le {g : ℕ} {τ : Type*} (f : MvPowerSeries (Fin g) ℂ_[p])
    (hf₀ : constantCoeff f = 0) (hf : ∀ J : Fin g →₀ ℕ, ‖(J.degree : ℂ_[p]) * coeff J f‖ ≤ 1)
    {Δ : Fin g → MvPowerSeries τ ℂ_[p]} (hΔ₀ : ∀ i, constantCoeff (Δ i) = 0) {ρ B : ℝ}
    (hΔ : ∀ i J, ‖coeff J (Δ i)‖ ≤ ρ) (hB₀ : 0 ≤ B)
    (hB : ∀ j : ℕ, j ≠ 0 → ρ ^ j ≤ B * ‖(j : ℂ_[p])‖) (I : τ →₀ ℕ) :
    ‖coeff I (subst Δ f)‖ ≤ B := by
  have ha : HasSubst Δ := hasSubst_of_constantCoeff_zero hΔ₀
  rw [coeff_subst ha, finsum_eq_sum _ (coeff_subst_finite ha f I)]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hB₀ fun d _ => ?_
  rw [smul_eq_mul, norm_mul]
  rcases eq_or_ne d 0 with rfl | hd
  · rw [coeff_zero_eq_constantCoeff_apply, hf₀, norm_zero, zero_mul]
    exact hB₀
  have hdeg : d.degree ≠ 0 := by rwa [Ne, Finsupp.degree_eq_zero_iff]
  calc ‖coeff d f‖ * ‖coeff I (d.prod fun s e => Δ s ^ e)‖
      ≤ ‖coeff d f‖ * ρ ^ d.degree := by
        gcongr
        exact norm_coeff_finsuppProd_le hΔ d I
    _ ≤ ‖coeff d f‖ * (B * ‖(d.degree : ℂ_[p])‖) := by
        gcongr
        exact hB _ hdeg
    _ = B * ‖(d.degree : ℂ_[p]) * coeff d f‖ := by rw [norm_mul]; ring
    _ ≤ B * 1 := by gcongr; exact hf d
    _ = B := mul_one B

end SectionConjecture.CpExt
