import OAI.AlgebraicGeometry.ZilberPink.Coefficients.ModerateGrowth
import Mathlib.Analysis.Polynomial.CauchyBound

/-!
# Power bounds for roots and for reciprocal factors

This file proves the quantitative polynomial step of the comb argument (step C2.5 of the plan on
issue #2721, §3 of the comb argument; issue #3022), for families of complex numbers indexed by a
type `T` with a growth function `g`:

* `root_bound`: if the coefficients of a family of polynomials of fixed degree, and the reciprocal
  of the leading coefficient, are bounded by powers of `g.base`, then so is every choice of roots;
* `inverse_factors`: if the factors of a finite product, and the reciprocal of the product, are
  bounded by powers of `g.base`, then one power bounds all the reciprocal factors.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor
open OAI.AlgebraicGeometry.ZilberPink.Coefficients

/-- Cauchy's bound with the supremum of the coefficients replaced by their sum: a root of a nonzero
polynomial `P` of degree `n` has norm at most `(∑ i ≤ n, ‖Pᵢ‖) * ‖Pₙ⁻¹‖ + 1`. -/
private theorem RootBound.norm_le_of_isRoot {P : Polynomial ℂ} (hP : P ≠ 0) {n : ℕ}
    (hd : P.natDegree = n) {z : ℂ} (hz : P.IsRoot z) :
    ‖z‖ ≤ (∑ i ∈ Finset.range (n + 1), ‖P.coeff i‖) * ‖P.leadingCoeff⁻¹‖ + 1 := by
  have h : ‖z‖₊ ≤ (∑ i ∈ Finset.range (n + 1), ‖P.coeff i‖₊) * ‖P.leadingCoeff⁻¹‖₊ + 1 := by
    refine (hz.norm_lt_cauchyBound hP).le.trans ?_
    rw [Polynomial.cauchyBound, nnnorm_inv, ← div_eq_mul_inv]
    gcongr
    refine Finset.sup_le fun i hi => ?_
    refine Finset.single_le_sum (f := fun i => ‖P.coeff i‖₊) (fun _ _ => zero_le) ?_
    rw [Finset.mem_range] at hi ⊢
    omega
  simpa only [← NNReal.coe_le_coe, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_sum, NNReal.coe_one,
    coe_nnnorm] using h

variable {T : Type} (g : Growth T)

/-- The list of coefficient bounds and a bound for the reciprocal leading
coefficient control any chosen root. The root need not vary continuously.

The proof bounds the root by Cauchy's bound and uses that power bounds are stable under finite
sums and products. -/
theorem root_bound (n : ℕ) (P : T → Polynomial ℂ)
    (hd : ∀ t, (P t).natDegree = n)
    (hl : ∀ t, (P t).leadingCoeff ≠ 0)
    (hc : ∀ i ≤ n, g.Bound (fun t => (P t).coeff i))
    (hi : g.Bound (fun t => (P t).leadingCoeff⁻¹))
    (z : T → ℂ) (hz : ∀ t, (P t).IsRoot (z t)) :
    g.Bound z := by
  have hs : g.Bound fun t => ∑ i ∈ Finset.range (n + 1), ‖(P t).coeff i‖ :=
    Growth.sum fun i hi => by
      obtain ⟨k, hk⟩ := hc i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
      exact ⟨k, fun t => (norm_norm _).trans_le (hk t)⟩
  have hi' : g.Bound fun t => ‖(P t).leadingCoeff⁻¹‖ := by
    obtain ⟨k, hk⟩ := hi
    exact ⟨k, fun t => (norm_norm _).trans_le (hk t)⟩
  obtain ⟨k, hk⟩ := (hs.mul hi').add (Growth.const (1 : ℝ))
  exact ⟨k, fun t => (RootBound.norm_le_of_isRoot
    (Polynomial.leadingCoeff_ne_zero.mp (hl t)) (hd t) (hz t)).trans
      ((Real.le_norm_self _).trans (hk t))⟩

/-- Apply to the discriminant product and to the product of the derivatives
in a fibre. The same exponent controls every inverse factor.

The proof writes the inverse of the `i`-th factor as the inverse of the whole product times the
product of the other factors, and takes the largest of the finitely many exponents. -/
theorem inverse_factors {I : Type} [Fintype I] (f : I → T → ℂ)
    (hb : ∀ i, g.Bound (f i))
    (hn : ∀ t, (∏ i, f i t) ≠ 0)
    (hi : g.Bound (fun t => (∏ i, f i t)⁻¹)) :
    ∃ e : ℕ, ∀ t i, ‖(f i t)⁻¹‖ ≤ g.base t ^ e := by
  classical
  have key : ∀ i, g.Bound fun t => (f i t)⁻¹ := fun i =>
    (hi.mul (Growth.prod (s := Finset.univ.erase i) fun j _ => hb j)).congr fun t => by
      have h := Finset.mul_prod_erase Finset.univ (fun j => f j t) (Finset.mem_univ i)
      have hne := hn t
      rw [← h] at hne ⊢
      rw [mul_inv, mul_assoc, inv_mul_cancel₀ (right_ne_zero_of_mul hne), mul_one]
  choose e he using key
  exact ⟨Finset.univ.sup e, fun t i => (he i t).trans
    (pow_le_pow_right₀ (g.one t) (Finset.le_sup (Finset.mem_univ i)))⟩

end SectionConjecture.LogBound.PlaneAnchor
