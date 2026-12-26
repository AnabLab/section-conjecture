import SectionConjecture.LogBound.LocalSeries.DiskGerm
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.RingTheory.MvPowerSeries.Derivative

/-!
# Convergence from the partial derivatives

Trperiod 779–855. At the given prime, the inverse of a positive
integer has norm at most its ordinary size. Halving the radius
absorbs the cost of recovering each coefficient of a primitive.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LocalSeries

open Filter Topology MvPowerSeries

variable {k K J : Type} [Field k] [NormedField K] [IsUltrametricDist K]
  {ψ : k →+* K}

theorem uniform {I : Type} [Finite I] {u : I → MvPowerSeries J k}
    (hu : ∀ i, u i ∈ convergent ψ J) :
    ∃ r : ℝ, 0 < r ∧ ∃ B : ℝ, 0 ≤ B ∧ ∀ i, OnDisk ψ r B (u i) := by
  have h : ∀ᶠ p in (𝓝[>] (0 : ℝ)) ×ˢ (atTop : Filter ℝ), ∀ i, OnDisk ψ p.1 p.2 (u i) := by
    refine eventually_all.mpr fun i => ?_
    obtain ⟨r, hr, B, hb⟩ := hu i
    have he : ∀ᶠ t in 𝓝[>] (0 : ℝ), OnDisk ψ t B (u i) := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ge_mem_nhds hr)]
        with t ht htr
      exact hb.mono (le_of_lt ht) htr
    exact (he.prod_mk (eventually_ge_atTop B)).mono fun _ ht => ht.1.enlarge ht.2
  obtain ⟨⟨r, B⟩, ⟨hr, hB⟩, he⟩ := ((eventually_mem_nhdsWithin.prod_mk
    (eventually_ge_atTop 0)).and h).exists
  exact ⟨r, hr, B, hB, he⟩

variable {p : ℕ} [Fact p.Prime]

theorem integer_loss {n : ℕ} (hn : 0 < n) : ‖(n : ℂ_[p])‖⁻¹ ≤ n := by
  rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap',
    Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.mpr hn.ne'), Padic.valuation_natCast,
    zpow_neg, zpow_natCast, inv_inv]
  exact_mod_cast Nat.le_of_dvd hn (pow_padicValNat_dvd (p := p))

theorem primitive [Finite J] {φ : k →+* ℂ_[p]} {f : MvPowerSeries J k}
    (h : ∀ i, pderiv i f ∈ convergent φ J) : f ∈ convergent φ J := by
  obtain ⟨r, hr, B, hB, hb⟩ := uniform h
  refine ⟨r / 2, half_pos hr, max ‖φ (constantCoeff f)‖ (B * r), fun d => ?_⟩
  by_cases hd : d = 0
  · rw [hd, map_zero, pow_zero, mul_one, coeff_zero_eq_constantCoeff_apply]
    exact le_max_left ..
  obtain ⟨i, hi⟩ := DFunLike.ne_iff.mp hd
  have hi' : 1 ≤ d i := Nat.pos_of_ne_zero hi
  let a := d - Finsupp.single i 1
  have ha : a + Finsupp.single i 1 = d := tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hi')
  have he := hb i a
  rw [coeff_pderiv, ha, Finsupp.tsub_apply, Finsupp.single_eq_same, Nat.cast_sub hi',
    Nat.cast_one, sub_add_cancel, map_mul, map_natCast, norm_mul] at he
  have hd' : d.degree = a.degree + 1 := by
    simpa only [map_add, Finsupp.degree_single] using (congrArg Finsupp.degree ha).symm
  have hn : ‖(d i : ℂ_[p])‖ ≠ 0 := norm_ne_zero_iff.mpr (Nat.cast_ne_zero.mpr hi)
  have hc : ‖(d i : ℂ_[p])‖⁻¹ ≤ (2 : ℝ) ^ d.degree := by
    refine (integer_loss hi').trans ?_
    exact_mod_cast (Finsupp.le_degree i d).trans (Nat.lt_two_pow_self (n := d.degree)).le
  refine le_max_of_le_right ?_
  rw [div_pow, ← mul_div_assoc, div_eq_mul_inv]
  have hle := inv_anti₀ (by positivity : (0 : ℝ) < ‖(d i : ℂ_[p])‖⁻¹) hc
  rw [inv_inv] at hle
  refine (mul_le_mul_of_nonneg_left hle (by positivity)).trans ?_
  rw [hd', pow_succ, show ∀ a b c d : ℝ, a * (b * c) * d = (a * d * b) * c by intros; ring]
  exact mul_le_mul_of_nonneg_right he hr.le

end SectionConjecture.LogBound.LocalSeries
