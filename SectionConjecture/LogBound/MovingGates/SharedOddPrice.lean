import SectionConjecture.LogBound.MovingGates.LocalPrice
import SectionConjecture.LogBound.MovingGates.TimeSlope
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights.Palette

/-!
# A common denominator for several marking systems

The frame fee uses the order of the individual group. The root in
trmark 189–209 can use a larger common multiple of the orders. Only
its odd part matters at odd places. The fixed integer C can be the
product of the bottom group orders, even when the levels vary.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.MovingGates.LocalPrice

open OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds VolumeComparison Puiseux Arith
open MarkedCharts

variable {S : Bottom} {p : Nat.Primes} {v : Emb qbar}

private theorem two_unit (hp : p.val ≠ 2) (hv : v.base = some p) : v.abv 2 = 1 := by
  have hdiv : ¬p.val ∣ 2 := fun h =>
    hp ((Nat.prime_dvd_prime_iff_eq p.property Nat.prime_two).mp h)
  simpa only [Nat.cast_ofNat, Nat.factorization_eq_zero_of_not_dvd hdiv, pow_zero, inv_one]
    using Radial.abv_nat hv Nat.zero_lt_two

/-- The group fee is independent of the choice of root order. -/
theorem frame_fee_odd (M : MarkedChart S) (hp : p.val ≠ 2) (hv : v.base = some p) :
    fee v ((Nat.card M.G : qbar)⁻¹) = fee v ((Nat.card S.G₀ : qbar)⁻¹) := by
  have hn : v.base ≠ none := by simp [hv]
  simpa only [MarkedChart.mixedRate, one_mul, add_right_inj] using
    M.mixedRate_odd 1 ∅ hn (two_unit hp hv)

/-- A varying root order with fixed odd part up to divisibility. -/
theorem wild_odd_of_dvd {e C : ℕ} (hC : 0 < C) (he : ∃ a : ℕ, e ∣ C * 2 ^ a)
    (hp : p.val ≠ 2) (hv : v.base = some p) :
    wild v.base e ≤ fee v ((C : qbar)⁻¹) := by
  obtain ⟨a, ha⟩ := he
  have hn : v.base ≠ none := by simp [hv]
  refine (CompositeHeights.wild_dvd (by positivity) ha v.base).trans_eq ?_
  have h2 : ‖(2 : completedAt v.base)‖ = 1 := by
    simpa only [← Emb.norm_cHom, map_ofNat] using two_unit hp hv
  rw [← levy, levy_fin hC hn, ← Emb.norm_cHom, map_natCast,
    wild, ite_eq_right hn, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, norm_mul, norm_pow,
    h2, one_pow, mul_one]

end SectionConjecture.LogBound.MovingGates.LocalPrice
