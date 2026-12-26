import Mathlib.RingTheory.MvPowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Order
import SectionConjecture.LogBound.JointPlan.Centres.Jets

/-!
# Truncating the logarithm on the formal arc

Trperiod 950–969 (`eq:graphlog`) and trrank 9–38. Evaluating a total-degree
truncation along a formal arc through the centre gives the time jet of the
whole substituted series.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.JointPlan.Centres

/-- The order `< n + 1` time jet of the formal substitution in `eq:graphlog`
can be computed by evaluating the total-degree `< n + 1` truncation. -/
theorem project_aeval_truncTotal {σ : Type} [Finite σ] (n : ℕ)
    (f : σ → PowerSeries ℂ) (hf : ∀ i, PowerSeries.constantCoeff (f i) = 0)
    (p : MvPowerSeries σ ℂ) :
    TimeJet.project n (MvPolynomial.aeval f (p.truncTotal (n + 1))) =
      TimeJet.project n (MvPowerSeries.subst f p) := by
  let q : MvPowerSeries σ ℂ := ↑(p.truncTotal (n + 1))
  have ha : MvPowerSeries.HasSubst f := MvPowerSeries.hasSubst_of_constantCoeff_zero hf
  have htail : ((n + 1 : ℕ) : ℕ∞) ≤ (q - p).order := by
    apply MvPowerSeries.nat_le_order
    intro d hd
    change MvPowerSeries.coeff d ((↑(p.truncTotal (n + 1)) : MvPowerSeries σ ℂ) - p) = 0
    rw [map_sub, MvPolynomial.coeff_coe, MvPowerSeries.coeff_truncTotal p hd, sub_self]
  have hvars : (1 : ℕ∞) ≤ ⨅ i, MvPowerSeries.order (f i) := by
    refine le_iInf fun i => ?_
    rw [← PowerSeries.order_eq_order]
    simpa only [Nat.cast_one] using (PowerSeries.nat_le_order (f i) 1 fun k hk => by
      rw [Nat.lt_one_iff.mp hk, PowerSeries.coeff_zero_eq_constantCoeff_apply]
      exact hf i)
  have horder : ((n + 1 : ℕ) : ℕ∞) ≤ (MvPowerSeries.subst f (q - p)).order := calc
    ((n + 1 : ℕ) : ℕ∞) = 1 * ((n + 1 : ℕ) : ℕ∞) := (one_mul _).symm
    _ ≤ (⨅ i, MvPowerSeries.order (f i)) * (q - p).order := mul_le_mul' hvars htail
    _ ≤ _ := MvPowerSeries.le_order_subst ha (q - p)
  have hdiv : (PowerSeries.X : PowerSeries ℂ) ^ (n + 1) ∣ MvPowerSeries.subst f (q - p) := by
    apply PowerSeries.X_pow_dvd_iff.mpr
    intro k hk
    apply PowerSeries.coeff_of_lt_order k
    rw [PowerSeries.order_eq_order]
    exact (ENat.natCast_lt_natCast.mpr hk).trans_le horder
  have hz : TimeJet.project n (MvPowerSeries.subst f (q - p)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hdiv)
  rw [MvPowerSeries.subst_sub ha, map_sub, sub_eq_zero] at hz
  simpa only [q, MvPowerSeries.subst_coe] using hz

end SectionConjecture.LogBound.JointPlan.Centres
