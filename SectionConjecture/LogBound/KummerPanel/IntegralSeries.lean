import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.Polynomial.ScaleRoots
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic

/-!
# Extending a Laurent-valued frame across the puncture

For the normalized root charts of trmark 190–211 we need a coefficient
ring that can include all components of a finite étale fibre. Over any
reduced ring an integral Laurent series has no pole. Reducing a scaled
monic equation at the origin shows that its numerator has zero constant
term whenever there is a power of X left in the denominator.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.KummerPanel

open PowerSeries LaurentSeries

variable {R : Type} [CommRing R] [IsReduced R]

private theorem numerator {a : R⟦X⟧} {z : R⸨X⸩} (hz : IsIntegral R⟦X⟧ z)
    (ha : algebraMap R⟦X⟧ R⸨X⸩ a = algebraMap R⟦X⟧ R⸨X⸩ X * z) :
    X ∣ a := by
  rw [X_dvd_iff]
  nontriviality R
  obtain ⟨p, hm, hp⟩ := hz
  have h := Polynomial.scaleRoots_eval₂_eq_zero (s := X) _ hp
  rw [← ha, Polynomial.eval₂_at_apply, ← map_zero (algebraMap R⟦X⟧ R⸨X⸩),
    coe_algebraMap, HahnSeries.ofPowerSeries_injective.eq_iff] at h
  have h' := congrArg constantCoeff h
  rw [← Polynomial.eval₂_at_apply, Polynomial.eval₂_eq_eval_map,
    Polynomial.map_scaleRoots _ _ _ (by rw [hm.leadingCoeff, map_one]; exact one_ne_zero),
    constantCoeff_X, Polynomial.scaleRoots_zero, (hm.map _).leadingCoeff,
    one_smul, Polynomial.eval_pow, Polynomial.eval_X, map_zero] at h'
  exact IsNilpotent.eq_zero ⟨_, h'⟩

/-- Over a reduced ring of coefficients, integral Laurent series are
power series, also when the ring is disconnected. -/
theorem integral_series {z : R⸨X⸩} (hz : IsIntegral R⟦X⟧ z) :
    ∃ a : R⟦X⟧, algebraMap R⟦X⟧ R⸨X⸩ a = z := by
  let f := algebraMap R⟦X⟧ R⸨X⸩
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj (X : R⟦X⟧) z
  change z * f X ^ n = f a at ha
  induction n generalizing a with
  | zero => exact ⟨a, by simpa [f] using ha.symm⟩
  | succ n ih =>
    have hint : IsIntegral R⟦X⟧ (z * f X ^ n) := hz.mul (isIntegral_algebraMap.pow n)
    rw [pow_succ', mul_left_comm] at ha
    obtain ⟨b, rfl⟩ := numerator hint ha.symm
    rw [map_mul] at ha
    exact ih b ((IsLocalization.Away.algebraMap_isUnit (X : R⟦X⟧) (S := R⸨X⸩)).mul_left_cancel ha)

end SectionConjecture.LogBound.KummerPanel
