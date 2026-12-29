import SectionConjecture.LogBound.RegularForms.Scaled

/-!
# Descent of the logarithmic primitives

Trperiod 779–815. The constant term is zero. For every other
coefficient, one of the partial derivatives determines it over
the chosen field, without enlarging that field.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.RegularForms

open InverseChart MvPowerSeries

variable {k J : Type} [Field k] [CharZero k] {F : IntermediateField ℚ k}
  {y : MvPowerSeries J k}

theorem coeff_mem (h₀ : constantCoeff y = 0)
    (h : ∀ j d, coeff d (pderiv j y) ∈ integers F) (d : J →₀ ℕ) :
    coeff d y ∈ F := by
  by_cases hd : d = 0
  · rw [hd, coeff_zero_eq_constantCoeff_apply, h₀]
    exact zero_mem _
  obtain ⟨i, hi⟩ := DFunLike.ne_iff.mp hd
  have hi' : 1 ≤ d i := Nat.pos_of_ne_zero hi
  let a := d - Finsupp.single i 1
  have ha : a + Finsupp.single i 1 = d := tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hi')
  have he := (mem_integers.mp (h i a)).1
  rw [coeff_pderiv, ha] at he
  have hn : ((a i : k) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (a i)
  have hm := F.div_mem he (add_mem (F.natCast_mem (a i)) (one_mem _))
  rwa [mul_div_cancel_right₀ _ hn] at hm

theorem descend (h₀ : constantCoeff y = 0)
    (h : ∀ j d, coeff d (pderiv j y) ∈ integers F) :
    ∃ g : MvPowerSeries J F, MvPowerSeries.map F.val.toRingHom g = y ∧
      ∀ j d, IsIntegral ℤ (coeff d (pderiv j g)) := by
  let g : MvPowerSeries J F := fun d => ⟨coeff d y, coeff_mem h₀ h d⟩
  have he : MvPowerSeries.map F.val.toRingHom g = y := by
    ext d
    rw [coeff_map]; rfl
  refine ⟨g, he, fun j d => ?_⟩
  apply (isIntegral_algHom_iff F.val.toRingHom.toIntAlgHom F.val.injective).mp
  change IsIntegral ℤ (F.val.toRingHom (coeff d (pderiv j g)))
  rw [← coeff_map, ← pderiv_map, he]
  exact (mem_integers.mp (h j d)).2

end SectionConjecture.LogBound.RegularForms
