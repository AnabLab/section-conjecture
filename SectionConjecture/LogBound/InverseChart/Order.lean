import SectionConjecture.Foundations.MvFormalGroupInverse

/-!
# The quadratic terms in the formal parameters

Trperiod 779–795. The error of the first lift belongs to the
square of the variable ideal, so its substitution is contractive
in the degree filtration.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.InverseChart

open MvPowerSeries

variable {J k : Type} [CommRing k]

theorem zero_of_mem_vars {f : MvPowerSeries J k} (hf : f ∈ Ideal.span (Set.range X)) :
    constantCoeff f = 0 := by
  have h : Ideal.span (Set.range (X : J → MvPowerSeries J k)) ≤ RingHom.ker constantCoeff :=
    Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact constantCoeff_X i)
  exact h hf

theorem order_square {f : MvPowerSeries J k} (hf : f ∈ Ideal.span (Set.range X) ^ 2) :
    2 ≤ f.order := by
  rw [sq] at hf
  refine Submodule.smul_induction_on hf ?_ (fun a b ha hb =>
    (le_min ha hb).trans min_order_le_add)
  intro a ha b hb
  have ha' := one_le_order_iff_constCoeff_eq_zero.mpr (zero_of_mem_vars ha)
  have hb' := one_le_order_iff_constCoeff_eq_zero.mpr (zero_of_mem_vars hb)
  exact le_trans (show 2 ≤ a.order + b.order from add_le_add ha' hb') le_order_mul

/-- Substitution by a centred tuple preserves the closed point. -/
theorem closed_point [Finite J] {T : Type} {x : J → MvPowerSeries T k}
    (hx : ∀ i, constantCoeff (x i) = 0) (f : MvPowerSeries J k) :
    constantCoeff (subst x f) = constantCoeff f := by
  have h := hasSubst_of_constantCoeff_zero hx
  have h₀ := constantCoeff_subst_eq_zero h hx (f := f - C (constantCoeff f)) (by simp)
  rw [subst_sub h, subst_C, map_sub, constantCoeff_C, sub_eq_zero] at h₀
  exact h₀

end SectionConjecture.LogBound.InverseChart
