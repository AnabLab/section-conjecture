import SectionConjecture.LogBound.RationalRows.Clearing
import SectionConjecture.LogBound.Coding.SharedExpansion

/-!
# Cleared equation rows over the field of the arc

Trperiod 917–935 and pocode 148–162. Use the actual cleared
polynomial, including the common scaling in the equation list.
The field may be enlarged to include the fixed data of the arc.
-/

namespace SectionConjecture.LogBound.Coding.GroundRows

noncomputable section

open MvPolynomial Real Finset Complexity
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {k S : Type} [Field k] [CharZero k] {F : Type} [Field F] [NumberField F]
  (ι : F →+* k) {f : MvPolynomial S k}

omit [CharZero k] [NumberField F] in
/-- Descend a cleared equation. This preserves its support and all its weights. -/
theorem descend (h : ∀ d, f.coeff d ∈ Set.range ι ∧ IsIntegral ℤ (f.coeff d)) :
    ∃ g : MvPolynomial S F, map ι g = f ∧ g.support = f.support ∧
      ∀ d, IsIntegral ℤ (g.coeff d) := by
  have hf : f ∈ Set.range (map ι) := by
    refine mem_range_map_iff_coeffs_subset.mpr ?_
    intro x hx
    obtain ⟨d, _, rfl⟩ := mem_coeffs_iff.mp hx
    exact (h d).1
  obtain ⟨g, rfl⟩ := hf
  refine ⟨g, rfl, (support_map_of_injective g ι.injective).symm, fun d => ?_⟩
  apply (isIntegral_algHom_iff ι.toIntAlgHom ι.injective).mp
  have hi := (h d).2
  change IsIntegral ℤ (AddMonoidAlgebra.coeff (map ι g) d) at hi
  rw [coeff_map] at hi
  exact hi

variable [Algebra.IsAlgebraic ℚ k]

/-- Interpret the coefficient mass of the original equation as the
norm of a conjugate of the descended polynomial. -/
theorem norm_eq {g : MvPolynomial S F} (he : map ι g = f) (σ : F →ₐ[ℚ] ℂ) :
    ∃ e : k →+* ℂ, e.comp ι = σ.toRingHom ∧
      ‖map σ.toRingHom g‖ = mass (NumberField.place e) f := by
  let : Algebra F k := ι.toAlgebra
  let : Algebra F ℂ := σ.toRingHom.toAlgebra
  have : IsScalarTower ℚ F k := .of_algebraMap_eq' (RingHom.ext_rat _ _)
  have := Algebra.IsAlgebraic.tower_top (K := ℚ) (A := k) F
  let e := (IsAlgClosed.lift (R := F) (S := k) (M := ℂ)).toRingHom
  have h : e.comp ι = σ.toRingHom :=
    RingHom.ext fun x => (IsAlgClosed.lift (R := F) (S := k) (M := ℂ)).commutes x
  refine ⟨e, h, ?_⟩
  rw [← h, ← MvPolynomial.map_map, he, norm_eq_sum, support_map_of_injective f e.injective, mass]
  refine sum_congr rfl fun d _ => ?_
  change ‖AddMonoidAlgebra.coeff (map e f) d‖ = _
  rw [coeff_map]
  rfl

/-- Price all embeddings of the chosen field at once, including after
adjoining a time slot not used by these equations. -/
theorem norm_bound {g : MvPolynomial S F} (he : map ι g = f) {x : ℝ}
    (hx : ∀ e : k →+* ℂ, log (max 1 (mass (NumberField.place e) f)) ≤ x) :
    (∑ σ : F →ₐ[ℚ] ℂ, ‖map σ.toRingHom (rename some g)‖) ≤
      exp (Fintype.card (F →ₐ[ℚ] ℂ) + x) := by
  rw [exp_add]
  refine (sum_le_card_nsmul _ _ (exp x) fun σ _ => ?_).trans ?_
  · rw [map_rename]
    refine (norm_rename_le ..).trans ?_
    obtain ⟨e, _, hv⟩ := norm_eq ι he σ
    rw [hv]
    exact (le_max_right _ _).trans ((log_le_iff_le_exp
      (lt_of_lt_of_le zero_lt_one (le_max_left _ _))).mp (hx e))
  · rw [card_univ, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right zero_le_one).trans
      (add_one_le_exp _)) (exp_pos _).le

end
end SectionConjecture.LogBound.Coding.GroundRows
