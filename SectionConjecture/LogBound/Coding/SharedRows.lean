import SectionConjecture.LogBound.RationalRows.RowsOver
import SectionConjecture.LogBound.Coding.GroundRows

/-!
# Prices of the actual shared equations

Pocode 148–159. The price depends only on the fixed equation
presentation, field and cutoff. The division level, the row,
and the embedding can be chosen afterwards.
-/

namespace SectionConjecture.LogBound.Coding.GroundRows

noncomputable section

open MvPolynomial Real RationalRows
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {k S J : Type} [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
  {F : Type} [Field F] [NumberField F] (ι : F →+* k)
  {w : S → ℕ} {e : ℕ} {f : ℕ → J → MvPolynomial S k} (L : Bound w e f)

omit [NumberField F] in
private theorem include_point {g : MvPolynomial S F} (h : ∀ d, IsIntegral ℤ (g.coeff d))
    (m : Option S →₀ ℕ) : IsIntegral ℤ ((rename some g).coeff m) := by
  change IsIntegral ℤ (AddMonoidAlgebra.coeff (rename some g) m)
  by_cases hm : AddMonoidAlgebra.coeff (rename some g) m = 0
  · rw [hm]
    exact isIntegral_zero
  obtain ⟨d, rfl, _⟩ := coeff_rename_ne_zero some g m hm
  rw [coeff_rename_mapDomain some (Option.some_injective S)]
  exact h d

/-- Padded positions need no additional cost. The witness g has the
exact support of the row before it is embedded into the point slots. -/
theorem shared_rows_over (hι : RowsOver ι f) (R : ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (t : ℝ) (l : ℕ), 1 ≤ t → ((2 : ℝ) ^ l) ^ e ≤ t →
      ∀ P : MvPolynomial S k, (P = 0 ∨ ∃ j, P = L.rows l R j) →
        ∃ g : MvPolynomial S F, map ι g = P ∧ g.support = P.support ∧
          (∀ m, IsIntegral ℤ ((rename some g).coeff m)) ∧
          ((rename some g).totalDegree : ℝ) ≤ c * t ∧
          (∑ σ : F →ₐ[ℚ] ℂ, ‖map σ.toRingHom (rename some g)‖) ≤ exp (c * t) := by
  obtain ⟨C, hC, h⟩ := L.archimedean
  let a := ((R + L.size : ℕ) : ℝ)
  let b := (Fintype.card (F →ₐ[ℚ] ℂ) : ℝ)
  have ha : 0 ≤ a := Nat.cast_nonneg _
  have hb : 0 ≤ b := Nat.cast_nonneg _
  let c := b + a + a * C
  have hc : 0 ≤ c := by
    unfold c
    positivity
  refine ⟨c, hc, fun t l ht hl P hP => ?_⟩
  rcases hP with rfl | ⟨j, rfl⟩
  · exact ⟨0, map_zero _, rfl, by simp [isIntegral_zero],
      by simpa using mul_nonneg hc (zero_le_one.trans ht),
      by simpa using (exp_pos (c * t)).le⟩
  obtain ⟨g, hg, hs, hi⟩ := descend ι (f := L.rows l R j)
    (fun d => ⟨hι.coeff L l R j d, (L.coefficients l R j d).2⟩)
  have ho : (L.order l R : ℝ) ≤ a * t := by
    rw [Bound.order, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left hl ha
  have ht' := zero_le_one.trans ht
  have ht₁ := mul_nonneg ha ht'
  have ht₂ := le_mul_of_one_le_right hb ht
  refine ⟨g, hg, hs, include_point hi, ?_, ?_⟩
  · have he : g.totalDegree = (L.rows l R j).totalDegree := by
      rw [totalDegree, totalDegree, hs]
    have hd := (totalDegree_rename_le some g).trans
      (he.le.trans (L.degrees l R j).1)
    refine (Nat.cast_le.mpr hd).trans (ho.trans ?_)
    unfold c
    linarith only [ht₂, hb, mul_nonneg ht₁ hC]
  · refine (norm_bound ι hg (h l R j)).trans (exp_le_exp.mpr ?_)
    change b + _ ≤ c * t
    unfold c
    linarith only [ht₂, ht₁, mul_le_mul_of_nonneg_right ho hC]

/-- Specialization when all constants in the given bound lie in the chosen field. -/
theorem shared_rows (hι : (L.ground.field : Set k) ⊆ Set.range ι) (R : ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (t : ℝ) (l : ℕ), 1 ≤ t → ((2 : ℝ) ^ l) ^ e ≤ t →
      ∀ P : MvPolynomial S k, (P = 0 ∨ ∃ j, P = L.rows l R j) →
        ∃ g : MvPolynomial S F, map ι g = P ∧ g.support = P.support ∧
          (∀ m, IsIntegral ℤ ((rename some g).coeff m)) ∧
          ((rename some g).totalDegree : ℝ) ≤ c * t ∧
          (∑ σ : F →ₐ[ℚ] ℂ, ‖map σ.toRingHom (rename some g)‖) ≤ exp (c * t) :=
  shared_rows_over ι L (RowsOver.of_bound L hι) R

end
end SectionConjecture.LogBound.Coding.GroundRows
