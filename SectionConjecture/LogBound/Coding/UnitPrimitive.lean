import SectionConjecture.LogBound.Coding.OutputJets

/-!
# An integral primitive basis coordinate that is a unit above p

Proof-Bands §3. Clear one denominator in a primitive element α,
then take β = 1 + pα. Use the same β in all interpolation polynomials
and in all conjugate copies of the marked calculation.
-/

namespace SectionConjecture.LogBound.Coding.Interpolation

noncomputable section

open IntermediateField OAI.NumberTheory.Transcendence Arith

variable {F : Type} [Field F] [NumberField F]

/-- A single integral primitive element, fixed before any of the
interpolation orders or lifts. -/
theorem integral_generator (F : Type) [Field F] [NumberField F] :
    ∃ α : F, IsIntegral ℤ α ∧ ℚ⟮α⟯ = ⊤ := by
  obtain ⟨x, hx⟩ := Field.exists_primitive_element ℚ F
  let := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
  have h : IsAlgebraic ℤ x := (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x).restrictScalars ℤ
  obtain ⟨a, ha, hi⟩ := h.exists_integral_multiple
  refine ⟨a • x, hi, top_unique ?_⟩
  rw [← hx, adjoin_simple_le_iff]
  have h1 := mem_adjoin_simple_self ℚ (a • x)
  rw [zsmul_eq_mul] at h1 ⊢
  have ha' : (a : F) ≠ 0 := by exact_mod_cast ha
  simpa [ha'] using div_mem h1 (intCast_mem ℚ⟮(a : F) * x⟯ a)

/-- The affine change preserves primitivity. -/
theorem shift {α : F} (hα : ℚ⟮α⟯ = ⊤) (p : Nat.Primes) :
    ℚ⟮1 + p.val * α⟯ = ⊤ := by
  refine top_unique ?_
  rw [← hα, adjoin_simple_le_iff]
  let K := ℚ⟮1 + p.val * α⟯
  have h : (p.val : F) * α ∈ K := by
    simpa using sub_mem (mem_adjoin_simple_self ℚ (1 + p.val * α)) (one_mem K)
  have hp : (p.val : F) ≠ 0 := by exact_mod_cast p.property.ne_zero
  simpa [hp] using div_mem h (IntermediateField.natCast_mem K p.val)

omit [NumberField F] in
/-- A unit in every nonarchimedean embedding above p. -/
theorem norm_shift {α : F} (hα : IsIntegral ℤ α) {L : Type} [NormedField L]
    [IsUltrametricDist L] (σ : F →+* L) {p : ℕ} (hp : ‖(p : L)‖ < 1) :
    ‖σ (1 + p * α)‖ = 1 := by
  let w := (NormedField.toAbsoluteValue L).comp σ.injective
  have hn : IsNonarchimedean w := by
    intro a b
    change ‖σ (a + b)‖ ≤ max ‖σ a‖ ‖σ b‖
    rw [map_add]
    exact IsUltrametricDist.norm_add_le_max ..
  have ha : ‖σ α‖ ≤ 1 := abv_le_one_of_isIntegral hn hα
  have hs : ‖(p : L) * σ α‖ < ‖(1 : L)‖ := by
    rw [norm_one, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) ha).trans_lt hp
  rw [map_add, map_mul, map_one, map_natCast]
  exact (IsNonarchimedean.add_eq_left_of_lt norm_neg hs
    (fun a b => IsUltrametricDist.norm_add_le_max a b)).trans (norm_one)

/-- Existence with the unit condition for every selected embedding. -/
theorem basis_centre (F : Type) [Field F] [NumberField F] (p : Nat.Primes) :
    ∃ β : F, IsIntegral ℤ β ∧ ℚ⟮β⟯ = ⊤ ∧
      ∀ σ : F →+* completedAt (some p), ‖σ β‖ = 1 := by
  obtain ⟨α, hi, ha⟩ := integral_generator F
  refine ⟨1 + p.val * α, isIntegral_one.add ((isIntegral_natCast _).mul hi), shift ha p, ?_⟩
  intro σ
  have : Fact p.val.Prime := ⟨p.property⟩
  have hp : ‖(p.val : ℂ_[p.val])‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[p.val] ℂ_[p.val]), norm_algebraMap']
    exact Padic.norm_p_lt_one
  exact norm_shift hi (L := ℂ_[p.val]) σ hp

end
end SectionConjecture.LogBound.Coding.Interpolation
