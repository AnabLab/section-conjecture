import SectionConjecture.LogBound.Comparison

/-!
# Theorem 17.4 and the final choice of parameters

The bound on the distance to cold is fixed before choosing the reading
time. The remaining bound D may depend on that time. Neither bound must
be uniform as the degree and jet orders vary.
-/

namespace SectionConjecture.LogBound

/-- Conclusion required from the geometric rank bounds and the arithmetic
comparison (Theorem 19.1, `thm:pair5`) at fixed orders. The lattice,
measurements and active length may vary with the accuracy. One set of
measurements must work for the entire simplex at that accuracy. -/
def Families (h d R : ℕ) (η₀ : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℕ, 1 ≤ t → ∃ D : ℝ, 0 ≤ D ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
    ∃ (α : Type) (_ : Lattice α) (_ : OrderTop α)
      (a : Readings h d α) (b : Readings.Charges) (η : ℝ),
      η₀ ≤ η ∧ η ≤ 1 ∧ a.Restrictions ∧ a.Table R η b ∧ a.Comparisons t C D δ

variable {h d R : ℕ} {η₀ ε : ℝ}

/-- Theorem 17.4 (`thm:short`), including the comparison error.
The grid is allowed to vary, so η occurs under the existential. -/
theorem Families.obstruction (hf : Families h d R η₀) (hη : 0 < η₀) (hε : 0 < ε) :
    ∃ η, η₀ ≤ η ∧ η ≤ 1 ∧ Obstruction h d R η ε := by
  obtain ⟨C, hC, htime⟩ := hf
  obtain ⟨t, ht⟩ := exists_nat_gt ((4 * C + 1) / (2 * ε))
  have ht' : 0 < (t : ℝ) := lt_trans (by positivity) ht
  have ht₁ : 1 ≤ t := Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast ht'.ne')
  obtain ⟨D, hD, htol⟩ := htime t ht₁
  let δ := 1 / (5 * (2 * D + 2))
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ' : δ ≤ 1 := (div_le_iff₀ (by positivity : 0 < 5 * (2 * D + 2))).mpr (by linarith)
  have he : 4 * C + 5 * (2 * D + 2) * δ ≤ 2 * (t : ℝ) * ε := by
    have heq : 5 * (2 * D + 2) * δ = 1 := mul_div_cancel₀ _ (by positivity)
    rw [heq]
    linarith only [(div_lt_iff₀ (by positivity : 0 < 2 * ε)).mp ht]
  obtain ⟨α, _, _, a, b, η, h₀, h₁, hr, hb, hc⟩ := htol δ hδ hδ'
  exact ⟨η, h₀, h₁, Readings.obstruction hr hb (hc.combined ht' hδ.le hδ' he)
    (hη.le.trans h₀)⟩

/-- The last contradiction of §24 (`sec:end6`). A uniform lower bound
on active length is needed *before* the jet and polynomial orders are fixed. -/
theorem no_families (hh : 0 < h) (hη : 0 < η₀)
    (hf : ∀ d R : ℕ, 0 < d → d < R → Families h d R η₀) : False := by
  obtain ⟨d, R, hd, hdR, hn⟩ := choose_orders hh hη
  obtain ⟨η, h₀, h₁, ho⟩ := (hf d R hd hdR).obstruction hη zero_lt_one
  exact hn η h₀ h₁ ho

end SectionConjecture.LogBound
