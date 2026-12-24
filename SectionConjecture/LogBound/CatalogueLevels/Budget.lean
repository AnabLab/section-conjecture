import SectionConjecture.LogBound.OrdinaryLevels.Budget

/-!
# Extending the fixed list budget to include the ordinary row

Section 23.8. The extra height constant can vary with the list depth.
-/

namespace SectionConjecture.LogBound.CatalogueLevels

noncomputable section
open Filter Topology OAI.NumberTheory.Transcendence PeriodBounds
open PriceBounds PriceRows CostedLists
variable {k f L N Z G a M M' H q : ℝ} {e : Envelope}
  {hk : 2 ≤ k} {n j : ℕ} {s : Suite hk n j}

/-- Enlarge the constants at a fixed list depth. The logarithm
power is unchanged, even if the ordinary constant is large. -/
def allowance (e : Envelope) (f L : ℝ) : Envelope where
  F := max e.F f
  C := max e.C (1 + 2 * |L|)
  degree := e.degree
  one := e.one.trans (le_max_left _ _)
  nonneg := e.nonneg.trans (le_max_left _ _)

/-- This envelope admits the ordinary test at every scale. -/
theorem enough (e : Envelope) (hf : 0 ≤ f) (L : ℝ) :
    f * (2 * L) ≤ (allowance e f L).F * (allowance e f L).C ^ 2 := by
  refine (OrdinaryLevels.fits hf L).trans ?_
  exact mul_le_mul (max_le_max e.one le_rfl)
    (pow_le_pow_left₀ (by positivity : 0 ≤ 1 + 2 * |L|) (le_max_right e.C _) _)
    (sq_nonneg _) (zero_le_one.trans (allowance e f L).one)

/-- Every bound on list size and the two angular windows passes
to the enlarged budget with its original factor. -/
theorem size (hk : 2 ≤ k)
    (h : Size k a e.F e.C e.degree N Z G) (f L : ℝ) :
    Size k a (allowance e f L).F (allowance e f L).C (allowance e f L).degree N Z G := by
  have h₁ := Real.log_nonneg (by linarith : 1 ≤ k)
  exact ⟨h.count, h.bound.trans (le_max_left _ _), h.threshold,
    h.windows.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)),
    h.nonneg, h.logarithm.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))⟩

/-- An increased offset only changes the additive term of the
coefficient estimate. The slopes and the exponents are unaltered. -/
theorem bounded (h : Bounded s a e.F e.C e.degree M H q) (hM : M ≤ M') (f L : ℝ) :
    Bounded s a (allowance e f L).F (allowance e f L).C (allowance e f L).degree M' H q := by
  obtain ⟨g, hg, ht⟩ := h
  obtain ⟨D, T, ho, hb⟩ := ht.expansion
  exact ⟨g, size hk hg f L, ht.count, ⟨D, T, ho,
    hb.trans (add_le_add_left (add_le_add_left hM _) _)⟩, ht.axes⟩

end
end SectionConjecture.LogBound.CatalogueLevels
