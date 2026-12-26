import SectionConjecture.LogBound.PriceChange.PairDesign
import SectionConjecture.LogBound.PriceChange.GateRate

/-!
# Fixed parameters for the two preparations

Trmean 53–88 and trwindow 209–221. Both the gates and digit
temperatures are bounded in units of the chosen signal.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceChange

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds VolumeComparison
open LeafPlacement LeafTemplates LeafLinks

/-- Fix the whole pair of terms before choosing the scale. The two
format bounds control the wire rate, while the two menus determine
the gate allowance. The extra zero chord is included on both sides. -/
theorem uniform_pair {R : Type} [Finite R] (m m' : Menu)
    (r : R → List ℝ) (hr : ∀ l, ∀ x ∈ r l, 0 ≤ x) (F : SignalTerms.Tree R)
    (T₀ : ℝ) (D E : ℕ) {β : ℝ} (hβ : 0 < β) :
    ∃ T ≥ T₀, ∃ (C : ℝ) (q : ℕ) (ζ K : ℝ) (hc : 0 < C) (hz : 0 < ζ)
      (hf : Fits (Sum.elim (pairSites 1 m m') r) T),
      ζ + C / √(2 ^ q) ≤ β ∧ gateAllowance m + gateAllowance m' ≤ K ∧
        ∀ k : ℝ, ∀ hk : 0 < k, rateConstant k (k * T) (D + E) = C ∧
          pairDesign (scaled_pair_fits hf hk) F q hc K hz = pairDesign hf F q hc K hz := by
  obtain ⟨T, ht, hf⟩ := pair_temperature zero_le_one m m' r hr T₀
  have hc := rateConstant_pos 1 T (D + E)
  obtain ⟨q, ζ, hz, hq⟩ := placement_depth hc hβ
  let K := gateAllowance m + gateAllowance m'
  exact ⟨T, ht, _, q, ζ, K, hc, hz, hf, hq, le_rfl, fun k hk =>
    ⟨rateConstant_scaled hk T (D + E), scaled_pair_design hf hk F q hc K hz⟩⟩

end
end SectionConjecture.LogBound.PriceChange
