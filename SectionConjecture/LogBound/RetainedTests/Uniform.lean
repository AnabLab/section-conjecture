import SectionConjecture.LogBound.RetainedTests.Edges

/-!
# One bound on all admissible fields on the given grid

Erratum A-1, step 1, and Appendix A, Proposition A.1
(`prop:ucal`). Uniformity of the hole contribution follows
from the order of the quantifiers in the pinned H6Bound.
-/

namespace SectionConjecture.LogBound.RetainedTests

noncomputable section

open OAI.NumberTheory.Transcendence
open PeriodBounds SurfaceMetric Arena Schanuel.Circuit Schanuel.CAT
open Filter Topology TopologicalSpace Metric
open scoped UpperHalfPlane
open Flags Holes

namespace Hole

attribute [local instance] Values.metric Values.space Values.wSpace
variable {a C D : ℝ}

/-- Sufficient depth for all the varying surfaces and charges. -/
def Adequate (C D : ℝ) : Prop := ∀ᶠ k in atTop, H6 C D k

/-- Choose the hole exponent before specifying any family of
fields or endpoints and subject to any fixed lower bound. -/
theorem choose (C d : ℝ) : ∃ D > d, Adequate C D :=
  ((eventually_gt_atTop d).and (depth C)).exists

variable {l : Filter ℕ} {K E : ℕ → ℝ}

/-- A single numerical upper bound works even if the labels,
the cover and the finite group all vary. Only the original
Lipschitz, separation, area and variation estimates are needed.
In particular it works before choosing the lifts and markings. -/
theorem uniform (ha : 0 ≤ a) (hd : Adequate C D)
    (hk : Tendsto K l atTop) (he : Tendsto E l (𝓝 0)) (hn : ∀ᶠ i in l, 0 ≤ E i) :
    ∃ b : ℕ → ℝ, Tendsto b l (𝓝 0) ∧ ∀ᶠ i in l, 0 ≤ b i ∧
      ∀ [Digit] (v : Edge) (z : Values v), v.Bounds C (K i) a (E i) →
        (K i / Real.log (K i)) * v.cover.tab (v.cover.q v.x) (v.cover.q v.y)
          (-D * K i) z.left z.right ≤ b i := by
  have hs : (constants a D ha).growth < D := sub_lt_self _ (by norm_num)
  have h := cost_small hs hk he
  refine ⟨fun i => max (cost (constants a D ha) D (K i) (E i)) 0,
    by simpa using h.max (tendsto_const_nhds (x := (0 : ℝ))), ?_⟩
  filter_upwards [hk.eventually hd, hn, hk.eventually_gt_atTop 1,
    (Real.tendsto_log_atTop.comp hk).eventually_ge_atTop 1] with i hi he' h₁ h₂
  refine ⟨le_max_right _ _, ?_⟩
  intro digit v z h₀
  rw [← z.error D h₁]
  exact ((z.estimate hi (zero_lt_one.trans h₁).le ha h₀).error_le h₁.le h₂ he').trans
    (le_max_left _ _)

/-- Raw form: after division by the cover degree, J is bounded
by b k log k / 2 with the same b for every listed comparison. -/
theorem raw (ha : 0 ≤ a) (hd : Adequate C D)
    (hk : Tendsto K l atTop) (he : Tendsto E l (𝓝 0)) (hn : ∀ᶠ i in l, 0 ≤ E i) :
    ∃ b : ℕ → ℝ, Tendsto b l (𝓝 0) ∧ ∀ᶠ i in l, 0 ≤ b i ∧
      ∀ [Digit] (v : Edge) (z : Values v), v.Bounds C (K i) a (E i) →
        (z.field D (K i)).modified / Nat.card (deck v.cover.b) ≤
          b i * (K i * Real.log (K i)) / 2 := by
  obtain ⟨b, hb, h⟩ := uniform ha hd hk he hn
  refine ⟨b, hb, ?_⟩
  filter_upwards [h, hk.eventually_gt_atTop 1] with i hi h₁
  refine ⟨hi.1, ?_⟩
  intro digit v z hv
  have ht := hi.2 v z hv
  rw [← z.error D h₁, FieldEnergy.error] at ht
  have hl := Real.log_pos h₁
  have hp := zero_lt_one.trans h₁
  have hc : (0 : ℝ) < Nat.card (deck v.cover.b) := by exact_mod_cast Nat.card_pos
  have hm : (0 : ℝ) < (z.field D (K i)).degree := hc
  have hh := (div_le_iff₀ (mul_pos hm (mul_pos hp hl))).mp ht
  apply (div_le_iff₀ hc).mpr
  change _ ≤ _ * ((z.field D (K i)).degree : ℝ)
  linarith only [hh]

end Hole

end
end SectionConjecture.LogBound.RetainedTests
