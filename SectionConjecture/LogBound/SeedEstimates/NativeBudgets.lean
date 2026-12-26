import SectionConjecture.LogBound.SeedEstimates.WireRates
import SectionConjecture.LogBound.PassiveWindows.Allowance
import SectionConjecture.LogBound.PriceBounds.WindowCalendar
import SectionConjecture.LogBound.Scales.Range

/-!
# One regime before the choice of scales

Proof-NativePanel §§3–4 and Proof-SeedSquare §4. Reserve the
accuracy of the entire book before any marking counts are known.
Choose a common depth and a span for all the formats before using
the Fourier thresholds, along with the upper margin from (12.2).
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates

noncomputable section

open Filter OAI.NumberTheory.Transcendence PeriodBounds Schanuel CAT
open OAI.AlgebraicGeometry.ZilberPink
open HodgeBounds HodgeBounds.DiagramBounds
open Construction PassiveWindows ProductDisks PriceBounds
open scoped Grid

variable [OriginalSpaceLaws] [Arena.Facts] {δ Bc : ℝ}

/-- The same depth and regime work for both kinds of seeds and
every test. The depth and span can exceed any additional prescribed
lower bounds. The inner depth can still be chosen after both. -/
theorem nativeBudgets (h d : ℕ) (b : Scales.Band) (hδ : 0 < δ) (hB : 0 ≤ Bc)
    {Z : Type} [Finite Z] {U : Z → Type} [∀ z, Fintype (U z)]
    (I : ∀ z, U z → Type) [∀ z q, Finite (I z q)]
    (n : Z → ℕ) (t : Z → Therm) :
    let α := Book.accuracy (PassiveWindows.allowance (δ / 100) Bc / 4 / 2) (5 * Request.count h d)
    0 < α ∧ ∀ᶠ J : ℝ in atTop, 0 ≤ J ∧
      Nonempty (∀ z, Budget (I z) (n z) (t z).width J (wireAmplitude (I z) (n z) J (t z)) α) ∧
      ∀ᶠ L : ℝ in atTop, ∀ C > 0, ∃ w : Regime,
        w.L = L ∧ w.C = C ∧ w.ε ≤ α ∧ w.βmax = 1 - b.δ / 4 ∧
        (∀ z, Lengths.span ((n z : ℝ) * n z) (t z).width J (α/4) ≤ w.L) ∧
        ∀ᶠ k : ℝ in atTop, ∀ β ≤ w.βmax, Nonempty (WindowCalendar w k β) ∧
          ∀ x : ℂ, ‖x‖ ≤ Real.exp (-w.C * k) → x ∈ specDom (k ^ β) := by
  intro α
  have hs : 0 < δ / 100 := by positivity
  have he := allowance_pos hs hB
  have ha : 0 < α := Book.accuracy_pos
    (div_pos (div_pos he (by norm_num)) (by norm_num)) (Book.groups_pos h d)
  refine ⟨ha, ?_⟩
  filter_upwards [wireBudgets I n t ha] with J hJ
  refine ⟨hJ.1, hJ.2, ?_⟩
  let span (z : Z) := Lengths.span ((n z : ℝ) * n z) (t z).width J (α/4)
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    eventually_all.mpr fun z => eventually_ge_atTop (span z)] with L hL hspan C hC
  have hu : 1 - b.δ / 4 < 1 := sub_lt_self 1 (by
    unfold Scales.Band.δ
    exact div_pos (div_pos b.positive (by norm_num)) (by norm_num))
  let w := nativeRegime h d hs hB hL hC hu
  refine ⟨w, rfl, rfl, nativeRegime_small h d hs hB hL hC hu, rfl, hspan, ?_⟩
  filter_upwards [WindowCalendar.eventually w, eventually_inner w] with k hk hi β hβ
  exact ⟨hk β hβ, hi β hβ⟩

end
end SectionConjecture.LogBound.SeedEstimates
