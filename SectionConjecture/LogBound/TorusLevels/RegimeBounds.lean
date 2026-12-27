import SectionConjecture.LogBound.TorusLevels.PhysicalPrograms
import SectionConjecture.LogBound.SeedEstimates.BranchDepths
import SectionConjecture.LogBound.SeedEstimates.NativeBudgets

/-!
# A common strip and depth at the geometric distance cap

Trwindow 34–49 and 162–207, Proof-PrescribedRows §6. First choose
the seed accuracy and the common preparation depth. A bound on
the size and temperature of the moving programs suffices for one
strip. Then increase the depth of the inner circle to handle every
patch, before using either of the two sampling thresholds.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusLevels.PhysicalPrograms

noncomputable section

open Filter OAI.NumberTheory.Transcendence PeriodBounds Schanuel CAT
open OAI.AlgebraicGeometry.ZilberPink
open HodgeBounds HodgeBounds.DiagramBounds
open Construction PassiveWindows ProductDisks PriceBounds SeedEstimates
open scoped Grid

/-- The clip is uniform even when the sizes of the moving programs vary. -/
theorem span_le {N N₀ : ℕ} {T T₀ J α : ℝ} (hJ : 0 ≤ J) (ha : 0 < α)
    (hN : N ≤ N₀) (hT : 0 ≤ T) (ht : T ≤ T₀) :
    Lengths.span ((N : ℝ) * N) T J (α / 4) ≤
      Lengths.span ((N₀ : ℝ) * N₀) T₀ J (α / 4) := by
  have ht₀ := hT.trans ht
  have hb : 40 * (T + J) * √((N : ℝ) * N) ≤ 40 * (T₀ + J) * √((N₀ : ℝ) * N₀) := by
    gcongr
  have he := div_le_div_of_nonneg_right hb (show 0 ≤ α / 4 / 8 by positivity)
  unfold Lengths.span
  exact max_le_max (mul_le_mul he hb (by positivity) (by positivity)) le_rfl

/-- At the exact all-lift cap, choose the budgets for the fixed formats.
Choose the strip before the inner depth. Both choices admit additional
lower bounds. The calendar, order of the two depths and inner inclusion
hold on a single tail for the actual regime of the arithmetic lists. -/
theorem regime_at_cap [OriginalSpaceLaws] [Arena.Facts] (S : MarkedWires.Shape)
    (width : ℝ) (b : Scales.Band) (t₀ h d : ℕ) {δ : ℝ} (hδ : 0 < δ)
    {Z : Type} [Finite Z] {U : Z → Type} [∀ z, Fintype (U z)]
    (I : ∀ z, U z → Type) [∀ z q, Finite (I z q)] (n : Z → ℕ) (t : Z → Therm) :
    let Bc := JointPlan.Frame.distanceCap S width b.lambda₀ t₀
    let hB : 0 ≤ Bc := JointPlan.Frame.distanceCap_nonneg
    let α := Book.accuracy (PassiveWindows.allowance (δ / 100) Bc / 4 / 2) (5 * Request.count h d)
    0 < α ∧ ∀ᶠ J : ℝ in atTop, 0 ≤ J ∧
      Nonempty (∀ z, Budget (I z) (n z) (t z).width J (wireAmplitude (I z) (n z) J (t z)) α) ∧
      ∀ (N₀ : ℕ) (T₀ : ℝ), ∀ᶠ D₀ : ℝ in atTop, ∃ hl : 0 < D₀,
        (∀ z, Lengths.span ((n z : ℝ) * n z) (t z).width J (α / 4) ≤ D₀) ∧
        Lengths.span ((N₀ : ℝ) * N₀) T₀ J (α / 4) ≤ D₀ ∧
        ∀ C₀ : ℝ, ∀ᶠ C : ℝ in atTop, ∃ hc : 0 < C, C₀ ≤ C ∧
          let w := regime b h d hδ hB hl hc
          w.ε = α / 2 ∧ 1 - b.δ / 2 ≤ w.βmax ∧ 0 < w.lo ∧ 0 < w.hi ∧
          ∀ᶠ k : ℝ in atTop, (∀ β ≤ w.βmax, Nonempty (WindowCalendar w k β)) ∧
            (∀ β ≤ w.βmax, k ^ β ≤ w.C * k) ∧
            ∀ β ≤ w.βmax, ∀ x : ℂ, ‖x‖ ≤ Real.exp (-w.C * k) → x ∈ specDom (k ^ β) := by
  intro Bc hB α
  obtain ⟨ha, budgets⟩ := nativeBudgets h d b hδ hB I n t
  refine ⟨ha, ?_⟩
  filter_upwards [budgets] with J ⟨hJ, fees, spans⟩
  refine ⟨hJ, fees, ?_⟩
  intro N₀ T₀
  filter_upwards [eventually_gt_atTop (0 : ℝ), spans,
    eventually_ge_atTop (Lengths.span ((N₀ : ℝ) * N₀) T₀ J (α / 4))] with D₀ hl hz hs
  obtain ⟨w', hw', _, _, _, hspan, _⟩ := hz 1 one_pos
  rw [hw'] at hspan
  refine ⟨hl, hspan, hs, ?_⟩
  intro C₀
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop C₀] with C hc hd
  refine ⟨hc, hd, ?_⟩
  intro w
  have hw := w.thresholds.choose_spec.choose_spec
  exact ⟨rfl, exponents b h d hδ hB hl hc, hw.1, hw.2.1,
    (WindowCalendar.eventually w).and ((orderedDepths w).and (eventually_inner w))⟩

/-- Apply the strip and depth constraints to the ordinary estimates
from the moving disk. The same field and the same centre comparison
work for every marking after restricting the inner disk. -/
theorem eventually_geometry {ι : Type} {F : Filter ι} {A : ι → Arena} {X M : ι → Type}
    [∀ i, AddCommGroup (X i)] {w : Regime} {N₀ : ℕ} {T₀ J α C₀ : ℝ}
    {k S C' b : ι → ℝ} {N : ι → ℕ} {t : ι → Therm} {sector : ι → Set ℝ}
    (smp : ∀ i, M i → ℂ → ℝ → A i (X i)) (P : ∀ i, A i (X i))
    (hJ : 0 ≤ J) (ha : 0 < α)
    (hs : Lengths.span ((N₀ : ℝ) * N₀) T₀ J (α / 4) ≤ w.L) (hd : C₀ ≤ w.C)
    (hk : Tendsto k F atTop)
    (bounds : ∀ᶠ i in F, N i ≤ N₀ ∧ (t i).width ≤ T₀ ∧ C' i ≤ C₀)
    (geom : ∀ᶠ i in F, ∃ y : ℂ → A i (X i),
      (∀ ν, SpecAt (t i).width (k i) (S i) (C' i) (α / 16) (smp i ν) y (sector i)) ∧
        dist (y 0) (P i) ≤ b i) :
    ∀ᶠ i in F, Lengths.span ((N i : ℝ) * N i) (t i).width J (α / 4) ≤ w.L ∧
      ∃ y : ℂ → A i (X i),
        (∀ ν, SpecAt (t i).width (k i) (S i) w.C (α / 16) (smp i ν) y (sector i)) ∧
          dist (y 0) (P i) ≤ b i := by
  filter_upwards [hk.eventually (eventually_ge_atTop 0), bounds, geom]
    with i hi ⟨hn, ht, hc⟩ ⟨y, hy, near⟩
  exact ⟨(span_le hJ ha hn (t i).width_nonneg ht).trans hs, y, fun ν =>
    (hy ν).weaken (mul_le_mul_of_nonneg_right (hc.trans hd) hi) le_rfl (Set.Subset.refl _), near⟩

end
end SectionConjecture.LogBound.TorusLevels.PhysicalPrograms
