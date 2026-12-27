import SectionConjecture.LogBound.PriceChange.WireAllowance

/-!
# One allowance for all prepared shots at the unobserved labels

Trchoice 46–60, 89–104. Before the draw we have the global price of
the substituted series. An archimedean bound on its domain of
convergence at a specified embedding only enters after acceptance.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire

open OAI.NumberTheory.Transcendence PeriodBounds Arith HodgeBounds MovingGates
open VolumeComparison Puiseux MarkedSystems PuiseuxBounds
open CompositeHeights (Airy)

/-- The inverse and frame costs may be known only in sum. One pointwise
allowance covers all the marks at any lift, and costs no extra factor
for the number of markings. -/
theorem joint_allowance (major arc : Airy qbar) {k d H T : ℝ}
    (hk : 1 ≤ k) (hd : 0 ≤ d)
    (hm : Emb.Budget major.val H) (ha : Emb.Budget arc.val T) :
    ∃ P : Airy qbar, Emb.Budget P.val (T + (H + 1 + d + 2 * (1 + Real.log k))) ∧
      ∀ {X I : Type} [Fintype I] (w : Ink X) (C B : Airy qbar) (n : ℕ),
        geo (fun _ : I => 1) (fun _ => 1) ≤ d → (n : ℝ) ≤ k ^ 2 →
        (∀ v, C v + w.s v ≤ major v) → (∀ v, B v ≤ arc v) →
        ∀ v, newRate I w C B n v ≤ P v := by
  refine ⟨allowance (Airy.arch 0 le_rfl) major arc hk hd, ?_, ?_⟩
  · simpa only [add_zero] using allowance_budget (Airy.arch 0 le_rfl) major arc hk hd
      (Emb.budget_arch (le_refl (0 : ℝ))) hm ha
  intro X I _ w C B n hgeo hn hC hB v
  change B v + (C v + v.arch 1 + (v.arch _ + w.s v) + v.arch (Real.log _)) ≤
    arc v + (major v + v.arch 1 + (v.arch d + v.arch 0) + v.arch (2 * (1 + Real.log k)))
  refine add_le_add (hB v) (add_le_add ?_ (v.arch_mono (LocalPrice.truncation n hk hn)))
  rw [v.arch_zero, add_zero]
  linarith only [hC v, v.arch_mono hgeo]

end SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire
