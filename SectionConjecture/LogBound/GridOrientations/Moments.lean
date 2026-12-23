import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.Restrictions

/-!
# Full-measure choices in the calibration

[A, §E.8]. A single change of samples works for all the
integrable maps, including uncountable families of them.
-/

namespace SectionConjecture.LogBound.GridOrientations

noncomputable section

open Filter MeasureTheory OAI.NumberTheory.Transcendence
open PeriodBounds SurfaceEnergy

universe v

/-- A common retraction to a full-measure subset leaves every
integrable map unchanged almost everywhere and preserves its
barycentre by the contraction estimate. -/
theorem moments : FullBand.MomentPin.{v} := by
  classical
  intro S _ μ _ p hp
  obtain ⟨s₀, h₀⟩ := hp.exists
  let e : S → S := fun s => if p s then s else s₀
  have he : ∀ s, p s → e s = s := fun s h => by simp [e, h]
  refine ⟨e, fun s => ?_, he, ?_⟩
  · by_cases h : p s
    · rwa [he s h]
    · simpa [e, h] using h₀
  intro X _ _ _ x hx
  have hxe : x =ᵐ[μ] x ∘ e := hp.mono fun s hs => congrArg x (he s hs).symm
  have gx : IsL1 μ (x ∘ e) :=
    ⟨hx.meas.congr hxe, fun y => (hx.int y).congr
      (hxe.mono fun _ hw => congrArg (fun a => dist a y) hw)⟩
  refine ⟨gx, dist_le_zero.mp ((gx.dist_bary hx).trans_eq ?_)⟩
  have heq : (fun s => dist ((x ∘ e) s) (x s)) =ᵐ[μ] fun _ => (0 : ℝ) :=
    hxe.mono fun _ hw => dist_eq_zero.mpr hw.symm
  rw [integral_congr_ae heq, integral_zero]

end
end SectionConjecture.LogBound.GridOrientations
