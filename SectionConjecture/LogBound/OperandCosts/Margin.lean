import SectionConjecture.LogBound.OperandSheets.Orders

/-!
# One rounding margin for the whole mesh

Proof-PrescribedRows §§4, 6. Take the minimum room before
choosing a strike, a label or a direction.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.OperandCosts

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds VolumeComparison Puiseux
open Schanuel Schanuel.Presentation Schanuel.Pairing Schanuel.ThermalPrice
open PlacementMean FullRows OperandLetters InternalSheets
open scoped Classical

open PriceRows MarkedCatalogue CostedLists SignedSamples
open OperandSheets

open Filter Topology

variable {h d : ℕ} {Y : Type} [Finite Y] (T : Instructions h d Y)
  {k : ℝ} (hk : 2 ≤ k) {b j : ℕ} {M : ℝ} {E : Envelope}

/-- A strictly positive common margin in signal units for all the
issued pairs at a fixed raw index. The score bound is independent
of label, marked window, mesh entry and order. -/
theorem margin (ready : Prop) (slack : ready → ∀ ν y t,
    (T.design b j ν y t).pair.scoreBound + M < E.F) :
    ∃ δ : ℝ, 0 < δ ∧ (ready → ∀ ν y t,
      (T.design b j ν y t).pair.scoreBound + (M + δ / (units hk b j).R) ≤ E.F) := by
  by_cases hr : ready
  · have hs : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ ν y t,
        (T.design b j ν y t).pair.scoreBound + (M + δ / (units hk b j).R) < E.F := by
      refine eventually_all.mpr fun ν => eventually_all.mpr fun y => eventually_all.mpr fun t => ?_
      have hc : Continuous (fun δ : ℝ =>
          (T.design b j ν y t).pair.scoreBound + (M + δ / (units hk b j).R)) := by
        fun_prop
      exact (hc.continuousWithinAt (x := 0) (s := Set.Ioi 0)).eventually
        (gt_mem_nhds (by simpa using slack hr ν y t))
    have hp : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
    obtain ⟨δ, hδ, h⟩ := (hp.and hs).exists
    exact ⟨δ, hδ, fun _ ν y t => (h ν y t).le⟩
  · exact ⟨1, zero_lt_one, fun h => (hr h).elim⟩

end
end SectionConjecture.LogBound.OperandCosts
