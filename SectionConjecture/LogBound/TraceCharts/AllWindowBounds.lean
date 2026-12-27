import SectionConjecture.LogBound.TraceCharts.WindowEstimates
import SectionConjecture.LogBound.TraceCharts.CoverValues
import SectionConjecture.LogBound.TraceCharts.LeafPacket
import SectionConjecture.LogBound.InternalSheets.WindowRate

/-!
# Bounds at all marked windows

Combine the comparisons for #3469, #3471 and #3568. A single rate
controls the operator and its inverse on every fibre of the cover.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TraceCharts.GraphData

open Trace InternalSheets Pivot FullRows

/-- The estimates used by `BlockModel.sheetCover_bounds` hold for
every graph, with no restriction to a selected sheet. -/
theorem windowEstimates {g n : ℕ} [NeZero n] {Λ : Trace.Basis g} {S : Set (Space g)}
    (G : GraphData g Λ S n) {X : Type} [Fintype X] [DecidableEq X] (B : Scored.Bank X)
    {I J : Type} (A D : Branch (Atom I J)) (θ : ℝ) :
    G.WindowEstimates B A D θ where
  markings := G.bounds_onMarkings
  window := G.bounds_leafValues
  rate := Bounds.atRate

end SectionConjecture.LogBound.TraceCharts.GraphData
