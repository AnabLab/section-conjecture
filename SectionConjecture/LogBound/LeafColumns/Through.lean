import SectionConjecture.LogBound.LeafColumns.Tray

/-!
# Placement on every through-cloud column

Trwindow 209–221, S10 of #2098. The phase map is continuous, so
the varying phases along the chosen column converge to the phase
at the ultrafilter limit. Use fluidity on the actual leaf.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LeafColumns

noncomputable section

open Filter Topology OAI.Analysis.Harmonic
open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit ShiftedLattice CAT Window
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost
open Construction JointPlan Flags Flags.PhaseTests
open VolumeComparison HodgeBounds.DiagramBounds
open ProductDisks BoundaryCosts
open HodgeBounds
open scoped Alphabet

local instance : InterpolationSystem := recovery.sky
open LeafPlacement LeafGates

variable {ι : Type} {F : Pod ι} {r : Pitch F} {s : r.Stock} {X : Safe F.C.mood}
    {f : (ι → Spin) → Mov X X} (h : Tracks F f) (t : s.Tray)
    (x : Hall F.C X)
    (hf : Fluid F.b.U (fun u => (f u).act F.C x))
    {θ : Circle → Spin} (hθ : Continuous θ)

include hf hθ

/-- Continuity of the placed point as a function of the sampling angle. -/
theorem continuous :
    Continuous fun z => s.place t (run (column h t (fun _ => θ z)) (x ⊠ hallO F.C t.reg)) := by
  simp_rw [column_place]
  exact (Whole.iso_solo F.C r.l).continuous.comp (hf.continuous.comp hθ)

/-- The index may choose a different sample at every page. -/
theorem placed (J : Reg ι) (z : ∀ i, J i → Circle) (j : Batch.Index J) :
    s.place t (run (column h t (fun i => θ (z i (j i)))) (x ⊠ hallO F.C t.reg)) =
      pick F.b.U J z
        (fun w => s.place t (run (column h t (fun _ => θ w)) (x ⊠ hallO F.C t.reg))) j := by
  let l := (F.b.U.map fun i => z i (j i)).lim
  have ht : Tendsto (fun i => z i (j i)) F.b.U (𝓝 l) :=
    (F.b.U.map fun i => z i (j i)).le_nhds_lim
  rw [HodgeBounds.FourierGates.pick, column_place, column_place]
  exact congrArg _ (hf.agrees ((hθ.tendsto l).comp ht))

end
end SectionConjecture.LogBound.LeafColumns
