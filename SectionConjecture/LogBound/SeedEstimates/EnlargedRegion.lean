import SectionConjecture.LogBound.SeedEstimates.CompactDesk
import SectionConjecture.LogBound.SeedEstimates.CompactMarks
import SectionConjecture.LogBound.SeedEstimates.RequestLift

/-!
# Enlarging the estimate to include the prescribed landing marks

Keep the variation, gauge and gauge height of the detector. Enlarge its
region by the compact image of the terminal desk, with a cusp estimate
on the union. The original return and both tangent directions survive.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Transport Period HodgeMetric Nonstandard Grid
open scoped Classical

/-- A finite list of placements for each side gives one for their union. -/
theorem union_window {H : Hall} {S W : Set H.Mark}
    (hS : HodgeMetric.Window S) (hW : HodgeMetric.Window W) :
    HodgeMetric.Window (S ∪ W) := by
  obtain ⟨s, hs⟩ := hS
  obtain ⟨w, hw⟩ := hW
  refine ⟨s ∪ w, fun y hy => ?_⟩
  rcases hy with h | h
  · obtain ⟨p, hp, hpy⟩ := hs y h
    exact ⟨p, Finset.mem_union.mpr (.inl hp), hpy⟩
  · obtain ⟨p, hp, hpy⟩ := hw y h
    exact ⟨p, Finset.mem_union.mpr (.inr hp), hpy⟩

variable [Tangent.Current]

variable {K : IntermediateField ℚ ℂ} {P : Desk K → Prop} {d E : Subtype P}
    {N : Generators d} {B : Tests N}

namespace PairRequest

variable (q : PairRequest B E)

/-- The image on the detector face after following the request's own chain. -/
def windowMarks (W : Set E.1.Mark) : Set q.Y.B.D.Mark :=
  (q.w.j.comp q.f).lift '' (q.chain.back_lift.choose '' W)

theorem compact_windowMarks {W : Set E.1.Mark} (hW : IsCompact W) :
    IsCompact (q.windowMarks W) :=
  (hW.image q.chain.back_lift.choose.continuous).image (q.w.j.comp q.f).lift.continuous

theorem windowMarks_mem {W : Set E.1.Mark} (p : EmbeddingReturn E.1) (hp : p.y ∈ W) :
    (q.mark p).y ∈ q.windowMarks W :=
  ⟨(q.chain.back p).y, ⟨p.y, hp, (q.chain.back_lift.choose_spec p).symm⟩, rfl⟩

/-- The sector of the selected detector supplies the original window. -/
theorem selected_window : HodgeMetric.Window q.Y.S := by
  rw [q.selected.window_data.2.2]
  exact GeometricDetection.window q.selected.witnesses.1 q.w.j

theorem enlarged_window {W : Set E.1.Mark} (hW : IsCompact W) :
    HodgeMetric.Window (q.Y.S ∪ q.windowMarks W) :=
  union_window q.selected_window (window_of_compact q.Y.B _ (q.compact_windowMarks hW))

/-- Readiness and both slopes at the original marked return, on any
region containing the image. No choice of a new sector mark is involved. -/
theorem compact_onWindow {V : Set q.Y.B.D.Mark} {k m : ℕ}
    (good : (q.onWindow V k).Good m) (W : Set E.1.Mark) (hW : IsCompact W)
    (incl : q.windowMarks W ⊆ V) :
    ∃ u : ℝ, 1 ≤ u ∧ ∀ p : EmbeddingReturn E.1, p.y ∈ W →
      (q.onWindow V k).Ready (q.mark p).y u ∧ ‖(q.slotAt p).a‖ ≤ Real.exp u ∧
      ‖(q.slotAt p).b‖ ≤ Real.exp u := by
  let w : DetectorData q.X (q.onWindow V k) :=
    { j := q.w.j, π := q.w.π, u := q.w.u, t := q.w.t, dec := q.w.dec }
  let f := q.chain.back_lift.choose
  have unit : IsUnit (q.f.ψ (Detector.denominator w)) := q.selected.window_data.2.1
  have mem : ∀ s ∈ f '' W, (w.j.comp q.f).lift s ∈ (q.onWindow V k).S :=
    fun s hs => incl ⟨s, hs, rfl⟩
  obtain ⟨u, hu, hr, ha⟩ :=
    Detector.uniform_window (w := w) (f := q.f) good unit q.axis q.slope (f '' W)
      (hW.image f.continuous) mem
  refine ⟨u, hu, ?_⟩
  intro p hp
  have hy : (q.chain.back p).y ∈ f '' W :=
    ⟨p.y, hp, (q.chain.back_lift.choose_spec p).symm⟩
  refine ⟨hr _ hy, ha _ hy, ?_⟩
  change ‖(0 : q.Y.ι → ℂ)‖ ≤ Real.exp u
  rw [norm_zero]
  exact (Real.exp_pos u).le

/-- The uniform estimate in the selected frame supplies both the old and
new marks. The extra exponent is local to the analytic estimates. -/
theorem compact_enlarged (W : Set E.1.Mark) (hW : IsCompact W) :
    ∃ k m,
      let Y' := q.onWindow (q.Y.S ∪ q.windowMarks W) k
      Y'.Good m ∧ (∃ b, Y'.Sharp b) ∧
        ∃ u : ℝ, 1 ≤ u ∧ ∀ p : EmbeddingReturn E.1, p.y ∈ W →
          Y'.Ready (q.mark p).y u ∧ ‖(q.slotAt p).a‖ ≤ Real.exp u ∧
          ‖(q.slotAt p).b‖ ≤ Real.exp u := by
  obtain ⟨k, m, good, sharp⟩ := q.good_window (q.enlarged_window hW)
  exact ⟨k, m, good, sharp, q.compact_onWindow good W hW (fun _ hy => Or.inr hy)⟩

end PairRequest
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
