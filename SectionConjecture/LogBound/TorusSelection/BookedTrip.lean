import SectionConjecture.LogBound.SeedEstimates.BookedPairings
import SectionConjecture.LogBound.SeedEstimates.ShiftedTraversal
import SectionConjecture.LogBound.TorusSelection.ScalarVisit

/-!
# The trip on an issued scalar wire

Trcal 114–124 and 194–232. Use the finite clearance at the selected
scalar source. The comparison with the marked chart uses its booked
weight and its own column names. The grid event covers the pairing at
the actual mark and the trip uses the original permutation.
-/

set_option autoImplicit false

noncomputable section
namespace SectionConjecture.LogBound.TorusSelection.Coverage

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Filter
open SeedEstimates
open HodgeBounds SurfaceMetric Transport PeriodCalibration MarkedCharts
open Presentation Circuit Arena MumfordTate.Spec VolumeComparison AnnularComparison
open DiagramBounds FourierGates Adapter Puiseux MovingGates Matrix
open ArchSlice ArchSlice.Wire ArchSlice.Wire.Letters MovingGates.Vertical
open BoundaryCosts.Physical ShearCalibration CuspRoute
open scoped Grid Alphabet UpperHalfPlane Classical

variable {T : ScheduleTemplates} {bounds : ScheduleBounds} {loss : ℕ} {width : ℝ}

/-- The pitch and the schedule precede the choice of program.
Every later wire uses the thermal width and weight of the supplied
source. Only the measured visit and the comparison at its mark
depend on the phase. -/
theorem ScheduleOK.booked_trip (ok : ScheduleOK T loss width bounds)
    {C : ℝ} (pitch : 0 < C) :
    ∀ᶠ k : ℝ in atTop, ∀ {η J α : ℝ} (v : SeedEstimates.Program k η J α)
      (r : T.Sources v) (s : r.Support) (z : v.B × Fin v.N),
      let x := r.source z
      let b := band v.ι v.p z
      let w := x.route
      ∀ {a : ThermalData k} (g : GridW a v.temp)
        {N h L : ℕ} {D ε : ℝ}, bounds.scalarWeight < N →
        max C bounds.scalarRadius ≤ D → (bounds.jets : ℝ) ≤ D →
        2 * bounds.edges + 1 ≤ L →
        w.S.C.holes.card ≤ h → 1 ≤ w.C → AtBand g N h D ε b →
      ∀ {σ : qbar →+* ℂ} {S : Bool → ℝ},
        v.P.e = w.M.e → S false = C * k →
      ∀ (conv : MarkedPath.Converges (CuspPath.paths (r.paths z)) σ S),
        let wet := w.wet_of_labels (r.labels z) conv
        let c := s z
        let _ : DecidableEq b.n := b.I.dec
        let _ : Fintype b.n := b.I.fin
        ∀ (τ : Equiv.Perm b.X) (θ : Circle) (y : Smooth b.n)
          {t : c.T} (m : HyperbolicMarking c.P t) (visit : Visit x.rows wet c.chart m τ θ),
          visit.name = c.name → t ∈ c.fibres →
          y.B = c.chart.B m.atMark → y.F = c.chart.F m.atMark →
          Nonempty (TateVisits (b := b) w (markedAt wet θ)
            x.rows.ρ x.rows.shear τ g y D ε L) := by
  filter_upwards [ok.scalar_visits pitch] with k ready
  intro η J α v r s z x b w a g N h L D ε size depth jets length holes pos test
  intro σ S he hs conv wet c _ _ τ θ y t m visit names member pairing flags
  have clear := ready D depth x.booked w b v.temp x.frame x.weight x.used σ v.P he S hs wet
  have grid := s.grid (N := N) (fun i => (ok.scalarWeight i).trans_lt size) z
  have cj : w.C ≤ bounds.jets :=
    (congrArg (fun u : CuspRoute Unit => u.C) x.used.1.symm).trans_le (ok.jets.1 x.booked)
  have steps : w.r.n ≤ bounds.edges :=
    (congrArg (fun u : CuspRoute Unit => u.r.n) x.used.1.symm).trans_le (ok.edges.1 x.booked)
  have count : 2 * w.r.n + 1 ≤ L :=
    le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 steps) 1) length
  unfold TateVisits
  rw [pairing, flags]
  exact c.shifted visit names member grid clear (test _) holes pos
    ((Nat.cast_le.mpr cj).trans jets) count

end SectionConjecture.LogBound.TorusSelection.Coverage
end
