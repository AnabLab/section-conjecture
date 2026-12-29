import SectionConjecture.LogBound.TorusSelection.ScalarSupport

/-!
# Scalar visits on the booked chart

Trcal 114–124, 194–232. Take the clearance event once for the whole
schedule. Each measured mark uses the chart, column names and weight
of its own source, with the pairing test at that mark.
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
open ArchSlice.Wire ArchSlice.Wire.Letters MovingGates.Vertical
open BoundaryCosts.Physical ShearCalibration CuspRoute
open scoped Grid Alphabet UpperHalfPlane Classical

variable {T : ScheduleTemplates} {bounds : ScheduleBounds} {loss : ℕ} {width : ℝ}

/-- Take the threshold before specifying the physical route, embedding,
pool or phase. The radius uses the frame charged at the selected index. -/
theorem ScheduleOK.scalar_visits (ok : ScheduleOK T loss width bounds)
    {C : ℝ} (pitch : 0 < C) :
    ∀ᶠ k : ℝ in atTop, ∀ D ≥ max C bounds.scalarRadius,
      ∀ (i : T.Scalar) (w : CuspRoute Unit) (b : TensorBand) (temp : Therm)
        (M : ℝ) (weight : ℕ), (T.scalar i).Used w b temp M weight →
      ∀ (σ : qbar →+* ℂ) (Q : Pool), Q.e = w.M.e →
      ∀ (S : Bool → ℝ), S false = C * k →
      ∀ (wet : ∀ (θ : Circle) j f,
        Absolute σ (Q.tint S (pair 1 θ) ∘ cuspSlot) (w.fibre j f)),
        w.Stops ∧ Cleared wet k D ∧ radius b.I temp.width M ≤ D := by
  obtain ⟨δ, pos, covered⟩ := ok.scalarRadius.2
  filter_upwards [uniform_clearance (R := bounds.scalarRadius) pos pitch] with k clear
  intro D hD i w b temp M weight used σ Q he S hs wet
  obtain ⟨st, gap, size⟩ := Template.at_issue (covered i) used
  exact ⟨st, clear D hD w σ st (gap σ) Q he S hs wet, size.trans (le_max_right _ _ |>.trans hD)⟩

namespace ScheduleTemplates

variable {b : TensorBand} {w : CuspRoute Unit} {σ : qbar →+* ℂ}
    {Q : Pool} {S : Bool → ℝ} {k D ε M : ℝ} {L h N weight : ℕ}
    {a : ThermalData k} {temp : Therm} {W : GridW a temp}
    {r : Rows b w} {τ : Equiv.Perm b.X} {θ : Circle}
    {wet : ∀ (θ : Circle) j f, Absolute σ (Q.tint S (pair 1 θ) ∘ cuspSlot) (w.fibre j f)}

/-- Obtain the shifted period trip at the original grid. The bound
on the actual pairing at the mark uses the booked probe, and the frame
inequality at each insertion uses the booked column there. -/
theorem ScalarChart.shifted (c : ScalarChart b M weight) {t : c.T}
    {s : HyperbolicMarking c.P t} (visit : Visit r wet c.chart s τ θ)
    (names : visit.name = c.name) (ht : t ∈ c.fibres)
    (grid : c.InGrid N)
    (clear : w.Stops ∧ Cleared wet k D ∧ radius b.I temp.width M ≤ D)
    (pairing : (c.chart.B s.atMark).L < N → PairingBounds b (c.chart.B s.atMark) W D ε h)
    (holes : w.S.C.holes.card ≤ h) (jets : 1 ≤ w.C) (size : (w.C : ℝ) ≤ D)
    (length : 2*w.r.n+1 ≤ L) :
    Nonempty (w.Shifted (b := b) (markedAt wet θ) r.ρ r.shear τ W
      (c.chart.B s.atMark) (c.chart.F s.atMark) D ε L) := by
  have mark : c.P.base s.atMark ∈ c.fibres := by
    rwa [HyperbolicMarking.atMark, s.loft.base]
  have cost := pairing (grid.2 s.atMark mark)
  refine visit.shifted clear.1 clear.2.1 c.punctured grid.1 cost holes jets size length
    ?_ clear.2.2
  intro x hx base
  rw [names]
  exact c.columns x hx (base.symm ▸ ht)

end ScheduleTemplates
end SectionConjecture.LogBound.TorusSelection.Coverage
end
