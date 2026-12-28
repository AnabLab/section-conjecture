import SectionConjecture.LogBound.SeedEstimates.TransportedTicket
import SectionConjecture.LogBound.SeedEstimates.PlacedRecenter

/-!
# Reading the central grade at the paid crossing

Trmark 189–220 and trwindow 92–116. Identify the reduction at the
given return before forgetting the crossing used to pay the row.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.RootedSweep

open OAI.AlgebraicGeometry.ZilberPink Transport Availability
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds MarkedSystems Groups Matrix
open Transport.PeriodCalibration MarkedCharts HallFrames GeneratingLine
open ArchSlice DiagramBounds FourierGates VolumeComparison Puiseux MovingGates Specialize
open scoped Grid Alphabet
open Transport.Transit PuiseuxBounds TraceCharts LocalSplitting RoomCap Polynomial Metric
open SectionConjecture.LogBound.LegendreBlock
open Wire Wire.ReferenceFeet Wire.Letters HodgeState

local instance readingDigit : Digit := ⟨2, Nat.prime_two⟩

namespace FrameCover
variable [Tangent.Current] {I : Type} [Fintype I] [DecidableEq I] {N bound : ℕ} {F : FrameCover I N bound}
    {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ} {K : Region}
    {w : Wire ⟨FI.of I, K⟩ ℓ σ}


variable {a : TablePoint F.G w} {wet : w.Wet} {k : ℝ} {fuel : ThermalData k}
    {temp : Therm} {W : GridW fuel temp} {D : ℝ} {diag : Spin → Smooth I}

local notation "wire₀" => LetterTable.write w a.rows
local notation "prog₀" => LetterTable.program w a.rows

/-- The issued central grade agrees with the paid reading if the
home comparison holds for the nomination returned at this endpoint. -/
theorem Crossing.Registered.recenter_at {x : Crossing a wet W D diag}
    {i : Wire.Ticket (wire₀)} {d₀ d : GL I ℤ_[2]} (h : x.Registered i d₀ d)
    (c : GL I ℤ_[2])
    (compare : ∀ shift, Nomination (O := withArcs F.O x.atEnd.α) (A₀ := onArcs F.A x.atEnd.α)
    (w := wire₀) (F.G.on_arcs x.atEnd.α).full F.G.cusp (prog₀) a.table.base.toRingHom
    a.table.read.toRingHom a.table.deck.toMonoidHom (RingHom.id ℂ)
    (x.atEnd.χ.comp x.atEnd.ev) shift →
      reduceP K c * i.matrix (prog₀) = a.rows.down shift)
    {u v : Smooth I} (placed_eq : u = placed c v) :
    recenter u W K = recenter (placed d₀ v) W K := by
  obtain ⟨shift, nom, _, _, home, _⟩ := h
  rw [placed_eq]
  exact placed_recenter W K (mul_right_cancel ((compare shift nom).trans home.symm)) v

end FrameCover
end SectionConjecture.LogBound.SeedEstimates.RootedSweep
