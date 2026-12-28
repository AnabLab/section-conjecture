import SectionConjecture.LogBound.SeedEstimates.FrameVisits
import SectionConjecture.LogBound.SeedEstimates.SeedTicket

/-!
# Home and ticket of the same paid crossing

Trwindow 92–116 and trmark 189–220. Compare the central mark with
the very home used to pay the wire. Act on the diagonal and its paid
approximation by the same right change. This preserves the distance
and gives the original placed flags in the issued tours.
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

local instance transportedDigit : Digit := ⟨2, Nat.prime_two⟩

namespace FrameCover
variable [Tangent.Current] {I : Type} [Fintype I] [DecidableEq I] {N bound : ℕ} {F : FrameCover I N bound}
    {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ} {K : Region}
    {w : Wire ⟨FI.of I, K⟩ ℓ σ}


variable {a : TablePoint F.G w} {wet : w.Wet} {k : ℝ} {fuel : ThermalData k}
    {temp : Therm} {W : GridW fuel temp} {D : ℝ} {diag : Spin → Smooth I}

local notation "wire₀" => LetterTable.write w a.rows
local notation "prog₀" => LetterTable.program w a.rows

/-- All three points are on the original ticket torsor. The shift,
the lift from the central mark to the home and the payment are
compared with the one source of this table. -/
def Crossing.Registered (x : Crossing a wet W D diag) (i : Wire.Ticket (wire₀))
    (d₀ d : GL I ℤ_[2]) : Prop :=
  ∃ shift : w.M.G, Nomination (O := withArcs F.O x.atEnd.α) (A₀ := onArcs F.A x.atEnd.α)
    (w := wire₀) (F.G.on_arcs x.atEnd.α).full F.G.cusp (prog₀) a.table.base.toRingHom
    a.table.read.toRingHom a.table.deck.toMonoidHom (RingHom.id ℂ)
    (x.atEnd.χ.comp x.atEnd.ev) shift ∧
    (∃ g, w.M.F.push g i.central.1 = w.M.F.push shift (w.γ 0).1 ∧
      shift = g * (show w.M.G from i.step) ∧ reduceP K d₀ = a.rows.down g) ∧
    reduceP K (d₀ * d) = a.rows.down shift ∧
    reduceP K d₀ * i.matrix (prog₀) = a.rows.down shift ∧
    reduceP K d = i.matrix (prog₀)

theorem Crossing.register (x : Crossing a wet W D diag) (i : Wire.Ticket (wire₀))
    (D' : GL I ℤ_[2]) (src : a.AtSource x.atEnd.α (x.atEnd.χ.comp x.atEnd.ev) D') :
    ∃ d₀ d, x.Registered i d₀ d ∧ d₀ * d = D' ∧
      ∀ z : Smooth I, placed d (placed d₀ z) = placed D' z := by
  obtain ⟨shift, nom, red⟩ := src
  have lift : ∃ t : w.M.MixedMarking w.U, w.M.F.push shift (w.γ 0).1 = t.1 := by
    obtain ⟨_, _, _, _, _, M, _, _, _, _, _, _, _, _, eq, _⟩ := nom
    exact ⟨⟨M.marking, M.isMixed⟩, eq⟩
  obtain ⟨t, push⟩ := lift
  obtain ⟨g, d₀, d, hg, order, high, product, home, low, place⟩ :=
    i.compare (prog₀) (t := t) (shift := shift) push D' red
  exact ⟨d₀, d, ⟨shift, nom, ⟨g, hg.trans push.symm, order, high⟩,
    (congrArg (reduceP K) product).trans red, home, low⟩, product, place⟩

variable {H H₀ u₀ t₀ C₁ : ℝ} {L m n₀ C₀ : ℕ}

set_option maxHeartbeats 400000 in
/-- The actual diagonal hit of this crossing is transported to the
central frame at every angle. The approximation is transported too.
The measured matrix remains in the placement of the paid flags. -/
theorem Crossing.pay_ticket [IsDomain w.S.A] (x : Crossing a wet W D diag)
    (i : Wire.Ticket (wire₀))
    (room : w.Room) (issued : w.Issued k H H₀ u₀ t₀ C₁ m n₀ C₀)
    (scale : 1 ≤ k) (small : Real.exp (-k / 4) ≤ 1/8)
    (sample : Real.exp (-(k ^ t₀)) ≤ x.atEnd.δ) (cut : 4 * Real.exp (-(u₀ * k)) ≤ x.r₀)
    (charge : C₁ ≤ D) (jets : 1 ≤ w.C) (size : (C₀ : ℝ) ≤ D) (len : 2 * n₀ + 1 ≤ L)
    (initial : Smooth I → TopologicalSpace.Opens ℂ → ℂ → Prop)
    (entry : ∀ j y, F.P.base y ∈ F.V j → ∀ v : Smooth I,
      v.B = F.G.chart.B y → v.F = F.G.chart.F y → initial v (F.P.U (F.P.base y)) (F.P.z y)) :
    ∃ (d₀ d : GL I ℤ_[2]) (v : Spin → Smooth I),
      x.Registered i d₀ d ∧
      (∀ z, (v z).Regular ∧ (v z).B.L < N) ∧
      (∀ z, dist (recenter (placed d₀ (diag z)) W K) (recenter (v z) W K) ≤ 4 * Real.exp (-k/4)) ∧
      ∀ ω, let y := placed d ∘ v
        (LetterTable.letters w a.rows).TourAt ω k temp.width D L bound N y
          (fun θ => (labels (y θ) K).toEquiv) (fun θ => initial (y θ)) := by
  obtain ⟨D', v, src, fits, close, tour⟩ :=
    x.pay_source room issued scale small sample cut charge jets size len initial entry
  obtain ⟨d₀, d, reg, _, change⟩ := x.register i D' src
  refine ⟨d₀, d, placed d₀ ∘ v, reg, fun z =>
    ⟨placed_regular _ _ (fits z).1, (fits z).2⟩, ?_, ?_⟩
  · intro z
    rw [Function.comp_apply, placed_dist]
    exact close z
  · rw [show placed d ∘ (placed d₀ ∘ v) = placed D' ∘ v from funext fun z => change (v z)]
    exact tour

end FrameCover
end SectionConjecture.LogBound.SeedEstimates.RootedSweep
