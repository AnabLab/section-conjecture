import SectionConjecture.LogBound.SeedEstimates.TransportedTicket

/-!
# Reading a paid crossing at its issued finite level

Trmark 189–220 and 298–332. After the crossing has supplied its own
source, a candidate for Test A can be compared in the original finite
tower. Its pairing and flag, together with the transition after
reduction, suffice for the price. The tour still uses the integral
correction measured at that crossing.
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

local instance reducedCrossingDigit : Digit := ⟨2, Nat.prime_two⟩

namespace FrameCover
variable [Tangent.Current] {I : Type} [Fintype I] [DecidableEq I] {N bound : ℕ} {F : FrameCover I N bound}
    {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ} {K : Region}
    {w : Wire ⟨FI.of I, K⟩ ℓ σ}

variable {a : TablePoint F.G w} {wet : w.Wet} {k : ℝ} {fuel : ThermalData k}
    {temp : Therm} {W : GridW fuel temp} {D : ℝ} {diag : Spin → Smooth I}

local notation "wire₀" => LetterTable.write w a.rows
local notation "prog₀" => LetterTable.program w a.rows

/-- Comparing the integral matrices only at level `K` suffices for
the reading. In particular the result is independent of any lift of
the finite change of home. -/
theorem recenter_eq_of_reduction (W : GridW fuel temp) (K : Region) {x y : Smooth I}
    (pairing : x.B = y.B) (flag : x.F = y.F)
    (matrix : reduceP K x.moveZ = reduceP K y.moveZ) :
    recenter x W K = recenter y W K := by
  have perm : renameP K x.moveZ⁻¹ = renameP K y.moveZ⁻¹ := by
    unfold renameP
    rw [map_inv, map_inv, matrix]
  simp only [recenter, Smooth.rawSong, perm, Smooth.roll, pairing, flag]

/-- The finite equation compares the two routes from the diagonal
to the original ticket. It can be checked independently for each
angle, with the shift supplied by this very nomination. -/
theorem recenter_at_ticket (W : GridW fuel temp) (K : Region)
    (u t : GL I (Word K)) (d₀ : GL I ℤ_[2])
    (home : reduceP K d₀ * t = u) {x y : Smooth I}
    (pairing : x.B = y.B) (flag : x.F = y.F)
    (matrix : reduceP K x.moveZ * t = reduceP K y.moveZ * u) :
    recenter x W K = recenter (placed d₀ y) W K := by
  refine recenter_eq_of_reduction W K (x := x) (y := placed d₀ y) pairing flag ?_
  rw [placed_move, map_mul]
  rw [← home, ← mul_assoc] at matrix
  exact mul_right_cancel matrix

variable {H H₀ u₀ t₀ C₁ : ℝ} {L m n₀ C₀ : ℕ}

set_option maxHeartbeats 400000 in
/-- Choose a single paid tour. Its estimate holds for every reading
that agrees at the finite level of the nominated source. In particular,
the candidate need not be presented by the same integral lift. -/
theorem Crossing.pay_reduced [IsDomain w.S.A] (x : Crossing a wet W D diag)
    (i : Wire.Ticket (wire₀))
    (room : w.Room) (issued : w.Issued k H H₀ u₀ t₀ C₁ m n₀ C₀)
    (scale : 1 ≤ k) (small : Real.exp (-k / 4) ≤ 1/8)
    (sample : Real.exp (-(k ^ t₀)) ≤ x.atEnd.δ) (cut : 4 * Real.exp (-(u₀ * k)) ≤ x.r₀)
    (charge : C₁ ≤ D) (jets : 1 ≤ w.C) (size : (C₀ : ℝ) ≤ D) (len : 2 * n₀ + 1 ≤ L)
    (initial : Smooth I → TopologicalSpace.Opens ℂ → ℂ → Prop)
    (entry : ∀ j y, F.P.base y ∈ F.V j → ∀ v : Smooth I,
      v.B = F.G.chart.B y → v.F = F.G.chart.F y → initial v (F.P.U (F.P.base y)) (F.P.z y)) :
    ∃ shift : w.M.G, Nomination (O := withArcs F.O x.atEnd.α) (A₀ := onArcs F.A x.atEnd.α)
      (w := wire₀) (F.G.on_arcs x.atEnd.α).full F.G.cusp (prog₀) a.table.base.toRingHom
      a.table.read.toRingHom a.table.deck.toMonoidHom (RingHom.id ℂ)
      (x.atEnd.χ.comp x.atEnd.ev) shift ∧
    ∃ (d₀ d : GL I ℤ_[2]) (v : Spin → Smooth I),
      (∃ g, w.M.F.push g i.central.1 = w.M.F.push shift (w.γ 0).1 ∧
        shift = g * (show w.M.G from i.step) ∧ reduceP K d₀ = a.rows.down g) ∧
      reduceP K (d₀ * d) = a.rows.down shift ∧
      reduceP K d₀ * i.matrix (prog₀) = a.rows.down shift ∧
      reduceP K d = i.matrix (prog₀) ∧
      (∀ z, (v z).Regular ∧ (v z).B.L < N) ∧
      (∀ (z : Spin) (y : Smooth I), y.B = (diag z).B → y.F = (diag z).F →
        reduceP K y.moveZ * i.matrix (prog₀) = reduceP K (diag z).moveZ * a.rows.down shift →
        dist (recenter y W K) (recenter (v z) W K) ≤ 4 * Real.exp (-k/4)) ∧
      ∀ ω, let y := placed d ∘ v
        (LetterTable.letters w a.rows).TourAt ω k temp.width D L bound N y
          (fun θ => (labels (y θ) K).toEquiv) (fun θ => initial (y θ)) := by
  obtain ⟨d₀, d, v, registered, fits, close, tour⟩ :=
    x.pay_ticket i room issued scale small sample cut charge jets size len initial entry
  obtain ⟨shift, nom, move, total, home, low⟩ := registered
  refine ⟨shift, nom, d₀, d, v, move, total, home, low, fits, ?_, tour⟩
  intro z y pairing flag matrix
  rw [recenter_at_ticket W K _ _ d₀ home pairing flag matrix]
  exact close z

end FrameCover
end SectionConjecture.LogBound.SeedEstimates.RootedSweep
