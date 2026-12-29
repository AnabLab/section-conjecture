import SectionConjecture.LogBound.SeedEstimates.RegisteredRows
import SectionConjecture.LogBound.SeedEstimates.TicketData
import SectionConjecture.LogBound.SeedEstimates.CuspPhase

/-!
# The paid rows and the central comparisons for a single page

Trmark 189–220, 370–395 and trwindow 92–116. Pay every occupied
bin of the issued plan, using one price. The central comparison
is tested only at the seats and the grade of the page. Repeated
seats retain the same measured change of frame.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.TicketTable

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds HodgeBounds Transport PeriodCalibration MarkedCharts
open DiagramBounds FourierGates VolumeComparison Puiseux MovingGates
open Schanuel Presentation CAT Circuit Seating Arena SeedCompilation
open HodgeState Wire.Letters Matrix Construction Schanuel.ThermalPrice RootedSweep
open scoped Grid Alphabet UpperHalfPlane

variable [Tangent.Current] {B : Type} [Fintype B]
    {ι : B → Type} [∀ b, DecidableEq (ι b)] [∀ b, Fintype (ι b)]
    {R : B → ℕ → Type} {n : ℕ} {p : Plan R n}
    {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ}
    {N bound : ℕ} {F : ∀ b, FrameCover (ι b) N bound}
    (s : TicketTable F p ℓ σ)
    {k : ℝ} {fuel : ThermalData k} {temp : Therm} (W : GridW fuel temp)
    (D : ℝ) (L : ℕ) (diag : Marks ι R)

set_option maxHeartbeats 400000 in
/-- A comparison on the actual crossing suffices for the two
simultaneous inputs to `M5.paid_prepared`. The central change is
the one used to compute the direct grades. -/
theorem rows_at_seats [OriginalSpaceLaws] [Arena.Facts]
    [∀ b g h, IsDomain (s.wire b g h).S.A]
    (r : WireLimits) {bill : WireCost} {η G A J err : ℝ} {holes d : ℕ}
    (price : Paired.PricedEntry ι bill η G A J err r.D r.H r.u r.t r.C r.m r.n₀ r.C₀
      holes d fuel.c.fuel)
    (issue : ∀ b g occ, (s.wire b g occ).Issued k r.D r.H r.u r.t r.C r.m r.n₀ r.C₀)
    (card : ∀ b g occ, (s.wire b g occ).S.C.holes.card ≤ holes)
    (jets : ∀ b g occ, 1 ≤ (s.wire b g occ).C)
    (charge : r.C ≤ D) (size : (r.C₀ : ℝ) ≤ D) (len : 2 * r.n₀ + 1 ≤ L)
    (small : Real.exp (-k / 4) ≤ 1/8)
    {Λ : Type*} (seat : Λ → B) (K : Region) (pick : ∀ b, R b K.len)
    (turn : ∀ b, GL (ι b) ℤ_[2])
    (home central : ∀ b, ℂ → ℝ → Smooth (ι b))
    (atSeat : ∀ z : ℂ, ‖z‖ = Real.exp (-ℓ.S true) → ∀ α ∈ Set.range (M5.rootAngle ℓ),
      ∀ l, central (seat l) z α = placed (turn (seat l)) (home (seat l) z α))
    (travel : ∀ b g occ, (s.wire b g occ).Room → ∀ wet : (s.wire b g occ).Wet,
      ∃ x : FrameCover.Crossing (s.point b g occ) wet W D (fun θ => diag θ b g.r g.g),
        Real.exp (-(k ^ r.t)) ≤ x.atEnd.δ ∧ 4 * Real.exp (-(r.u * k)) ≤ x.r₀ ∧
        ∀ d₀ d, x.Registered (s.ticket b g occ) d₀ d →
          b ∈ Set.range seat → g = ⟨K, pick b⟩ → ∀ v,
          recenter (placed (turn b) v) W g.r = recenter (placed d₀ v) W g.r) :
    PricedRim s.rows bill k η G A J r.C d ∧
    ∃ (d₀ d : ∀ b (g : Bin R b), Occupied p b g → GL (ι b) ℤ_[2])
      (y : ∀ b (g : Bin R b), Occupied p b g → Spin → Smooth (ι b)),
      (∀ b g h, RegisteredRow p F s.wire s.point s.ticket W D L diag b g h
        (d₀ b g h) (d b g h) (y b g h)) ∧
      ∀ z : ℂ, ‖z‖ = Real.exp (-ℓ.S true) → ∀ α ∈ Set.range (M5.rootAngle ℓ),
        ∀ l, let b := seat l
          ∀ h : Occupied p b ⟨K, pick b⟩,
            recenter (central b z α) W K =
              recenter (placed (d₀ b ⟨K, pick b⟩ h) (home b z α)) W K := by
  let test := fun b (g : Bin R b) (_ : Occupied p b g) (c : GL (ι b) ℤ_[2]) =>
    b ∈ Set.range seat → g = ⟨K, pick b⟩ → ∀ v,
      recenter (placed (turn b) v) W g.r = recenter (placed c v) W g.r
  obtain ⟨rim, d₀, d₁, y, ok⟩ := priced_registered_at p F s.wire s.point s.ticket W D L
    diag r price issue card jets charge size len small test travel
  refine ⟨rim, d₀, d₁, y, fun b g h => (ok b g h).1, ?_⟩
  intro z hz α hα l b h
  dsimp only [b]
  rw [atSeat z hz α hα l]
  exact (ok (seat l) ⟨K, pick (seat l)⟩ h).2 ⟨l, rfl⟩ rfl _

end SectionConjecture.LogBound.SeedEstimates.ArchSlice.TicketTable
