import SectionConjecture.LogBound.SeedEstimates.TrackedTurn
import SectionConjecture.LogBound.SeedEstimates.RegisteredRows

/-!
# A single payment on the observed table

Trmark 194–212, 370–395 and trwindow 92–116. Only the occupied
seats on the issued page need a comparison with its central grade.
Every occupied bin, including those off the page, keeps its full tour.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds HodgeBounds Transport PeriodCalibration MarkedCharts
open DiagramBounds FourierGates VolumeComparison Puiseux MovingGates
open Schanuel Presentation CAT Circuit Seating Arena SeedCompilation
open HodgeState Wire.Letters Matrix Construction Schanuel.ThermalPrice RootedSweep
open scoped Grid Alphabet UpperHalfPlane
open Availability MarkedSystems CircleSeed.GeometricTree.Ordinary

variable [Tangent.Current] {B : Type} [Fintype B]
    {ι : B → Type} [∀ b, DecidableEq (ι b)] [∀ b, Fintype (ι b)]
    {R : B → ℕ → Type} {n : ℕ} (p : Plan R n)
    {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ}
    {N bound : ℕ} (F : ∀ b, FrameCover (ι b) N bound)
    (w : ∀ b (g : Bin R b), Occupied p b g → Wire ⟨Groups.FI.of (ι b), g.r⟩ ℓ σ)
    (a : ∀ b g h, TablePoint (F b).G (w b g h))

variable (i : ∀ b g h, Wire.Ticket (LetterTable.write (w b g h) (a b g h).rows))
    {k : ℝ} {fuel : ThermalData k} {temp : Therm} (W : GridW fuel temp)
    (D : ℝ) (L : ℕ) (diag : Marks ι R)

set_option maxHeartbeats 400000 in
/-- At each occupied seat on the page use the nominated opening on the
same row as its tour. The right factor of the measured placement is
preserved even though the comparison only uses the left factor. -/
theorem paid_marked_rows [OriginalSpaceLaws] [Arena.Facts]
    [∀ b g h, IsDomain (w b g h).S.A]
    (r : WireLimits) {bill : WireCost} {η G A J err : ℝ} {holes d : ℕ}
    (price : Paired.PricedEntry ι bill η G A J err r.D r.H r.u r.t r.C r.m r.n₀ r.C₀
      holes d fuel.c.fuel)
    (issue : ∀ b g occ, (w b g occ).Issued k r.D r.H r.u r.t r.C r.m r.n₀ r.C₀)
    (card : ∀ b g occ, (w b g occ).S.C.holes.card ≤ holes)
    (jets : ∀ b g occ, 1 ≤ (w b g occ).C)
    (charge : r.C ≤ D) (size : (r.C₀ : ℝ) ≤ D) (len : 2 * r.n₀ + 1 ≤ L)
    (small : Real.exp (-k / 4) ≤ 1/8)
    {H : Hall} {q : EmbeddingReturn H} {σ₀ : qbar →+* ℂ}
    (ext : q.φ.comp σ₀ = σ) {y : H.Mark} (ψ : Path q.y y)
    (seat : ∀ b, Bin R b → Prop)
    (ports : ∀ b g, seat b g → SectionPorts H (F b).O)
    (shot : ∀ b g, seat b g → EmbeddingReturn H → PointComparison (ι b))
    (turn opening change : ∀ b g, seat b g → GL (ι b) ℤ_[2])
    (start : ∀ b g h s, SectionPorts.SeatReturn (F := F b) (ports b g s) q σ₀
      (a b g h) (i b g h) (shot b g s) (turn b g s) (opening b g s) (change b g s))
    (travel : ∀ b g occ, (w b g occ).Room → ∀ wet : (w b g occ).Wet,
      ∃ x : FrameCover.Crossing (a b g occ) wet W D (fun θ => diag θ b g.r g.g),
        Real.exp (-(k ^ r.t)) ≤ x.atEnd.δ ∧ 4 * Real.exp (-(r.u * k)) ≤ x.r₀ ∧
        ∀ s : seat b g, x.Tracks q σ₀ (ports b g s) ψ) :
    ∃ (d₀ d₁ : ∀ b (g : Bin R b), Occupied p b g → GL (ι b) ℤ_[2])
      (paid : ∀ b (g : Bin R b), Occupied p b g → Spin → Smooth (ι b)),
      (∀ b g h, RegisteredRow p F w a i W D L diag b g h
        (d₀ b g h) (d₁ b g h) (paid b g h)) ∧
      ∀ b g h (s : seat b g) (v : Smooth (ι b)),
        recenter (placed (turn b g s * (change b g s * opening b g s)⁻¹) v) W g.r = recenter (placed (d₀ b g h) v) W g.r := by
  obtain ⟨_, d₀, d₁, paid, good⟩ := priced_registered_at p F w a i W D L diag r
    price issue card jets charge size len small
    (fun b g _ c => ∀ (s : seat b g) (v : Smooth (ι b)),
      recenter (placed (turn b g s * (change b g s * opening b g s)⁻¹) v) W g.r = recenter (placed c v) W g.r) (by
        intro b g occ room wet
        obtain ⟨x, sample, cut, path⟩ := travel b g occ room wet
        exact ⟨x, sample, cut, fun _ _ reg s =>
          reg.at_turn room ext (start b g occ s) (path s)⟩)
  exact ⟨d₀, d₁, paid, fun b g h => (good b g h).1, fun b g h => (good b g h).2⟩

end SectionConjecture.LogBound.SeedEstimates.ArchSlice
end
