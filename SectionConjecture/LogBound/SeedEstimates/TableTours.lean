import SectionConjecture.LogBound.SeedEstimates.FrameVisits
import SectionConjecture.LogBound.SeedEstimates.PricedBins
import SectionConjecture.LogBound.TorusLevels.IssuePrices

/-!
# Pay the issued bins of the measured roster

Trmark 155–220 and trcal 114–189, 207–312. The table supplies
both permutations before pricing. Its geometric motion can use
the convergence obtained from that very price. Nothing is issued
at an unoccupied bin.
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

variable [Tangent.Current] {B : Type} [Fintype B]
    {ι : B → Type} [∀ b, DecidableEq (ι b)] [∀ b, Fintype (ι b)]
    {R : B → ℕ → Type} {n : ℕ} (p : Plan R n)
    {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ}
    {N bound : ℕ} (F : ∀ b, FrameCover (ι b) N bound)
    (w : ∀ b (g : Bin R b), Occupied p b g → Wire ⟨Groups.FI.of (ι b), g.r⟩ ℓ σ)
    (a : ∀ b g h, TablePoint (F b).G (w b g h))

local notation "tags₀" => Σ b, FrameCover.Tag (F b)
local notation "chart₀" => fun j : tags₀ => NamedFrame.chart (FrameCover.G (F (Sigma.fst j)))
local notation "open₀" => fun j : tags₀ => FrameCover.V (F (Sigma.fst j)) (Sigma.snd j)
local notation "written₀" => fun b g h => LetterTable.write (w b g h) (TablePoint.rows (a b g h))
local notation "letters₀" => fun b g h => LetterTable.letters (w b g h) (TablePoint.rows (a b g h))

set_option maxHeartbeats 400000 in
/-- The price is applied before the pointwise comparisons. The same
assignment of letters is used in the returned rim and in every tour,
including the slot of a grade of length zero. -/
theorem priced_table_tours [OriginalSpaceLaws] [Arena.Facts]
    [∀ b g h, IsDomain (w b g h).S.A]
    {k : ℝ} {fuel : ThermalData k} {temp : Therm} (W : GridW fuel temp)
    (r : WireLimits) {bill : WireCost} {η G A J err D : ℝ} {holes d L : ℕ}
    (price : Paired.PricedEntry ι bill η G A J err r.D r.H r.u r.t r.C r.m r.n₀ r.C₀
      holes d fuel.c.fuel)
    (issue : ∀ b g occ, (w b g occ).Issued k r.D r.H r.u r.t r.C r.m r.n₀ r.C₀)
    (card : ∀ b g occ, (w b g occ).S.C.holes.card ≤ holes)
    (jets : ∀ b g occ, 1 ≤ (w b g occ).C)
    (charge : r.C ≤ D) (size : (r.C₀ : ℝ) ≤ D) (len : 2 * r.n₀ + 1 ≤ L)
    (small : Real.exp (-k / 4) ≤ 1/8) (direct : Marks ι R)
    (travel : ∀ b g occ, (w b g occ).Room → ∀ wet : (w b g occ).Wet,
      ∃ x : FrameCover.Crossing (a b g occ) wet W D (fun θ => direct θ b g.r g.g),
        Real.exp (-(k ^ r.t)) ≤ x.atEnd.δ ∧ 4 * Real.exp (-(r.u * k)) ≤ x.r₀) :
    PricedRim (rowFamily (ι := ι) p (written₀) (letters₀)) bill k η G A J r.C d ∧
    BinTours (ι := ι) (Tag := fun b => (F b).Tag) (T := fun j => (F j.1).T)
      (P := fun j => (F j.1).P) (β := fun j => (F j.1).G.block)
      p (written₀) (letters₀) W (chart₀) (open₀) D L bound N direct := by
  have priced := rowFamily.room_of_price (ι := ι) p (written₀) (letters₀) price
    (fun b g occ => LetterTable.issued _ _ (issue b g occ)) card
  refine ⟨priced.1, ?_⟩
  intro b g occ
  obtain ⟨room, wet⟩ := priced.2 b g occ
  obtain ⟨x, sampled, cut⟩ := travel b g occ room wet
  refine x.pay room (issue b g occ) fuel.c.fuel.k_one small sampled cut charge
    (jets b g occ) size len _ ?_
  intro tag y mem v hv hf
  exact ⟨tag, y, mem, rfl, rfl, hv, hf⟩

end SectionConjecture.LogBound.SeedEstimates.ArchSlice
