import SectionConjecture.LogBound.SeedEstimates.TransportedTicket
import SectionConjecture.LogBound.SeedEstimates.PricedBins
import SectionConjecture.LogBound.TorusLevels.IssuePrices

/-!
# One registered change per occupied bin

Trmark 189–220 and trwindow 92–116. Use the price of the issued rows.
Read the actual formal marking on each of their occupied bins and
retain the source of each change through the diagonal comparison.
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



variable (i : ∀ b g h, Wire.Ticket (LetterTable.write (w b g h) (a b g h).rows))
    {k : ℝ} {fuel : ThermalData k} {temp : Therm} (W : GridW fuel temp)
    (D : ℝ) (L : ℕ) (diag : Marks ι R)

/-- Before transporting to the central frame, keep the given Test A
diagonal, the full payment and the frame of each intermediate grade. -/
def RegisteredRow (b : B) (g : Bin R b) (h : Occupied p b g)
    (d₀ d : GL (ι b) ℤ_[2]) (y : Spin → Smooth (ι b)) : Prop :=
    (∃ (wet : (w b g h).Wet)
       (x : FrameCover.Crossing (a b g h) wet W D (fun θ => diag θ b g.r g.g)),
      x.Registered (i b g h) (d₀) (d)) ∧
    (∀ θ, (y θ).Regular ∧ (y θ).B.L < N) ∧
    (∀ θ, dist (recenter (diag θ b g.r g.g) W g.r)
      (recenter (y θ) W g.r) ≤ 4 * Real.exp (-k/4)) ∧
    ∀ wet, let x := placed (d₀ * d) ∘ y
      (LetterTable.letters (w b g h) (a b g h).rows).TourAt wet k temp.width D L bound N x
        (fun θ => (labels (x θ) g.r).toEquiv) (fun θ =>
          ChartStart (ι := ι) (Tag := fun b => (F b).Tag) (T := fun j => (F j.1).T)
            (P := fun j => (F j.1).P) (β := fun j => (F j.1).G.block)
            (chart₀) (open₀) b (x θ))

set_option maxHeartbeats 400000 in
/-- Check the change of frame on the very crossing used for payment.
The test may depend on the occupied bin and the original return.
This keeps the measured matrices in the placement and price. -/
theorem priced_registered_at [OriginalSpaceLaws] [Arena.Facts]
    [∀ b g h, IsDomain (w b g h).S.A]
    (r : WireLimits) {bill : WireCost} {η G A J err : ℝ} {holes d : ℕ}
    (price : Paired.PricedEntry ι bill η G A J err r.D r.H r.u r.t r.C r.m r.n₀ r.C₀
      holes d fuel.c.fuel)
    (issue : ∀ b g occ, (w b g occ).Issued k r.D r.H r.u r.t r.C r.m r.n₀ r.C₀)
    (card : ∀ b g occ, (w b g occ).S.C.holes.card ≤ holes)
    (jets : ∀ b g occ, 1 ≤ (w b g occ).C)
    (charge : r.C ≤ D) (size : (r.C₀ : ℝ) ≤ D) (len : 2 * r.n₀ + 1 ≤ L)
    (small : Real.exp (-k / 4) ≤ 1/8)
    (test : ∀ b (g : Bin R b), Occupied p b g → GL (ι b) ℤ_[2] → Prop)
    (travel : ∀ b g occ, (w b g occ).Room → ∀ wet : (w b g occ).Wet,
      ∃ x : FrameCover.Crossing (a b g occ) wet W D (fun θ => diag θ b g.r g.g),
        Real.exp (-(k ^ r.t)) ≤ x.atEnd.δ ∧ 4 * Real.exp (-(r.u * k)) ≤ x.r₀ ∧
        ∀ d₀ d, x.Registered (i b g occ) d₀ d → test b g occ d₀) :
    PricedRim (rowFamily (ι := ι) p (written₀) (letters₀)) bill k η G A J r.C d ∧
    ∃ (d₀ d : ∀ b (g : Bin R b), Occupied p b g → GL (ι b) ℤ_[2])
      (y : ∀ b (g : Bin R b), Occupied p b g → Spin → Smooth (ι b)),
      ∀ b g h, RegisteredRow p F w a i W D L diag b g h (d₀ b g h) (d b g h) (y b g h) ∧
        test b g h (d₀ b g h) := by
  have priced := rowFamily.room_of_price (ι := ι) p (written₀) (letters₀) price
    (fun b g occ => LetterTable.issued _ _ (issue b g occ)) card
  refine ⟨priced.1, ?_⟩
  have pay (b) (g : Bin R b) (h : Occupied p b g) :
      ∃ d₀ d y, RegisteredRow p F w a i W D L diag b g h d₀ d y ∧ test b g h d₀ := by
    obtain ⟨room, wet⟩ := priced.2 b g h
    obtain ⟨x, sample, cut, passes⟩ := travel b g h room wet
    obtain ⟨D', y, src, fit, close, tour⟩ :=
      x.pay_source room (issue b g h) fuel.c.fuel.k_one small sample cut charge
        (jets b g h) size len
        (fun v => ChartStart (ι := ι) (Tag := fun b => (F b).Tag) (T := fun j => (F j.1).T)
          (P := fun j => (F j.1).P) (β := fun j => (F j.1).G.block)
          (chart₀) (open₀) b v)
        (fun tag y mem v hv hf => ⟨tag, y, mem, rfl, rfl, hv, hf⟩)
    obtain ⟨d₀, d, same, product, _⟩ := x.register (i b g h) D' src
    refine ⟨d₀, d, y, ⟨⟨wet, x, same⟩, fit, close, ?_⟩, passes d₀ d same⟩
    rw [product]
    exact tour
  choose d₀ d y ok using pay
  exact ⟨d₀, d, y, ok⟩

set_option maxHeartbeats 400000 in
/-- The price is applied before the pointwise comparisons. The same
assignment of letters is used in the returned rim and in every tour,
including the slot of a grade of length zero. -/
theorem priced_registered_rows [OriginalSpaceLaws] [Arena.Facts]
    [∀ b g h, IsDomain (w b g h).S.A]
    (r : WireLimits) {bill : WireCost} {η G A J err : ℝ} {holes d : ℕ}
    (price : Paired.PricedEntry ι bill η G A J err r.D r.H r.u r.t r.C r.m r.n₀ r.C₀
      holes d fuel.c.fuel)
    (issue : ∀ b g occ, (w b g occ).Issued k r.D r.H r.u r.t r.C r.m r.n₀ r.C₀)
    (card : ∀ b g occ, (w b g occ).S.C.holes.card ≤ holes)
    (jets : ∀ b g occ, 1 ≤ (w b g occ).C)
    (charge : r.C ≤ D) (size : (r.C₀ : ℝ) ≤ D) (len : 2 * r.n₀ + 1 ≤ L)
    (small : Real.exp (-k / 4) ≤ 1/8)
    (travel : ∀ b g occ, (w b g occ).Room → ∀ wet : (w b g occ).Wet,
      ∃ x : FrameCover.Crossing (a b g occ) wet W D (fun θ => diag θ b g.r g.g),
        Real.exp (-(k ^ r.t)) ≤ x.atEnd.δ ∧ 4 * Real.exp (-(r.u * k)) ≤ x.r₀) :
    PricedRim (rowFamily (ι := ι) p (written₀) (letters₀)) bill k η G A J r.C d ∧
    ∃ (d₀ d : ∀ b (g : Bin R b), Occupied p b g → GL (ι b) ℤ_[2])
      (y : ∀ b (g : Bin R b), Occupied p b g → Spin → Smooth (ι b)),
      ∀ b g h, RegisteredRow p F w a i W D L diag b g h (d₀ b g h) (d b g h) (y b g h) := by
  obtain ⟨cost, d₀, d, y, ok⟩ := priced_registered_at p F w a i W D L diag r
    price issue card jets charge size len small (fun _ _ _ _ => True) (by
      intro b g occ room wet
      obtain ⟨x, sample, cut⟩ := travel b g occ room wet
      exact ⟨x, sample, cut, fun _ _ _ => trivial⟩)
  exact ⟨cost, d₀, d, y, fun b g h => (ok b g h).1⟩

end SectionConjecture.LogBound.SeedEstimates.ArchSlice
