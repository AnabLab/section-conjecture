import SectionConjecture.LogBound.SeedEstimates.ReducedCrossing
import SectionConjecture.LogBound.SeedEstimates.TableTours

/-!
# One nominated comparison per occupied bin

Trmark 189–220 and trcal 114–189, 207–312. Fix the ticket before
pricing the roster. At the resulting crossings keep the actual source,
its shift, and the measured tour. The comparison with a candidate row
then involves one finite equation on each of those sources.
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

local instance ticketToursDigit : Digit := ⟨2, Nat.prime_two⟩

namespace FrameCover
variable [Tangent.Current] {I : Type} [Fintype I] [DecidableEq I] {N bound : ℕ} {F : FrameCover I N bound}
    {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ} {K : Region}
    {w : Wire ⟨FI.of I, K⟩ ℓ σ}

variable {a : TablePoint F.G w} {wet : w.Wet} {k : ℝ} {fuel : ThermalData k}
    {temp : Therm} {W : GridW fuel temp} {D : ℝ} {diag : Spin → Smooth I}

local notation "wire₀" => LetterTable.write w a.rows
local notation "prog₀" => LetterTable.program w a.rows

/-- The source belonging to the specified crossing. -/
def Crossing.Nominated (x : Crossing a wet W D diag) (shift : w.M.G) : Prop :=
  Nomination (O := withArcs F.O x.atEnd.α) (A₀ := onArcs F.A x.atEnd.α)
      (w := wire₀) (F.G.on_arcs x.atEnd.α).full F.G.cusp (prog₀) a.table.base.toRingHom
      a.table.read.toRingHom a.table.deck.toMonoidHom (RingHom.id ℂ)
      (x.atEnd.χ.comp x.atEnd.ev) shift

end FrameCover

variable {I : Type} [Fintype I] [DecidableEq I] {N bound : ℕ} {F : FrameCover I N bound}
    {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ} {K : Region}
    {w : Wire ⟨FI.of I, K⟩ ℓ σ} (a : TablePoint F.G w)

/-- Agreement of the diagram at both the geometric and finite levels. -/
def TablePoint.ReadsTicket (i : Wire.Ticket (LetterTable.write w a.rows))
    (shift : w.M.G) (diag direct : Spin → Smooth I) : Prop :=
  ∀ z, (direct z).B = (diag z).B ∧ (direct z).F = (diag z).F ∧
    reduceP K (direct z).moveZ * i.matrix (LetterTable.program w a.rows) =
      reduceP K (diag z).moveZ * a.rows.down shift

/-- A common integral placement only has to be checked once in the
finite group, before the angular readings. -/
theorem TablePoint.readsTicket_of_placed (i : Wire.Ticket (LetterTable.write w a.rows))
    (shift : w.M.G) (diag direct : Spin → Smooth I) (c : GL I ℤ_[2])
    (same : ∀ z, direct z = placed c (diag z))
    (level : reduceP K c * i.matrix (LetterTable.program w a.rows) = a.rows.down shift) :
    a.ReadsTicket i shift diag direct := by
  intro z
  rw [same]
  refine ⟨rfl, rfl, ?_⟩
  rw [placed_move, map_mul, mul_assoc, level]

end SectionConjecture.LogBound.SeedEstimates.RootedSweep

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
local notation "initial₀" => ChartStart (ι := ι) (Tag := fun b => FrameCover.Tag (F b))
  (T := fun j => FrameCover.T (F (Sigma.fst j))) (P := fun j => FrameCover.P (F (Sigma.fst j)))
  (β := fun j => NamedFrame.block (FrameCover.G (F (Sigma.fst j))))
  (chart₀) (open₀)
local notation "written₀" => fun b g h => LetterTable.write (w b g h) (TablePoint.rows (a b g h))
local notation "letters₀" => fun b g h => LetterTable.letters (w b g h) (TablePoint.rows (a b g h))

local notation "program₀" => fun b g h => LetterTable.program (w b g h) (TablePoint.rows (a b g h))

set_option maxHeartbeats 400000 in
/-- The nomination and diagonal in the test below come from the crossing
that paid the tour. A repeated bin uses that same witness at each slot. -/
theorem priced_ticket_tours [OriginalSpaceLaws] [Arena.Facts]
    [∀ b g h, IsDomain (w b g h).S.A]
    {k : ℝ} {fuel : ThermalData k} {temp : Therm} (W : GridW fuel temp)
    (r : WireLimits) {bill : WireCost} {η G A J err D : ℝ} {holes d L : ℕ}
    (price : Paired.PricedEntry ι bill η G A J err r.D r.H r.u r.t r.C r.m r.n₀ r.C₀
      holes d fuel.c.fuel)
    (issue : ∀ b g occ, (w b g occ).Issued k r.D r.H r.u r.t r.C r.m r.n₀ r.C₀)
    (card : ∀ b g occ, (w b g occ).S.C.holes.card ≤ holes)
    (jets : ∀ b g occ, 1 ≤ (w b g occ).C)
    (charge : r.C ≤ D) (size : (r.C₀ : ℝ) ≤ D) (len : 2 * r.n₀ + 1 ≤ L)
    (small : Real.exp (-k / 4) ≤ 1/8)
    (ticket : ∀ b g occ, Wire.Ticket ((written₀) b g occ))
    (travel : ∀ b g occ, (w b g occ).Room → ∀ wet : (w b g occ).Wet,
      ∃ (diag : Spin → Smooth (ι b)) (x : FrameCover.Crossing (a b g occ) wet W D diag),
        Real.exp (-(k ^ r.t)) ≤ x.atEnd.δ ∧ 4 * Real.exp (-(r.u * k)) ≤ x.r₀) :
    PricedRim (rowFamily (ι := ι) p (written₀) (letters₀)) bill k η G A J r.C d ∧
    ∃ (diag : ∀ b g, Occupied p b g → Spin → Smooth (ι b))
      (shift : ∀ b g occ, (w b g occ).M.G),
      (∀ b g occ, ∃ (wet : (w b g occ).Wet)
          (x : FrameCover.Crossing (a b g occ) wet W D (diag b g occ)),
        Real.exp (-(k ^ r.t)) ≤ x.atEnd.δ ∧ 4 * Real.exp (-(r.u * k)) ≤ x.r₀ ∧
        x.Nominated (shift b g occ)) ∧
      ∀ direct : Marks ι R,
      (∀ b g occ, (a b g occ).ReadsTicket (ticket b g occ) (shift b g occ)
        (diag b g occ) (fun θ => direct θ b g.r g.g)) →
      ∀ b g (occ : Occupied p b g),
        ∃ (d : GL (ι b) ℤ_[2]) (paid : Spin → Smooth (ι b)),
          reduceP g.r d = (ticket b g occ).matrix ((program₀) b g occ) ∧
          (∀ θ, (paid θ).Regular ∧ (paid θ).B.L < N) ∧
          (∀ θ, dist (recenter (direct θ b g.r g.g) W g.r) (recenter (paid θ) W g.r) ≤
            4 * Real.exp (-k/4)) ∧
          ∀ wet, let y := placed d ∘ paid
            ((letters₀) b g occ).TourAt wet k temp.width D L bound N y
              (fun θ => (labels (y θ) g.r).toEquiv)
              (fun θ => (initial₀) b (y θ)) := by
  have priced := rowFamily.room_of_price (ι := ι) p (written₀) (letters₀) price
    (fun b g occ => LetterTable.issued _ _ (issue b g occ)) card
  have one (b) (g : Bin R b) (occ : Occupied p b g) :
      ∃ (diag : Spin → Smooth (ι b)) (shift : (w b g occ).M.G),
        (∃ (wet : (w b g occ).Wet) (x : FrameCover.Crossing (a b g occ) wet W D diag),
          Real.exp (-(k ^ r.t)) ≤ x.atEnd.δ ∧ 4 * Real.exp (-(r.u * k)) ≤ x.r₀ ∧
          x.Nominated shift) ∧
        ∀ direct : Spin → Smooth (ι b),
          (a b g occ).ReadsTicket (ticket b g occ) shift diag direct →
        ∃ (d : GL (ι b) ℤ_[2]) (paid : Spin → Smooth (ι b)),
          reduceP g.r d = (ticket b g occ).matrix ((program₀) b g occ) ∧
          (∀ θ, (paid θ).Regular ∧ (paid θ).B.L < N) ∧
          (∀ θ, dist (recenter (direct θ) W g.r) (recenter (paid θ) W g.r) ≤
            4 * Real.exp (-k/4)) ∧
          ∀ wet, let y := placed d ∘ paid
            ((letters₀) b g occ).TourAt wet k temp.width D L bound N y
              (fun θ => (labels (y θ) g.r).toEquiv)
              (fun θ => (initial₀) b (y θ)) := by
    obtain ⟨room, wet⟩ := priced.2 b g occ
    obtain ⟨diag, x, sampled, cut⟩ := travel b g occ room wet
    obtain ⟨shift, nom, d₀, d, paid, _, _, _, red, good, close, tours⟩ :=
      x.pay_reduced (ticket b g occ) room (issue b g occ) fuel.c.fuel.k_one small
        sampled cut charge (jets b g occ) size len (fun v => (initial₀) b v)
        (fun tag y mem v hv hf => ⟨tag, y, mem, rfl, rfl, hv, hf⟩)
    refine ⟨diag, shift, ⟨wet, x, sampled, cut, nom⟩, ?_⟩
    intro direct agree
    refine ⟨d, paid, red, good, ?_, tours⟩
    intro θ
    obtain ⟨pairing, flag, matrix⟩ := agree θ
    exact close θ (direct θ) pairing flag matrix
  choose diag shift source use using one
  exact ⟨priced.1, diag, shift, source, fun direct agree b g occ =>
    use b g occ (fun θ => direct θ b g.r g.g) (agree b g occ)⟩

end SectionConjecture.LogBound.SeedEstimates.ArchSlice
