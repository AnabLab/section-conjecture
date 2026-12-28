import SectionConjecture.LogBound.SeedEstimates.TicketVisits
import SectionConjecture.LogBound.SeedEstimates.PlacedRecenter

/-!
# A common finite comparison at the registered homes

Basischange 70–105 and trwindow 92–116. Extract the particular source,
its central change and both reductions from each paid row. A different
lift of the central change can then be used on the input page for all
the tested angles. The original integral matrices stay on the tours.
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

variable [Tangent.Current] {B : Type}
    {ι : B → Type} [∀ b, DecidableEq (ι b)] [∀ b, Fintype (ι b)]
    {R : B → ℕ → Type} {n : ℕ} {p : Plan R n}
    {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ}
    {N bound : ℕ} {F : ∀ b, FrameCover (ι b) N bound}
    (t : TicketTable F p ℓ σ)

namespace TicketTable

open GeneratingLine MarkedSystems Groups
open Transport.Transit
open Wire Wire.ReferenceFeet

local instance homeDigit : Digit := ⟨2, Nat.prime_two⟩

variable {k : ℝ} {fuel : ThermalData k} {temp : Therm} {W : GridW fuel temp}
    {D : ℝ} {L : ℕ} {diag : Marks ι R}
    {d₀ d : ∀ b (g : Bin R b), Occupied p b g → GL (ι b) ℤ_[2]}
    {y : ∀ b (g : Bin R b), Occupied p b g → Spin → Smooth (ι b)}
    (paid : ∀ b g h, RegisteredRow p F t.wire t.point t.ticket W D L diag b g h
      (d₀ b g h) (d b g h) (y b g h))

include paid in
/-- Choose one source per occupied bin before comparing the page.
In the last implication the only geometric obligation is a finite
equation for the nominated shift of this particular source. -/
theorem at_sources :
    ∃ shift : ∀ b g h, (t.wire b g h).M.G,
      (∀ b g h, let w := t.wire b g h
        let a := t.point b g h
        ∃ (wet : w.Wet) (x : FrameCover.Crossing a wet W D (fun θ => diag θ b g.r g.g)),
          Nomination (O := withArcs (F b).O x.atEnd.α) (A₀ := onArcs (F b).A x.atEnd.α)
            (w := t.written b g h) ((F b).G.on_arcs x.atEnd.α).full (F b).G.cusp
            (LetterTable.program w a.rows) a.table.base.toRingHom a.table.read.toRingHom
            a.table.deck.toMonoidHom (RingHom.id ℂ) (x.atEnd.χ.comp x.atEnd.ev) (shift b g h)) ∧
      (∀ b g h, let w := t.wire b g h
        let i := t.ticket b g h
        ∃ u, w.M.F.push u i.central.1 = w.M.F.push (shift b g h) (w.γ 0).1 ∧
          shift b g h = u * (show w.M.G from i.step) ∧ reduceP g.r (d₀ b g h) = (t.point b g h).rows.down u) ∧
      (∀ b g h, reduceP g.r (d₀ b g h * d b g h) = (t.point b g h).rows.down (shift b g h) ∧
        reduceP g.r (d b g h) = t.matrix b g h) ∧
      ∀ b g h (c : GL (ι b) ℤ_[2]),
        reduceP g.r c * t.matrix b g h = (t.point b g h).rows.down (shift b g h) →
        ∀ z, recenter (placed c z) W g.r = recenter (placed (d₀ b g h) z) W g.r := by
  classical
  choose wet x shift nom compare full home residue using fun b g h => (paid b g h).1
  refine ⟨shift, fun b g h => ⟨wet b g h, x b g h, nom b g h⟩, compare,
    fun b g h => ⟨full b g h, residue b g h⟩, ?_⟩
  intro b g h c hc z
  exact placed_recenter W g.r (mul_right_cancel (hc.trans (home b g h).symm)) z

end TicketTable
end SectionConjecture.LogBound.SeedEstimates.ArchSlice
