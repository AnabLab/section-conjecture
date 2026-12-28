import SectionConjecture.LogBound.SeedEstimates.TicketData
import SectionConjecture.LogBound.MarkedCharts.SeedFrames

/-!
# The seed frames of an occupied ticket

Trmark 155–220. The ledger records the frame torsors over the hall
of each seed line. Retain both their level and their tags. The step
on a ticket is expressed at the full level before its projection to
the bin in the program.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates

open OAI.AlgebraicGeometry.ZilberPink Transport
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds MarkedSystems Matrix
open MarkedCharts HallFrames DiagramBounds FourierGates VolumeComparison Puiseux MovingGates
open Schanuel Presentation CAT Circuit Seating Arena SeedCompilation
open HodgeState ArchSlice ArchSlice.Wire.Letters RootedSweep
open scoped Grid Alphabet

namespace RootedSweep.FrameCover

variable {I : Type} [Fintype I] [DecidableEq I] {N bound : ℕ} (F : FrameCover I N bound)

/-- Use the original tags, including their action on the chosen anchor. -/
def toSeedFrames : SeedFrames F.C.W where
  I := I
  system := _
  integral := composite_integral F.A F.f
  level := F.G.levels
  frames := F.G.full

theorem tower_eq : F.toSeedFrames.tower = chosen F.G.full := rfl

end RootedSweep.FrameCover

namespace ArchSlice.TicketTable

variable {B : Type} {ι : B → Type} [∀ b, DecidableEq (ι b)] [∀ b, Fintype (ι b)]
    {R : B → ℕ → Type} {n N bound : ℕ}
    {F : ∀ b, FrameCover (ι b) N bound} {p : Plan R n}
    {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ}
    (t : TicketTable F p ℓ σ)

/-- A single indexing of the chart family by the ledger's seeds.
Keep the family, not just its rank and degree. -/
def Over {S : Type} {hall : S → Hall} (frames : ∀ s, SeedFrames (hall s))
    (levels : S → ℕ) (line : B → S) : Prop :=
  ∀ b, (⟨(F b).C.W, (F b).toSeedFrames⟩ : Σ H, SeedFrames H) =
      ⟨hall (line b), frames (line b)⟩ ∧
    ∀ g h, (t.point b g h).n = levels (line b)

variable (b : B) (g : Bin R b) (h : Occupied p b g)

/-- The comparison made by the ticket on the actual full tower. -/
def fullStep : GL (ι b) (ZMod (2 ^ (t.point b g h).n)) :=
  (t.point b g h).table.deck.symm (t.ticket b g h).step

theorem fullStep_carries :
    let w := t.wire b g h
    w.M.F.push ((t.point b g h).table.deck (t.fullStep b g h)) (w.γ 0).1 =
      (t.ticket b g h).central.1 := by
  intro w
  have step : (t.point b g h).table.deck (t.fullStep b g h) = (t.ticket b g h).step :=
    (t.point b g h).table.deck.apply_symm_apply _
  exact (congrArg (fun e => w.M.F.push e (w.γ 0).1) step).trans (t.ticket b g h).carries

theorem reduce_fullStep :
    LevelTorsors.reduce (t.point b g h).size (t.fullStep b g h) = t.matrix b g h := rfl

end ArchSlice.TicketTable
end SectionConjecture.LogBound.SeedEstimates
