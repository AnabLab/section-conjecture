import SectionConjecture.LogBound.SeedEstimates.RegisteredRows
import SectionConjecture.LogBound.SeedEstimates.TicketData

/-!
# Registered visits for the actual chart reading

Trmark 189–220 and trcal 349–363. The paid visits are used in the
original order, with the same representatives on repeated occurrences.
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

abbrev written (b) (g : Bin R b) (h : Occupied p b g) :=
  LetterTable.write (t.wire b g h) (t.point b g h).rows

abbrev letters (b) (g : Bin R b) (h : Occupied p b g) :=
  LetterTable.letters (t.wire b g h) (t.point b g h).rows

local notation "tags₀" => Σ b, FrameCover.Tag (F b)
local notation "chart₀" => fun j : tags₀ => NamedFrame.chart (FrameCover.G (F (Sigma.fst j)))
local notation "open₀" => fun j : tags₀ => FrameCover.V (F (Sigma.fst j)) (Sigma.snd j)

variable {k : ℝ} {fuel : ThermalData k} {temp : Therm} {W : GridW fuel temp}
    {D : ℝ} {L : ℕ} {diag : Marks ι R}
    {d₀ d : ∀ b (g : Bin R b), Occupied p b g → GL (ι b) ℤ_[2]}
    {y : ∀ b (g : Bin R b), Occupied p b g → Spin → Smooth (ι b)}
    (paid : ∀ b g h, RegisteredRow p F t.wire t.point t.ticket W D L diag b g h
      (d₀ b g h) (d b g h) (y b g h))

include paid in
theorem reduction (b) (g : Bin R b) (h : Occupied p b g) :
    reduceP g.r (d b g h) = reduceP g.r (t.representative b g h) := by
  obtain ⟨_, _, _, _, _, _, _, eq⟩ := (paid b g h).1
  exact eq.trans (t.reduce_representative b g h).symm

include paid in
/-- Every repeated use reads the measured product on that bin.
The chosen lift of the reduced ticket does not occur in this statement. -/
theorem visits (x : Marks ι R)
    (read : ∀ b g (h : Occupied p b g) θ,
      x θ b g.r g.g = placed (d₀ b g h * d b g h) (y b g h θ)) :
    SlotTours (ι := ι) (Tag := fun b => (F b).Tag) (T := fun j => (F j.1).T)
      (P := fun j => (F j.1).P) (β := fun j => (F j.1).G.block)
      p t.written t.letters (chart₀) (open₀) k temp.width D L bound N x := by
  intro z wet
  let g := p.bin z
  have h : Occupied p z.1 g := ⟨z.2, rfl⟩
  have hz : selected p x z = placed (d₀ z.1 g h * d z.1 g h) ∘ y z.1 g h :=
    funext (read z.1 g h)
  rw [hz]
  exact wireOnBand.tours (band ι p z) (temp := temp) (t.written z.1 g h) (t.letters z.1 g h)
    _ _ _ (paid z.1 g h).2.2.2 wet

end TicketTable
end SectionConjecture.LogBound.SeedEstimates.ArchSlice
