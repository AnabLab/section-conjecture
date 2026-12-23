import SectionConjecture.LogBound.ActivationPlane.DigitCost

/-!
# The center of the Hodge grid

[A, §§F.8 and G.9], Appendix A and §23.8.
Compare lengths on the residue in both the real and complex
order. The center is constructed for every activated seed.
-/

namespace SectionConjecture.LogBound.ActivationPlane

noncomputable section

open OAI.NumberTheory.Transcendence
open PeriodBounds CuspComparison LimitStates Schanuel.MovingFlags
open Schanuel.Circuit Schanuel.CAT
open Filter Topology Arena
open scoped Alphabet

local instance : FullBandLaws := FullBandLaws.holds
local instance : FullBand.Core := FullBand.Core.holds

variable [Digit] {α : Type} {B : Batch α} [B.VanishingBatch] {K : LogScale B.U}
variable {t : Therm}
variable {m : ∀ i, Meter (B.arena i)}

open FullBand
variable {a : Activation B} {x : BandFamily B t Unit}

/-- The marker has cold length on every band with these
macroscopic endpoints. -/
theorem cold (B : Batch α) [B.VanishingBatch] (t : Therm)
    (J : α → Region) (h : B.Box J (-1) 0) :
    ((B.M t).onBand J).length = algebraMap ℝ _ t.l := by
  rw [onBand_length, (SeedGrid.marker B t).1.gain, B.coord_zero,
    h.coordLo, h.coordHi, map_zero, map_neg, map_one]
  simp

/-- The real increment is completely resolved on *every*
band of the requested macroscopic shape. -/
theorem digit (ha : a.ActivatedSeed K) (hw : 0 < t.width)
    (J : α → Region) (h : B.Box J (-1) 0) :
    (B.M t).Resolved (a.R t) J := by
  have hbox := residue_box ha.1
  suffices e : (B.M t).Resolved (a.R t) (residue K) from
    e.congr (hbox.coordLo.trans h.coordLo.symm) (hbox.coordHi.trans h.coordHi.symm)
  have hl := (SeedGrid.real_edge ha hw).length
  obtain ⟨hK, _, hm, hs⟩ := ha
  obtain ⟨ls, os⟩ := SeedGrid.red hm hs hw
  rw [Resolved, cold B t _ hbox, hl, Activation.R, hot hK hm ls os, ← map_sub]
  rfl

/-- The real comparison persists under forming the complex
square, on the same band. -/
theorem double_digit (ha : a.ActivatedSeed K) (hw : 0 < t.width)
    (J : α → Region) (h : B.Box J (-1) 0) :
    (B.MC t).Resolved (a.RC t) J := by
  rw [Batch.MC, Activation.RC, toComplex_eq, toComplex_eq]
  exact (Resolved.pile (fun _ : Bool => digit ha hw J h)).reindex _

/-- All center conditions of the pinned grid, from a
controlled seed at positive width. -/
theorem center (ha : a.ActivatedSeed K) (hw : 0 < t.width) :
    Grid.Center (B.MC t) (a.RC t) (a.P t) (a.N t) := by
  have h := (SeedGrid.marker B t).2
  have hbox := residue_box ha.1
  exact ⟨meet ha hw, join ha hw, h.pure,
    h.profile (by simp [OAI.Analysis.Scale.AtDigit]), _,
    hbox, double_digit ha hw _ hbox⟩

end
end SectionConjecture.LogBound.ActivationPlane
