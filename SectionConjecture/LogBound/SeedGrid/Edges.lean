import SectionConjecture.LogBound.SeedGrid.Phase
import SectionConjecture.LogBound.SeedGrid.Chord

/-!
# From controlled seeds to both edges and agreement

[A, §F.8], for Appendix A, §23.8.
The lower edges and the equality in order are proved here
without assuming the rest of the complementary activation
theorem.
-/

namespace SectionConjecture.LogBound.SeedGrid

noncomputable section

open OAI.NumberTheory.Transcendence
open PeriodBounds CuspComparison LimitStates Schanuel.MovingFlags
open Filter Topology

local instance : FullBandLaws := FullBandLaws.holds
local instance : FullBand.Core := FullBand.Core.holds

variable [Digit] {α : Type} {B : Batch α} [B.VanishingBatch] {K : LogScale B.U}
variable {a b : Activation B} {t : Therm}

/-- Use the actual real test at the given scale, before
performing any clipping. -/
theorem real_edge (ha : a.ActivatedSeed K) (hw : 0 < t.width) :
    Activation.Edge (B.M t) (a.R t) := by
  obtain ⟨hK, m, hm, ha⟩ := ha
  have l := (red hm ha hw).1
  obtain ⟨v, hv, e⟩ := ha.red t hw
  unfold Activation.R
  rw [e] at l ⊢
  exact bright_edge hK (marker B t).1 hw l ((Glow.holds.applies hm t).real hv).1.1

/-- The analogous complex edge starts at the square of the
same marker. -/
theorem plus_edge (ha : a.ActivatedSeed K) (hw : 0 < t.width) :
    Activation.Edge (B.MC t) (a.P t) := by
  obtain ⟨hK, m, hm, ha⟩ := ha
  have l := (plus hm ha hw).1.live
  obtain ⟨v, hv, e⟩ := ha.plus t hw
  unfold Activation.P
  rw [e] at l ⊢
  exact bright_edge hK (marker B t).2 hw l ((Glow.holds.applies hm t).complex hv).1.1

/-- Independence of all the activations, including the negative
one, for arbitrary pairs of admissible meters on the same batch. -/
theorem independent (ha : a.ActivatedSeed K) (hb : b.ActivatedSeed K) (hw : 0 < t.width) :
    a.Agree b t :=
  agree ha hb hw (real_edge ha hw) (real_edge hb hw) (plus_edge ha hw) (plus_edge hb hw)

/-- Consequently a grid centered on any activation of the
given batch has the same mark for every such choice. -/
theorem mark (ha : a.ActivatedSeed K) (hb : b.ActivatedSeed K) (hw : 0 < t.width)
    (W : Square B t) : a.Mark W ↔ b.Mark W :=
  (independent ha hb hw).mark W

omit [Digit] [B.VanishingBatch] in
/-- The sole remaining field in the pinned diamond laws is
the construction of the traced activation. -/
theorem diamonds (produce : ∀ [Digit] [Arena.Facts] {α : Type} {B : Batch α}
    [B.VanishingBatch] {a : Activation B} {K : LogScale B.U}, a.ActivatedSeed K →
      a.TracedActivation K CuspComparison.bound) :
    CuspComparison.Diamonds where
  applies := produce
  agree := fun ha hb _ hw => independent ha hb hw
  common := common

end
end SectionConjecture.LogBound.SeedGrid
