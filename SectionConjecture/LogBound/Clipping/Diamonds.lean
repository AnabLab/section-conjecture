import SectionConjecture.LogBound.Clipping.Recovery

/-!
# The full complementary activation theorem

[A, §§F.8–F.15], Appendix A and §23.8.
All the conditions of the pinned `CuspComparison.Diamonds`
are derived from the individual controlled seeds.
-/

namespace SectionConjecture.LogBound.Clipping

noncomputable section

open OAI.NumberTheory.Transcendence
open PeriodBounds CuspComparison LimitStates Schanuel.MovingFlags
open Schanuel.Circuit Schanuel.CAT
open Filter Topology Arena
open scoped Alphabet

local instance : FullBandLaws := FullBandLaws.holds
local instance : FullBand.Core := FullBand.Core.holds

variable [Digit] {α : Type} {B : Batch α} [B.VanishingBatch] {K : LogScale B.U}

open ActivationPlane

variable {a : Activation B}

/-- The real activation commutes with both cuts. -/
theorem real (ha : a.ActivatedSeed K) : Activation.Slices a.R := by
  obtain ⟨m, hm, hs⟩ := ha.2
  refine slices (z := a.red) ha.1 hm (single hm hm.season.realRound)
    (fun t => (SeedGrid.marker B t).1) ?_
  intro t hw
  obtain ⟨h, opt⟩ := SeedGrid.red hm hs hw
  exact ⟨h.shows, SeedGrid.real_edge ha hw, reads opt.pass⟩

/-- A single complex phase test suffices for compatibility
of the positive activation. -/
theorem plus (ha : a.ActivatedSeed K) : Activation.Slices a.P := by
  obtain ⟨m, hm, hs⟩ := ha.2
  refine slices (z := a.plus) ha.1 hm (single hm (hm.season.duoRound Complex.I))
    (fun t => (SeedGrid.marker B t).2) ?_
  intro t hw
  obtain ⟨h, opt⟩ := SeedGrid.plus hm hs hw
  exact ⟨h.shows, SeedGrid.plus_edge ha hw, reads opt.pass⟩

/-- All four macroscopic activations and both markers are
compatible with cuts, using the pinned radius at every interval. -/
theorem traced (ha : a.ActivatedSeed K) :
    a.TracedActivation K CuspComparison.bound := by
  obtain ⟨m, hm, hs⟩ := ha.2
  exact ⟨ha.1, fun _ => diamond ha, (markers B).1, (markers B).2,
    real ha, copies (real ha), plus ha,
    reflection (plus ha) (fun _ => SeedGrid.minus hm hs)⟩

omit [Digit] [B.VanishingBatch] in
/-- The full activation theorem of [A] in the exact form
used by the grid construction. -/
theorem diamonds : CuspComparison.Diamonds :=
  SeedGrid.diamonds (fun ha => traced ha)

end
end SectionConjecture.LogBound.Clipping
