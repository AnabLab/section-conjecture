import SectionConjecture.LogBound.ActivationPlane.Center

/-!
# Uniform control of the activation diamond

[A, §§F.8–F.15] and Appendix A. On the Maxwell states of a
single complex wire, conjugation is a permutation of the two
real wires. This preserves the same bond at every index.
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

variable {a : Activation B}

/-- Conjugation preserves both estimates with no change to
the chosen bound. -/
theorem reflect_estimates {x : ComplexBandFamily B t Unit} {b : Bond}
    (hx : ∀ i, (x i).Maxwell) (h : Activation.MaxwellEstimates K b x) :
    Activation.MaxwellEstimates K b x.conj := by
  have e (i) : x.conj i = (x i).reindex CuspComparison.switch :=
    CuspComparison.reflect (hx i)
  constructor
  · intro i
    rw [e]
    exact (h.close i).reindex _
  · intro i
    rw [e]
    exact (h.tails i).reindex _

/-- All pointwise and macroscopic conclusions on the four
central states at positive width. -/
theorem diamond (ha : a.ActivatedSeed K) (hw : 0 < t.width) :
    a.Diamond K t (CuspComparison.bound t) := by
  have radius : Radius t (CuspComparison.bound t) :=
    Classical.epsilon_spec (Glow.holds.bounds t)
  obtain ⟨r₁, r₂, r₃⟩ := readings ha hw
  obtain ⟨m, hm, hs⟩ := ha.2
  obtain ⟨v, hv, ev⟩ := hs.red t hw
  obtain ⟨w, hw', ew⟩ := hs.plus t hw
  obtain ⟨-, red, -⟩ := (Glow.holds.applies hm t).real hv
  obtain ⟨-, plus, minus, -⟩ := (Glow.holds.applies hm t).complex hw'
  have hp : Activation.MaxwellEstimates K (CuspComparison.bound t) (a.plus t) := by
    rw [ew]
    exact ⟨fun i => (radius.pair (ha.1.one_lt i).le (hw'.heats i)).1,
      fun i => (radius.pair (ha.1.one_lt i).le (hw'.heats i)).2⟩
  have maxp : ∀ i, (a.plus t i).Maxwell := by rw [ew]; exact plus
  refine ⟨?_, maxp, ?_, ?_, hp, reflect_estimates maxp hp, SeedGrid.real_edge ha hw,
    digit ha hw, SeedGrid.plus_edge ha hw, SeedGrid.minus_edge ha hw,
    right_edge ha hw, up_edge ha hw, (SeedGrid.marker B t).1.pure, center ha hw, r₁, r₂, r₃⟩
  · rw [ev]
    exact red
  · rw [Activation.minus, ew]
    exact minus
  · rw [ev]
    exact ⟨fun i => (radius.real (ha.1.one_lt i).le (hv.heats i)).1,
      fun i => (radius.real (ha.1.one_lt i).le (hv.heats i)).2⟩

end
end SectionConjecture.LogBound.ActivationPlane
