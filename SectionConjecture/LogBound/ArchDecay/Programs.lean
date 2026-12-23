import SectionConjecture.LogBound.ArchDecay.Window
import SectionConjecture.LogBound.ArchDecay.Change
import SectionConjecture.LogBound.WireDecay.Window

/-!
# The two tail laws used to choose the threshold mesh

Lemma 22.1 (`lem:compile5`) and §23.7. Both directions
are tested using the same actual sample of the registers.
The two places may use different members of the fixed list.
-/

namespace SectionConjecture.LogBound.ArchDecay

noncomputable section

open OAI.NumberTheory.Transcendence Schanuel
open Schanuel.Presentation PadicSchanuel.LocalWeights
open Flags Volume Hubs UnitGrid Construction

local instance : Presentation.Sound := Presentation.Sound.holds
local instance [HasFullValueGroup] : ValuedLatticeLaws :=
  PadicSchanuel.ValuedLatticeTheory.holds.sound

variable {p h d n j : ℕ} [Fact p.Prime]
  {U : Ultrafilter ℕ} {ok : ℕ → ℕ → Prop} {L : Lists p h d U ok}
  {I : Type} {A : I → Decay} {σ : ℝ} {u : ∀ i ν, Torus p (L.dim i ν)}
  {ν : Request h d} {a : Test} {t : Thresholds A σ} {T : Signed.Trials n t}
  {P C : Operands.{1} n}

/-- Uniform estimates on the original readings. No decay
condition is imposed on the program for the reversed pricing. -/
def Listed (z : Programs T L j u ν a P C) : Prop :=
  let _ := z.valuation
  (∃ i, ∀ k, WireDecay.Covered (A i) P.R (z.receiver k)) ∧
  (∃ i, ∀ k, Covered (A i) C.R (z.source k))

/-- The four tail conditions in the comparison of the two
means follow by transport to the joint operands. -/
theorem Listed.controls {z : Programs T L j u ν a P C} (h : Listed z) :
    (∃ i, P.Controlled (A i)) ∧ (∃ i, C.Controlled (A i)) ∧
    (∃ i, P.reverse.Controlled (A i)) ∧ (∃ i, C.reverse.Controlled (A i)) := by
  let _ := z.valuation
  obtain ⟨⟨ip, hp⟩, ⟨ic, hc⟩⟩ := h
  have fp := change z.toP (WireDecay.controlled P.pos P.positive hp)
  have fc := change z.toC (controlled C.pos C.positive hc)
  exact ⟨⟨ip, fp.1⟩, ⟨ic, fc.1⟩, ⟨ip, fp.2⟩, ⟨ic, fc.2⟩⟩

end
end SectionConjecture.LogBound.ArchDecay
