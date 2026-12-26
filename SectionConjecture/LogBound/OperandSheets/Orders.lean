import SectionConjecture.LogBound.OperandSheets.Receiver
import SectionConjecture.LogBound.OperandSheets.Source
import SectionConjecture.LogBound.OperandSheets.Stored

/-!
# The instruction read from any mark of the issued block

Proof-PrescribedRows §§3–4, trmean 190–222. Price the forward pair
once, including the internal H copy. Recover the same placed atoms
at each raw strike and sign, with no new compilation.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.OperandSheets

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds VolumeComparison Puiseux
open Schanuel Schanuel.Presentation Schanuel.Pairing Schanuel.ThermalPrice
open PlacementMean FullRows OperandLetters InternalSheets
open scoped Classical

open PriceRows MarkedCatalogue CostedLists SignedSamples

variable {D : Design} {h o : ℕ}

namespace Banks.Fits

attribute [local instance] Banks.finite Banks.field Banks.number Banks.ports
attribute [local instance] GateBlock.fintype GateBlock.field GateBlock.number

variable {k M : ℝ} {b j : ℕ} {E : Envelope} {hk : 2 ≤ k}
    {d₀ d : ℕ} {Y : Type} (T : Instructions d₀ d Y)
    (ν : Request d₀ d) (y : Y) (t : LogBound.Test)
    {A : Banks (T.design b j ν y t) h o} (a : A.Fits hk b j M E)

/-- The forward operand pair at the registered count of its test.
No count equality remains as an input. -/
def registered (a : A.Fits hk b j M E) :
    GateBlock.AtPrice hk b j h o M E ((T.terms (one_lt_two.trans_le hk)).rows b j ν y t) :=
  a.issue (T.terms (one_lt_two.trans_le hk)) ν y t (T.terms_pair _ b j ν y t)

variable (i : Fin h) (ε : Bool) (q : ℝ)

theorem registered_row :
    (a.registered T ν y t).block.rows i = ((A.row i).sheet (signal k j) false).data := rfl

theorem registered_terms :
    let m := ((a.registered T ν y t).block.rows i).mark ε q
    (T.terms (one_lt_two.trans_le hk)).pair b j ν y t = ⟨m.α, m.u, m.v⟩ := rfl

theorem registered_gate (c : (T.design b j ν y t).α) :
    (((a.registered T ν y t).block.rows i).mark ε q).gate c =
      (A.row i).placement.gates c := rfl

/-- Even after choosing the strike and sign, the point letters on
the actual bank still use the prescribed preparation permutations. -/
theorem registered_placed (l : (T.design b j ν y t).I ⊕ (T.design b j ν y t).J)
    (r : Slot (T.design b j ν y t).q × List Bool) :
    (((a.registered T ν y t).block.rows i).mark ε q).gate (letter (l, some r)) =
      (A.row i).placement.leaf l * glPerm (Puiseux A.L A.K) ((A.row i).placement.prep l r) :=
  (A.row i).placement.placed l r

theorem registered_last :
    let m := ((a.registered T ν y t).block.rows i).mark ε q
    m.L₁ = (A.row i).last false ∧ m.L₂ = (A.row i).last true := ⟨rfl, rfl⟩

/-- For the internal copy the last gates are identities, and every
other field used by the negative calculation is preserved. -/
theorem registered_internal :
    let m := ((a.registered T ν y t).block.rows i).mark ε q
    let m' := ((a.internal.registered T ν y t).block.rows i).mark ε q
    m'.L₁ = 1 ∧ m'.L₂ = 1 ∧ m'.gate = m.gate ∧ m'.score = m.score ∧
      m'.qProj = m.qProj ∧ m'.fill₁ = m.fill₁ ∧ m'.fill₂ = m.fill₂ :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Banks.Fits

end
end SectionConjecture.LogBound.OperandSheets
