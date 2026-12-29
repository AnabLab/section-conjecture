import SectionConjecture.LogBound.TorusLevels.IssuedDesign

/-!
# One H bank on the windows of the issued frame population

Trchoice 407–425. The bank, preparation and two leg sets depend only
on the key and window. Each label supplies its own moving instructions,
budgets and last gates on the common time, error and shared axes.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.OperandSheets

open OAI.NumberTheory.Transcendence VolumeComparison PeriodBounds Puiseux FullRows
open PadicSchanuel.LocalWeights Schanuel Schanuel.Presentation Schanuel.Pairing
open MarkedSystems HodgeBounds MarkedCharts MovingGates FourierGates TateSeeds SignedSamples
open OperandLetters Schanuel.ThermalPrice PlacementMean InternalSheets PriceRows CostedLists
open MarkedCatalogue
open scoped Classical

namespace HSlots

/-- The preparation reads just the window, independently of the lift,
full frame and label at that window. -/
structure WindowBank (D : Design) (w : ℕ) where
  X : Type
  [finite : Fintype X]
  bank : Scored.Bank X
  prep : Fin w → D.I ⊕ D.J → Slot D.q × List Bool → Equiv.Perm bank.Leg
  present : Fin w → Set bank.Leg
  future : Fin w → Set bank.Leg
  disjoint : ∀ j, Disjoint (present j) (future j)

attribute [instance] WindowBank.finite

variable {D : Design} {w h o n d : ℕ} {Λ : Type} [Fintype Λ]
  {m₀ : ℕ} {K α charge : ℝ} {Label : Type}

/-- Exactly the uniform frame of `BlockModel.at_issued`. -/
abbrev WindowBank.frame (B : WindowBank D w) (win : Fin h → Fin w) : HFrame D h :=
  HFrame.uniform B.bank win B.prep B.present B.future B.disjoint

/-- One label on the fixed bank. -/
structure LabelData (a : Allocation o d Λ m₀ K α charge) (B : WindowBank D w)
    (win : Fin h → Fin w) (n : ℕ) where
  s' : GrowthBudget a.slots.K (Sum.elim a.axes.e a.slots.e)
  leaf' : Fin h → D.I → MovingLeaf n d (Option Λ ⊕ a.slots.L) B.bank.Leg
  last : Fin h → Bool → (Block B.bank.W.gen.portLayout (Option Λ ⊕ a.slots.L) a.slots.K)ˣ
  s : GrowthBudget a.slots.K a.slots.e
  leaf : Fin h → D.I → MovingLeaf n d a.slots.L B.bank.Leg

variable {a : Allocation o d Λ m₀ K α charge} {B : WindowBank D w} {win : Fin h → Fin w}

/-- Both expansions, on this bank with the same window at the two evaluations. -/
def LabelData.program (p : LabelData a B win n) : HProgram D h o n d :=
  HSlots.program (F := B.frame win) a.axes p.s' p.leaf' p.last p.s p.leaf

/-- The identity of the original programs, before choosing any label. -/
structure UniformKey (a : Allocation o d Λ m₀ K α charge) (win : Fin h → Fin w)
    (P : Label → HProgram D h o n d) where
  bank : WindowBank D w
  data : Label → LabelData a bank win n
  eqn : ∀ l, P l = (data l).program

variable {P : Label → HProgram D h o n d} (q : UniformKey a win P)

/-- Supply exactly the expansion field of `PreparedPlan.IssueData`. -/
def UniformKey.expansion (l : Label) : Expansions a (P l) := by
  rw [q.eqn l]
  let t := q.data l
  exact ⟨t.s', t.leaf', t.last, t.s, t.leaf, rfl⟩

/-- The preparation, assignments of legs, and bank are chosen before the label. -/
theorem UniformKey.frame (l : Label) : (P l).F = q.bank.frame win :=
  congrArg HProgram.F (q.eqn l)

end HSlots
end SectionConjecture.LogBound.OperandSheets
end
