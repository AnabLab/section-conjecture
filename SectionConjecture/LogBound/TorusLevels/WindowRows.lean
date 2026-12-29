import SectionConjecture.LogBound.TraceCharts.GridObservation
import SectionConjecture.LogBound.TorusLevels.WindowBank

/-!
# The two physical rows at the marked positions of a key

Trchoice 407–425 and Proof-InternalSpecialization §8. At any two
positions with the same window the reference gates, leg sets and
fills are identical. The arc has its two ordered terminal actions.
The common row has the identity in both terminal positions.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.OperandSheets.HSlots.LabelData

open OAI.NumberTheory.Transcendence VolumeComparison PeriodBounds Puiseux FullRows
open Schanuel Schanuel.Presentation Schanuel.Pairing Schanuel.ThermalPrice
open PlacementMean OperandLetters SignedSamples InternalSheets PriceRows CostedLists MarkedCatalogue
open scoped Classical

variable {D : Design} {w h o n d : ℕ} [NeZero n] [NeZero d]
  {Λ : Type} [Fintype Λ] {m₀ : ℕ} {K α charge : ℝ}
  {a : Allocation o d Λ m₀ K α charge} {B : WindowBank D w} {win : Fin h → Fin w}
  (u : LabelData a B win n)
  {κ M δ : ℝ} {hk : 2 ≤ κ} {b j : ℕ} {E : Envelope}
  (p : ℕ) [Fact p.Prime] (hδ : 0 < δ) (dir : Bool)

attribute [local instance] Banks.finite Banks.field Banks.number Banks.ports
attribute [local instance] GateBlock.fintype GateBlock.field GateBlock.number

local notation "sig" => signal κ j
local notation "leftTerm" => alignTerm p δ (D.pair.term sig (!dir))
local notation "rightTerm" => alignTerm p δ (D.pair.term sig dir)
local notation "leftFee" => align p δ (D.pair.radius sig (!dir))
local notation "rightFee" => align p δ (D.pair.radius sig dir)

set_option maxHeartbeats 400000 in
/-- Full row equalities at the two marked positions, in either order.
In `SuccessWitness` take `i` to be the common index, `k` its forward image. -/
theorem matched_rows
    (ha : u.program.lead.Fits hk b j (M + δ / (units hk b j).R) E)
    (hb : u.program.internal.Fits hk b j (M + δ / (units hk b j).R) E)
    (i k : Fin h) (hm : win k = win i) :
    let P := fun t : Address D.I D.q => B.prep (win i) (.inl t.1) t.2
    let ref := fun t : Address D.J D.q => B.prep (win i) (.inr t.1) t.2
    let common := fun t : Address D.I D.q =>
      (u.leaf i t.1).leaf.point a.slots.js a.slots.jc n d a.slots.ι a.slots.hζ *
        glPerm (Puiseux a.slots.L a.slots.K) (P t)
    let arc := fun t : Address D.I D.q =>
      (u.leaf' k t.1).leaf.point (.inr a.slots.js) (.inr a.slots.jc) n d
        a.slots.ι a.slots.hζ * glPerm (Puiseux (Option Λ ⊕ a.slots.L) a.slots.K) (P t)
    (GateBlock.AtPrice.compile (M := M) p hδ (hb.price false) dir).gates.rows i =
      ⟨B.bank.W.gen.portLayout, Address D.I D.q, Address D.J D.q, leftTerm, rightTerm, common,
        ref, 1, 1, B.present (win i), B.future (win i), B.bank.sites,
        ⟨B.bank.anchor, B.bank.anchor.property⟩, leftFee, rightFee⟩ ∧
    (GateBlock.AtPrice.compile (M := M) p hδ (ha.price false) dir).gates.rows k =
      ⟨B.bank.W.gen.portLayout, Address D.I D.q, Address D.J D.q, leftTerm, rightTerm, arc,
        ref, u.last k (!dir), u.last k dir, B.present (win i), B.future (win i), B.bank.sites,
        ⟨B.bank.anchor, B.bank.anchor.property⟩, leftFee, rightFee⟩ := by
  constructor
  · exact hb.grid_rows p hδ dir i
  · rw [← hm]
    exact ha.grid_rows p hδ dir k

end SectionConjecture.LogBound.OperandSheets.HSlots.LabelData
