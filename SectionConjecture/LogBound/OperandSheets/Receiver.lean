import SectionConjecture.LogBound.OperandSheets.Belts

/-!
# The receiver reading with the marked pair of terms

Proof-TemplateProducts §§5–6. Use the actual port order and the
same program and gates as in the template comparison. The matrix
identities at the chosen price are a separate step.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.OperandSheets

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds VolumeComparison Puiseux
open Schanuel Schanuel.Presentation Schanuel.Pairing Schanuel.ThermalPrice
open PlacementMean FullRows OperandLetters InternalSheets
open scoped Classical

variable {L K : Type} [Fintype L] [Field K] [NumberField K]

open PadicSchanuel.LocalWeights Schanuel.Window

variable [HasFullValueGroup] {D : Design} {W : ValuedEnvironment ℕ}
    {P : ℕ} [NeZero P] {m : ℕ → ℕ} [∀ l, NeZero (m l)] {X : Reg ℕ}
    (G : ValuedReading.Product W X)
    (port : ∀ l, X l ≃ (G.wire l).gen.portLayout.port)
    (pp : Fin P)


variable [ValuedLatticeLaws]
    (u : ∀ l : ℕ, Placement D
      ((receiverProduct (P := P) (m := m) G).bank l).W.gen.portLayout L K)
    (last : ∀ l : ℕ, Bool →
      (Block ((receiverProduct (P := P) (m := m) G).bank l).W.gen.portLayout L K)ˣ)
    {R : ℝ} (hR : 0 < R) (hG : WireDecay.Rate G (R * D.C))
    (V : (D.I ⊕ D.J) × Option (Slot D.q × List Bool) →
      ValuedAction.Gate W ((belt P m).prod X))
    (T : Bool → ValuedAction.Gate W X)
    (plain : ∀ l, (G.wire l).Plain (port l))

/-- Install the receiver using exactly the rows with the specified
preparations on the belt. The identity on the clipping atom is automatic. -/
def receiver :
    ReceiverReading (I := Address D.I D.q) (R := Address D.J D.q) W P m X pp
      (D.pair.term R false) (D.pair.term R true) L K := by
  exact FullRows.ofPair (J := L) (K := K) (I := Address D.I D.q) (R := Address D.J D.q)
    (G := G) (pp := pp) (m := m) (P := P) D.pair hR hG
    (D.copies (ValuedAction.Gate.identity _ _) V)
    (D.copies_o (ValuedAction.Gate.identity _ _) V) T port plain
    (fun l => (onBelt (L := L) (K := K) (D := D) (m := m) G port pp l (u l) (last l)).sheet R false)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

theorem receiver_rows (l : ℕ) :
    (receiver G port pp u last hR hG V T plain).rows l =
      (onBelt (L := L) (K := K) (D := D) (m := m) G port pp l (u l) (last l)).sheet R false := rfl

theorem receiver_code :
    (receiver G port pp u last hR hG V T plain).code =
      GatedTrees.localCode D.pair hR hG (D.copies (ValuedAction.Gate.identity _ _) V)
        (D.copies_o (ValuedAction.Gate.identity _ _) V) := rfl

theorem receiver_gate (l : ℕ) (a : D.α) :
    let r := (receiver G port pp u last hR hG V T plain).rows l
    atomGate r.point (fun j => glPerm (Puiseux L K) (r.perm j)) a = (u l).gates a := rfl

end
end SectionConjecture.LogBound.OperandSheets
