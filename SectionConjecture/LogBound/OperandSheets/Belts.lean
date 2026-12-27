import SectionConjecture.LogBound.OperandSheets.Windows
import SectionConjecture.LogBound.FullRows.ReceiverReading

/-!
# Place the two fills at the actual receiver window

Trwindow 209–222 and Proof-TemplateProducts §5. The port
bijection leaves the passive belt fixed. The present and future
port sets follow from the window index on this belt.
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
    (pp : Fin P) (l : ℕ)

/-- The actual row data on the receiver bank, for the window at
position `pp` and the cloud index `l`. -/
def onBelt (u : Placement D ((receiverProduct (P := P) (m := m) G).bank l).W.gen.portLayout L K)
    (last : Bool → (Block ((receiverProduct (P := P) (m := m) G).bank l).W.gen.portLayout L K)ˣ) :
    Window D ((receiverProduct (P := P) (m := m) G).bank l) L K where
  placement := u
  last := last
  present := (receiverLeg (P := P) (m := m) G port l).symm ⁻¹' presentSet pp m X l
  future := (receiverLeg (P := P) (m := m) G port l).symm ⁻¹' futureSet pp m X l
  disjoint := Set.disjoint_left.mpr (fun _ hp hf => hf.2 hp)

variable (u : Placement D ((receiverProduct (P := P) (m := m) G).bank l).W.gen.portLayout L K)
  (last : Bool → (Block ((receiverProduct (P := P) (m := m) G).bank l).W.gen.portLayout L K)ˣ)
  (R : ℝ) (dir : Bool)

theorem belt_present :
    ((onBelt (D := D) (L := L) (K := K) (m := m) G port pp l u last).sheet R dir).present =
      (receiverLeg (P := P) (m := m) G port l).symm ⁻¹' presentSet pp m X l := rfl

theorem belt_future :
    ((onBelt (D := D) (L := L) (K := K) (m := m) G port pp l u last).sheet R dir).future =
      (receiverLeg (P := P) (m := m) G port l).symm ⁻¹' futureSet pp m X l := rfl

end
end SectionConjecture.LogBound.OperandSheets
