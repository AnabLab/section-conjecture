import SectionConjecture.LogBound.OperandSheets.GridBelt
import SectionConjecture.LogBound.TraceCharts.GridObservation

/-!
# The receiver of the ordered grid sheets

Trmean 190–205 and trchoice 407–425. Use the issued direction to select
both aligned terms, with their rounded fills, on each physical belt.
The clipping gate and the bank of every sample stay fixed.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.OperandSheets

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison PeriodBounds Puiseux
open PadicSchanuel.LocalWeights Schanuel Schanuel.Presentation Schanuel.Window
open Schanuel.Pairing PriceRows FullRows OperandLetters ValuedAction
open scoped Classical

variable [HasFullValueGroup] [ValuedLatticeLaws]
    {J K : Type} [Fintype J] [Field K] [NumberField K]
    {W : ValuedEnvironment ℕ} {P : ℕ} [NeZero P]
    {m : ℕ → ℕ} [∀ l, NeZero (m l)] {X : Reg ℕ}
    (D : Design) {ρ : ℝ} (hρ : 0 < ρ) {G : ValuedReading.Product W X} (play : G.Plays)
    (V : D.α → Gate W ((belt P m).prod X)) (clip : V D.pair.o = Gate.identity W _)
    (t : ℕ) (δ : ℝ) (dir : Bool)
    (port : ∀ l, X l ≃ (G.wire l).gen.portLayout.port)
    (plain : ∀ l, (G.wire l).Plain (port l)) (pp : Fin P)
    (a : ∀ l, Placement D ((receiverProduct (P := P) (m := m) G).bank l).W.gen.portLayout J K)
    (last : ∀ l, Bool →
      (Block ((receiverProduct (P := P) (m := m) G).bank l).W.gen.portLayout J K)ˣ)
    (T : Bool → Gate W X)

/-- At each sample read the two terms in the order of the issued grid sheet.
The terminal gates are those of the given receiver. -/
def beltReading :
    ReceiverReading (I := Address D.I D.q) (R := Address D.J D.q) W P m X pp
      (alignTerm t δ (D.pair.term ρ (!dir))) (alignTerm t δ (D.pair.term ρ dir)) J K where
  G := G
  plays := play
  r b := align t δ (D.pair.radius ρ (if b then dir else !dir))
  o := D.pair.o
  left := alignTerm_sealed t δ (D.pair.sealed hρ (!dir))
  right := alignTerm_sealed t δ (D.pair.sealed hρ dir)
  V := V
  base := clip
  T := T
  port := port
  plain := plain
  rows l := (onBelt (m := m) G port pp l (a l) (last l)).gridSheet t δ ρ dir
  present _ := rfl
  future _ := rfl
  fill₁ _ := rfl
  fill₂ _ := rfl

local notation "reader" => beltReading D hρ play V clip t δ dir port plain pp a last T

/-- The compiled code agrees in each direction. The second index of
`beltCode` is written `!(!dir)` instead of `dir`. -/
theorem beltReading_code :
    HEq (reader).code (beltCode D hρ play V clip t δ (!dir)) := by
  cases dir <;> rfl

/-- The receiver keeps the entire rounded sheet at each window. -/
theorem beltReading_rows (l : ℕ) :
    ((reader).rows l).data =
      ((onBelt (m := m) G port pp l (a l) (last l)).sheet ρ (!dir)).data.rounded t δ := by
  cases dir <;> rfl

/-- The actual negative observation in `MarkedWindows.internal_belt` is
the negative reading of this receiver, independently of the last gates. -/
theorem beltReading_minus (q : ℝ) (l : ℕ) :
    (ValuedWindow.strike (ValuedReading.atWindow pp
      (beltCode D hρ play V clip t δ (!dir)).family) q).minus l =
      (reader).reading.minus q l := by
  cases dir <;> rfl

end
end SectionConjecture.LogBound.OperandSheets
