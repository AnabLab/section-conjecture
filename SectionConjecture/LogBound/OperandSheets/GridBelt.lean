import SectionConjecture.LogBound.OperandSheets.Belts
import SectionConjecture.LogBound.PriceChange.Plain
import SectionConjecture.LogBound.TorusLevels.GateReadings

/-!
# Price a sheet on the receiver belt in both orders

Trmean 190–205 and trsync 165–176. Round the two terms and both
floors before taking the strike. The belt, site and leaf gates are
unchanged when reversing the two operands.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.OperandSheets

noncomputable section

open Matrix OAI.NumberTheory.Transcendence VolumeComparison PeriodBounds Puiseux
open PadicSchanuel.LocalWeights Schanuel Schanuel.Presentation Schanuel.Window
open Schanuel.Pairing Pivot PriceRows FullRows OperandLetters ValuedAction
open scoped Classical Kronecker

variable [HasFullValueGroup] [ValuedLatticeLaws] {p : ℕ} [Fact p.Prime]
    {J K : Type} [Fintype J] [Field K] [NumberField K]
    {W : ValuedEnvironment ℕ} {P : ℕ} [NeZero P]
    {m : ℕ → ℕ} [∀ l, NeZero (m l)] {X : Reg ℕ}
    (D : Design) {ρ : ℝ} (hρ : 0 < ρ) {G : ValuedReading.Product W X} (play : G.Plays)
    (V : D.α → Gate W ((belt P m).prod X)) (clip : V D.pair.o = Gate.identity W _)
    (t : ℕ) (δ : ℝ) (fst : Bool)

/-- The rounded code used for the receiver, starting with the operand
indexed by `fst`. In forward order this index is false. -/
def beltCode : ValuedReading.Compiled W ((belt P m).prod X)
    (alignTerm t δ (D.pair.term ρ fst)) (alignTerm t δ (D.pair.term ρ (!fst))) :=
  WireScan.compile (r := fun b => align t δ (D.pair.radius ρ (if b then !fst else fst)))
    play (alignTerm_sealed t δ (D.pair.sealed hρ fst))
    (alignTerm_sealed t δ (D.pair.sealed hρ (!fst))) clip

variable (port : ∀ l, X l ≃ (G.wire l).gen.portLayout.port)
    (plain : ∀ l, (G.wire l).Plain (port l)) (pp : Fin P) (l : ℕ)

local notation "code₀" => beltCode D hρ play V clip t δ fst

variable (a : Placement D ((receiverProduct (P := P) (m := m) G).bank l).W.gen.portLayout J K)
    (last : Bool → (Block ((receiverProduct (P := P) (m := m) G).bank l).W.gen.portLayout J K)ˣ)
    (q : ℝ) (E : LocalPriceExtension p) (σ : K →+* ℂ_[p]) (x : J → ℂ_[p])
    (wind : J → ℕ) {N : ℕ} (slot : J → Fin N)
    (z : UnitGrid.Torus p N) {θ : ℝ} (Pr : NonarchimedeanPrice ℂ_[p] θ)

local notation "d₀" => RowData.rounded (InternalSheets.SheetRow.data (Window.sheet
  (onBelt (m := m) G port pp l a last) ρ fst)) t δ

variable (conv : ∀ b, AbsoluteM σ (fun j => x j * ReceiverRows.restrict slot z j ^ wind j)
      (a.gates b).val)
    (inv : ∀ b, AbsoluteM σ (fun j => x j * ReceiverRows.restrict slot z j ^ wind j)
      (a.gates b).inv)
    (leaf : ∀ b, (V b).matrix l = frozenUnit E σ
      (fun j => x j * ReceiverRows.restrict slot z j ^ wind j)
      (receiverLeg (P := P) (m := m) G port l) (a.gates b) (conv b) (inv b))
    (charge : W.t l = θ)
    (bell : W.bell l = ⟨W.t l, E.up (RowLaws.Parameters.atCharge Pr charge.symm), .east⟩)

include plain leaf bell in
/-- On the internal expansion neither terminal gate is used. -/
theorem belt_minus
    (scored : ((d₀).mark false q).test.Scored (.frost .full) θ 0
      (E.ι ∘ frostScalars p ((d₀).mark false q).test.score θ)) :
    (ValuedWindow.strike (ValuedReading.atWindow pp (code₀).family) q).minus l =
      ((d₀).hub q false σ x wind slot Pr).limit z := by
  let : Nonempty (Rows (alignTerm t δ (D.pair.term ρ fst))
      (alignTerm t δ (D.pair.term ρ (!fst)))) := ⟨Sum.inl none⟩
  exact compiled_hub_minus code₀ pp q l d₀ E σ x wind slot z Pr
    ⟨_, ((receiverProduct (P := P) (m := m) G).bank l).anchor.property⟩
    a.point a.ref (last fst) (last (!fst)) (receiverLeg (P := P) (m := m) G port l) rfl
    conv inv (plain_receiverLeg G port plain l) leaf charge bell scored

include plain leaf bell in
/-- Price the positive row with the same code, using the replicated
terminal gates in the chosen order. -/
theorem belt_plus (T : Bool → Gate W X) (Q : Gate W ((rack m).prod X))
    (transfer : Q.matrix l = 1)
    (hA : ∀ b, AbsoluteM σ (fun j => x j * ReceiverRows.restrict slot z j ^ wind j) (last b).val)
    (hA' : ∀ b, AbsoluteM σ (fun j => x j * ReceiverRows.restrict slot z j ^ wind j) (last b).inv)
    (hT : ∀ b, ScanReading.replicate (P * m l) ((T b).matrix l) =
      frozenUnit E σ (fun j => x j * ReceiverRows.restrict slot z j ^ wind j)
      (receiverLeg (P := P) (m := m) G port l) (last b) (hA b) (hA' b))
    (scored : ((d₀).mark true q).test.Scored (.frost .full) θ 0
      (E.ι ∘ frostScalars p ((d₀).mark true q).test.score θ)) :
    ((code₀).reading pp (fun b => T (if b then !fst else fst)) Q).plus q l =
      ((d₀).hub q true σ x wind slot Pr).limit z := by
  let : Nonempty (Rows (alignTerm t δ (D.pair.term ρ fst))
      (alignTerm t δ (D.pair.term ρ (!fst)))) := ⟨Sum.inl none⟩
  exact compiled_hub_plus code₀ pp (fun b => T (if b then !fst else fst)) Q q l d₀
    E σ x wind slot z Pr transfer
    ⟨_, ((receiverProduct (P := P) (m := m) G).bank l).anchor.property⟩
    a.point a.ref (last fst) (last (!fst)) (receiverLeg (P := P) (m := m) G port l) rfl conv inv
    (hA fst) (hA' fst) (hA (!fst)) (hA' (!fst))
    (plain_receiverLeg G port plain l) leaf (hT fst) (hT (!fst)) charge bell scored

end
end SectionConjecture.LogBound.OperandSheets
