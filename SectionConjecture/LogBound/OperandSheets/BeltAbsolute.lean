import SectionConjecture.LogBound.OperandSheets.GridBelt

/-!
# Absolute convergence on the positive receiver belt

In the positive H reading of trmean 190–205 and trsync 165–176,
rounding leaves the gates unchanged. The direction of the reading
only selects which of the terminal gates occurs first.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.OperandSheets

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison PeriodBounds Puiseux
open PadicSchanuel.LocalWeights Schanuel Schanuel.Presentation Schanuel.Pairing
open FullRows OperandLetters
open scoped Classical

variable [HasFullValueGroup] {p : ℕ} [Fact p.Prime]
    {J L : Type} [Fintype J] [Field L] [NumberField L]
    {W : ValuedEnvironment ℕ} {P : ℕ} [NeZero P]
    {m : ℕ → ℕ} [∀ l, NeZero (m l)] {X : Reg ℕ} {D : Design}

/-- Extract convergence at the full tuple for every placed atom and
both last gates from the convergence premise of the marked witness. -/
theorem belt_absolute
    {F : ValuedReading.Product W X}
    {port : ∀ v, X v ≃ (F.wire v).gen.portLayout.port}
    {pp : Fin P} {l : ℕ}
    {a : Placement D ((receiverProduct (P := P) (m := m) F).bank l).W.gen.portLayout J L}
    {last : Bool → (Block ((receiverProduct (P := P) (m := m) F).bank l).W.gen.portLayout J L)ˣ}
    {ρ δ q : ℝ} {t : ℕ} {dir : Bool} {data : RowData J L}
    {σ : L →+* ℂ_[p]} {y : J → ℂ_[p]}
    (row : data = ((onBelt (m := m) F port pp l a last).sheet ρ (!dir)).data.rounded t δ)
    (h : let r := data.mark true q
         let ok := fun A : (Block r.M J L)ˣ => AbsoluteM σ y A.val ∧ AbsoluteM σ y A.inv
         (∀ i, ok (r.gate i)) ∧ ok r.L₁ ∧ ok r.L₂) :
    (∀ b, AbsoluteM σ y (a.gates b).val ∧ AbsoluteM σ y (a.gates b).inv) ∧
    (∀ b, AbsoluteM σ y (last b).val ∧ AbsoluteM σ y (last b).inv) := by
  subst data
  refine ⟨h.1, ?_⟩
  intro b
  cases dir <;> cases b <;> first | exact h.2.1 | exact h.2.2

end
end SectionConjecture.LogBound.OperandSheets
