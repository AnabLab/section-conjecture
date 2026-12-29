import SectionConjecture.LogBound.FullRows.CompiledMarked
import SectionConjecture.LogBound.MarkedCatalogue.Prescribed

/-!
# Identify the compiled positive receiver with its original mark

Lemma 22.1, (22.3) and (23.3). Package the equality at an actual tuple
with the flag and scores that give this equality. The ambient bank of
windows can vary from one marked row to the next.
-/

set_option autoImplicit false


namespace SectionConjecture.LogBound.FullRows

noncomputable section

open Matrix OAI.NumberTheory.Transcendence VolumeComparison PeriodBounds Puiseux
open PadicSchanuel.LocalWeights Schanuel Schanuel.Presentation Schanuel.Window
open Schanuel.Pairing Pivot
open scoped Classical Kronecker

variable [HasFullValueGroup] {p : ℕ} [Fact p.Prime] {J K : Type} [Field K] [NumberField K]
  [Fintype J] {I R : Type} {u v : Term (Atom I R)} [Nonempty (Rows u v)] {N' : ℕ}
  {box : DenseValueField} {ι : Type} {W : ValuedEnvironment ι} {P : ℕ} [NeZero P] {m : ι → ℕ}
  [∀ i, NeZero (m i)] {X : Reg ι}

/-- The price of the positive marked test with the exact column scores of
the receiver program. No bound on this price is part of the identification. -/
def RowData.PositiveAt (d : RowData J K) (q : ℝ) (box : DenseValueField)
    (E : LocalPriceExtension p) (σ : K →+* ℂ_[p]) (x : J → ℂ_[p])
    (wind : J → ℕ) (slot : J → Fin N') {θ : ℝ} (Pr : NonarchimedeanPrice ℂ_[p] θ)
    (z : UnitGrid.Torus p N') (value : ℝ) : Prop :=
  letI : Nonempty (Rows d.u d.v) := ⟨Sum.inl none⟩
  ∃ (y : d.Y) (w : Cols d.u d.v ⊕ Fills → ℂ_[p]) (hw : ∀ c, w c ≠ 0),
    (d.mark true q).test.Scored (.frost box) θ 0 (E.ι ∘ w) ∧
    value = (ReceiverRows.row (d.mark true q).test y σ w x wind slot hw Pr).limit z

/-- At the physical window, take the original sweep ports, the two last
gates and the given score vector. The uncharged transfer is the identity. -/
theorem compiled_positiveAt [ValuedLatticeLaws]
    (A : ValuedReading.Compiled W ((belt P m).prod X) u v) (pp : Fin P)
    (T : Bool → ValuedAction.Gate W X) (Q : ValuedAction.Gate W ((rack m).prod X))
    (q C₁ C₂ : ℝ) (k : ι) (hθ : W.t k ≠ 0) (hC₁ : A.r false = C₁) (hC₂ : A.r true = C₂)
    (hY : (A.bank k).sites.Nonempty) (hQ : Q.matrix k = 1) (σ : K →+* ℂ_[p]) (x : J → ℂ_[p])
    (wind : J → ℕ) (slot : J → Fin N') (z : UnitGrid.Torus p N')
    (point : I → (Block (A.bank k).W.gen.portLayout J K)ˣ)
    (τ : R → Equiv.Perm (A.bank k).W.gen.portLayout.port)
    (L₁ L₂ : (Block (A.bank k).W.gen.portLayout J K)ˣ)
    (hG : ∀ b, AbsoluteM σ (fun j => x j * ReceiverRows.restrict slot z j ^ wind j)
      (atomGate point (fun j => glPerm (Puiseux J K) (τ j)) b).val)
    (hG' : ∀ b, AbsoluteM σ (fun j => x j * ReceiverRows.restrict slot z j ^ wind j)
      (atomGate point (fun j => glPerm (Puiseux J K) (τ j)) b).inv)
    (hA₁ : AbsoluteM σ (fun j => x j * ReceiverRows.restrict slot z j ^ wind j) L₁.val)
    (hA₁' : AbsoluteM σ (fun j => x j * ReceiverRows.restrict slot z j ^ wind j) L₁.inv)
    (hA₂ : AbsoluteM σ (fun j => x j * ReceiverRows.restrict slot z j ^ wind j) L₂.val)
    (hA₂' : AbsoluteM σ (fun j => x j * ReceiverRows.restrict slot z j ^ wind j) L₂.inv)
    (E : LocalPriceExtension p) (r : (belt P m) k × X k ≃ (A.bank k).Leg)
    (hW : (A.bank k).W.Plain r)
    (hV : ∀ b, (A.V b).matrix k = frozenUnit E σ
      (fun j => x j * ReceiverRows.restrict slot z j ^ wind j) r
      (atomGate point (fun j => glPerm (Puiseux J K) (τ j)) b) (hG b) (hG' b))
    (hT₁ : ScanReading.replicate (P * m k) ((T false).matrix k) = frozenUnit E σ
      (fun j => x j * ReceiverRows.restrict slot z j ^ wind j) r L₁ hA₁ hA₁')
    (hT₂ : ScanReading.replicate (P * m k) ((T true).matrix k) = frozenUnit E σ
      (fun j => x j * ReceiverRows.restrict slot z j ^ wind j) r L₂ hA₂ hA₂')
    (y : (A.bank k).sites) (w : Cols u v ⊕ Fills → ℂ_[p]) (hw : ∀ c, w c ≠ 0)
    (Pr : NonarchimedeanPrice ℂ_[p] (W.t k)) (hbell : W.bell k = ⟨W.t k, E.up Pr, .east⟩)
    (hsw : (marked (A.bank k).W.gen.portLayout u v point τ L₁ L₂
      (r.symm ⁻¹' presentSet pp m X k) (r.symm ⁻¹' futureSet pp m X k) true (A.bank k).sites hY
      q C₁ C₂).test.Scored (.frost box) (W.t k) 0 (E.ι ∘ w)) :
    RowData.PositiveAt
      ⟨(A.bank k).W.gen.portLayout, I, R, u, v, point, τ, L₁, L₂, r.symm ⁻¹' presentSet pp m X k,
       r.symm ⁻¹' futureSet pp m X k, (A.bank k).sites, hY, C₁, C₂⟩
      q box E σ x wind slot Pr z ((A.reading pp T Q).plus q k) :=
  ⟨y, w, hw, hsw, compiled_plus_eq_marked (box := box) A pp T Q q C₁ C₂ k hθ hC₁ hC₂ hY hQ
    σ x wind slot z point τ L₁ L₂ hG hG' hA₁ hA₁' hA₂ hA₂' E r hW hV hT₁ hT₂ y w hw Pr hbell hsw⟩

end
end SectionConjecture.LogBound.FullRows
