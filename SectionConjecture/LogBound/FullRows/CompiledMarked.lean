import SectionConjecture.LogBound.FullRows.CompiledPlus
import SectionConjecture.LogBound.FullRows.Marked

/-!
# The marked full rows of a compiled reading

trmean.tex §`sec:compile5`, `lem:compile5` and `eq:sign5`; trchoice.tex §23.1, item 4. The
marked full row (`FullRows.marked`) of an instruction at a window is the full row (22.3) whose
port layout is the layout of the window's wire product (`(A.bank k).W.gen.portLayout`), whose
flags are its sites, and whose present and future ports are the coordinates of the window pushed
forward along a plain wire `r` (`presentSet`, `futureSet`). So this is "the actual full row" of the
compiled reading at the window. Suppose the leaf gates of the reading at the window are the frozen
units of the atom gates (`atomGate`) at the embedded tuple, and for the positive sign the last
gates are those of the mark and the transfer is the identity. Then both prices of the reading are
the hub limits of the receiver rows of the marked tests:

* `compiled_minus_eq_marked`: `minus q k` and the negative marked row;
* `compiled_plus_eq_marked`: `plus q k` and the positive marked row.

The tests here are definitionally those of `compiled_minus_eq_limit` and `compiled_plus_eq_limit`.
A block of these marks is a `PriceRows.Suite` (`FullRows.suite`, with `marked_bounded`), and the
receiver rows are the rows of `FrostTest.row` on it, whose best values are the receiver values
(`FrostTest.values_eq`).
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

/-- **The negative price of a compiled reading is the receiver limit of its marked row.** At the
window `k`, let the leaf gates be the frozen units of the atom gates of the marking (the point
gates and the prepared references) at the embedded tuple, relabelled along a plain wire `r`.
Then `minus q k` is the hub limit at `z` of the receiver row of the negative marked full row on
the window's port layout and sites, with the window's present and future ports. -/
theorem compiled_minus_eq_marked [ValuedLatticeLaws]
    (A : ValuedReading.Compiled W ((belt P m).prod X) u v) (pp : Fin P)
    (T : Bool → ValuedAction.Gate W X) (Q : ValuedAction.Gate W ((rack m).prod X))
    (q C₁ C₂ : ℝ) (k : ι) (hθ : W.t k ≠ 0) (hC₁ : A.r false = C₁) (hC₂ : A.r true = C₂)
    (hY : (A.bank k).sites.Nonempty) (σ : K →+* ℂ_[p]) (x : J → ℂ_[p]) (wind : J → ℕ)
    (slot : J → Fin N') (z : UnitGrid.Torus p N')
    (point : I → (Block (A.bank k).W.gen.portLayout J K)ˣ)
    (τ : R → Equiv.Perm (A.bank k).W.gen.portLayout.port)
    (L₁ L₂ : (Block (A.bank k).W.gen.portLayout J K)ˣ)
    (hG : ∀ b, AbsoluteM σ (fun j => x j * ReceiverRows.restrict slot z j ^ wind j)
      (atomGate point (fun j => glPerm (Puiseux J K) (τ j)) b).val)
    (hG' : ∀ b, AbsoluteM σ (fun j => x j * ReceiverRows.restrict slot z j ^ wind j)
      (atomGate point (fun j => glPerm (Puiseux J K) (τ j)) b).inv)
    (E : LocalPriceExtension p) (r : (belt P m) k × X k ≃ (A.bank k).Leg)
    (hW : (A.bank k).W.Plain r)
    (hV : ∀ b, (A.V b).matrix k = frozenUnit E σ
      (fun j => x j * ReceiverRows.restrict slot z j ^ wind j) r
      (atomGate point (fun j => glPerm (Puiseux J K) (τ j)) b) (hG b) (hG' b))
    (y : (A.bank k).sites) (w : Cols u v ⊕ Fills → ℂ_[p]) (hw : ∀ c, w c ≠ 0)
    (Pr : NonarchimedeanPrice ℂ_[p] (W.t k)) (hbell : W.bell k = ⟨W.t k, E.up Pr, .east⟩)
    (hsw : (marked (A.bank k).W.gen.portLayout u v point τ L₁ L₂
      (r.symm ⁻¹' presentSet pp m X k) (r.symm ⁻¹' futureSet pp m X k) false (A.bank k).sites hY
      q C₁ C₂).test.Scored (.frost box) (W.t k) 0 (E.ι ∘ w)) :
    (A.reading pp T Q).minus q k = (ReceiverRows.row (marked (A.bank k).W.gen.portLayout u v
      point τ L₁ L₂ (r.symm ⁻¹' presentSet pp m X k) (r.symm ⁻¹' futureSet pp m X k) false
      (A.bank k).sites hY q C₁ C₂).test y σ w x wind slot hw Pr).limit z :=
  compiled_minus_eq_limit (box := box) A pp T Q q C₁ C₂ k hθ hC₁ hC₂ hY σ x wind slot z _ hG hG'
    E r hW hV L₁ L₂ _ y w hw Pr hbell hsw

/-- **The positive price of a compiled reading is the receiver limit of its marked row.** As in
`compiled_minus_eq_marked`; moreover the transfer is the identity at the window, and the
replicated last gates `1 ⊗ T_b` are the frozen units of the mark's last gates `L₁`, `L₂`. -/
theorem compiled_plus_eq_marked [ValuedLatticeLaws]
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
    (A.reading pp T Q).plus q k = (ReceiverRows.row (marked (A.bank k).W.gen.portLayout u v
      point τ L₁ L₂ (r.symm ⁻¹' presentSet pp m X k) (r.symm ⁻¹' futureSet pp m X k) true
      (A.bank k).sites hY q C₁ C₂).test y σ w x wind slot hw Pr).limit z :=
  compiled_plus_eq_limit (box := box) A pp T Q q C₁ C₂ k hθ hC₁ hC₂ hY hQ σ x wind slot z _ L₁ L₂
    hG hG' hA₁ hA₁' hA₂ hA₂' E r hW hV hT₁ hT₂ y w hw Pr hbell hsw

end

end SectionConjecture.LogBound.FullRows
