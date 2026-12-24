import SectionConjecture.LogBound.FullRows.ReadingGates
import SectionConjecture.LogBound.FullRows.WindowFills
import SectionConjecture.LogBound.ValuedReading.Compiled

/-!
# The negative full row of a compiled reading

Lemma 22.1 (`lem:compile5`), equations (22.1)–(22.3), at a receiver. A compiled reading
(`ValuedReading.Compiled.reading`) reads its windows from the compiled family
(`atWindow`): at the window `k`, the leaf gates are the matrices `(A.V a).matrix k`, the fills
are the window fills (`ScanReading.fills`) and the floors are the clipping bounds `A.r`. Suppose
that at the window `k` the leaf gates are the frozen units of the gates `G` of a full row at the
embedded tuple, relabelled along a plain wire `r`. Then the internal price `minus q k` of the
reading is the hub limit at `z` of the receiver row of the negative full row with the gates `G`,
the fills `Π_{1,>}` and `Π₂ + Π_{2,>}` of the window pushed forward along `r`
(`FullRows.fills_false_eq`, `FullRows.fills_true_eq`), and the column scores
`canonicalScore u v q C₁ C₂`.

* `compiled_minus_eq_limit`.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.FullRows

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison PeriodBounds Puiseux
open PadicSchanuel.LocalWeights Schanuel Schanuel.Presentation Schanuel.Window
open Schanuel.Pairing Pivot
open scoped Classical

variable [HasFullValueGroup] {p : ℕ} [Fact p.Prime] {J K : Type} [Field K] [CharZero K]
  [Fintype J] {α : Type} {u v : Term α} [Nonempty (Rows u v)] {N' : ℕ} {box : DenseValueField}
  {ι : Type} {W : ValuedEnvironment ι} {P : ℕ} [NeZero P] {m : ι → ℕ} [∀ i, NeZero (m i)]
  {X : Reg ι}

omit [HasFullValueGroup] [CharZero K] [Nonempty (Rows u v)] in
/-- A projection of series converges absolutely everywhere. -/
theorem absoluteM_proj_at (σ : K →+* ℂ_[p]) (y : J → ℂ_[p]) {Z : Type} (S : Set Z)
    [DecidableEq Z] {_ : DecidablePred (· ∈ S)} : AbsoluteM σ y (proj (Puiseux J K) S) := by
  intro i j
  rw [← proj_map (absoluteRing σ y).subtype S]
  exact ((proj (absoluteRing σ y) S) i j).2

/-- **The negative full row of a compiled reading.** At the window `k`, let the leaf gates of
the compiled program `A` be the frozen units of the gates `G` of a full row at the embedded tuple
`x · z_{slot}^{wind}`, relabelled along a plain wire `r`, and let the clipping bounds be `C₁` and
`C₂`. Then the internal price `minus q k` of the reading is the hub limit at `z` of the receiver
row of the negative full row with the gates `G`, the fills of the window pushed forward along `r`
and the column scores `canonicalScore u v q C₁ C₂`, at the lifted price and the east hub. -/
theorem compiled_minus_eq_limit [ValuedLatticeLaws]
    (A : ValuedReading.Compiled W ((belt P m).prod X) u v) (pp : Fin P) (T : Bool → ValuedAction.Gate W X)
    (Q : ValuedAction.Gate W ((rack m).prod X)) (q C₁ C₂ : ℝ) (k : ι) (hθ : W.t k ≠ 0)
    (hC₁ : A.r false = C₁) (hC₂ : A.r true = C₂) (hY : (A.bank k).sites.Nonempty)
    (σ : K →+* ℂ_[p]) (x : J → ℂ_[p]) (wind : J → ℕ) (slot : J → Fin N')
    (z : UnitGrid.Torus p N') (G : α → (Block (A.bank k).W.gen.portLayout J K)ˣ)
    (hG : ∀ b, AbsoluteM σ (fun j => x j * ReceiverRows.restrict slot z j ^ wind j) (G b).val)
    (hG' : ∀ b, AbsoluteM σ (fun j => x j * ReceiverRows.restrict slot z j ^ wind j) (G b).inv)
    (E : LocalPriceExtension p) (r : (belt P m) k × X k ≃ (A.bank k).Leg)
    (hW : (A.bank k).W.Plain r)
    (hV : ∀ b, (A.V b).matrix k = frozenUnit E σ
      (fun j => x j * ReceiverRows.restrict slot z j ^ wind j) r (G b) (hG b) (hG' b))
    (L₁ L₂ : (Block (A.bank k).W.gen.portLayout J K)ˣ)
    (qProj : Block (A.bank k).W.gen.portLayout J K) (y : (A.bank k).sites)
    (w : Cols u v ⊕ Fills → ℂ_[p]) (hw : ∀ c, w c ≠ 0) (Pr : NonarchimedeanPrice ℂ_[p] (W.t k))
    (hbell : W.bell k = ⟨W.t k, E.up Pr, .east⟩)
    (hsw : (row u v G L₁ L₂ qProj (proj (Puiseux J K) (r.symm ⁻¹' futureSet pp m X k))
      (proj (Puiseux J K) (r.symm ⁻¹' presentSet pp m X k ∪ r.symm ⁻¹' futureSet pp m X k))
      false hY (canonicalScore u v q C₁ C₂)).Scored (.frost box) (W.t k) 0 (E.ι ∘ w)) :
    (A.reading pp T Q).minus q k = (ReceiverRows.row (row u v G L₁ L₂ qProj
      (proj (Puiseux J K) (r.symm ⁻¹' futureSet pp m X k))
      (proj (Puiseux J K) (r.symm ⁻¹' presentSet pp m X k ∪ r.symm ⁻¹' futureSet pp m X k))
      false hY (canonicalScore u v q C₁ C₂)) y σ w x wind slot hw Pr).limit z :=
  minus_eq_limit_of_absolute (box := box) (A.reading pp T Q) q C₁ C₂ k hθ hC₁ hC₂ hY σ x wind
    slot z G _ _ hG hG' (absoluteM_proj_at σ _ _) (absoluteM_proj_at σ _ _) E r hW
    (fun b => by
      change ((A.V b).matrix k).val = _
      rw [hV b]
      exact frozenUnit_val box E σ _ r (G b) (hG b) (hG' b))
    (fills_false_eq pp m X box E σ _ k r) (fills_true_eq pp m X box E σ _ k r)
    L₁ L₂ qProj y w hw Pr hbell hsw

end

end SectionConjecture.LogBound.FullRows
