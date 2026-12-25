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
* `readingGates`: the leaf gates of a reading from the gates of full rows at the windows: the
  clipping letter has the identity gate (`ValuedReading.Compiled.ho`), every other letter the
  frozen gate (`frozenGate`); `readingGates_clip`, `readingGates_matrix` (with `frozenUnit_eq_one`).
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

section Leaf

omit [CharZero K] [Nonempty (Rows u v)] in
/-- The frozen unit of the identity is the identity. -/
theorem frozenUnit_eq_one (E : LocalPriceExtension p) (σ : K →+* ℂ_[p]) (y : J → ℂ_[p])
    {X' P' : Type} [Fintype X'] [DecidableEq X'] [Fintype P'] [DecidableEq P'] (rel : X' ≃ P')
    (G : (Matrix P' P' (Puiseux J K))ˣ) (h : AbsoluteM σ y G.val) (h' : AbsoluteM σ y G.inv)
    (hG : G = 1) : frozenUnit E σ y rel G h h' = 1 := by
  refine Units.ext ?_
  rw [frozenUnit_val .full, hG, Units.val_one, Port.evalM_one, Matrix.submatrix_one_equiv,
    Units.val_one]

variable {R : Reg ι} {P' : ι → Type} [∀ k, Fintype (P' k)] [∀ k, DecidableEq (P' k)]

omit [CharZero K] [Nonempty (Rows u v)] in
/-- **The leaf gates of a reading from the gates of full rows.** At the windows `k` in `good`,
every letter other than the clipping letter `o` has the frozen unit of its gate `G k a` at the
embedded tuple `y k`, relabelled along `rel k` (`frozenGate`); the clipping letter has the
identity gate. -/
def readingGates (W : ValuedEnvironment ι) (R : Reg ι) (P' : ι → Type) [∀ k, Fintype (P' k)]
    [∀ k, DecidableEq (P' k)] (E : ι → LocalPriceExtension p) (σ : ι → K →+* ℂ_[p])
    (y : ι → J → ℂ_[p]) (rel : ∀ k, R k ≃ P' k)
    (G : ∀ k, α → (Matrix (P' k) (P' k) (Puiseux J K))ˣ) (good : ι → Prop)
    (h : ∀ k, good k → ∀ a, AbsoluteM (σ k) (y k) (G k a).val)
    (h' : ∀ k, good k → ∀ a, AbsoluteM (σ k) (y k) (G k a).inv)
    (hb : ∀ a, ∃ c : ℝ, ∀ᶠ k in W.U, ∃ hk : good k,
      MatrixHeight.LocalBound (.fin valuationPlace) (c / W.t k)
        (frozenUnit (E k) (σ k) (y k) (rel k) (G k a) (h k hk a) (h' k hk a)).val ∧
      MatrixHeight.LocalBound (.fin valuationPlace) (c / W.t k)
        (frozenUnit (E k) (σ k) (y k) (rel k) (G k a) (h k hk a) (h' k hk a)).inv)
    (o a : α) : ValuedAction.Gate W R :=
  if a = o then ValuedAction.Gate.identity W R else
    frozenGate W R P' E σ y rel (fun k => G k a) good (fun k hk => h k hk a)
      (fun k hk => h' k hk a) (hb a)

omit [CharZero K] [Nonempty (Rows u v)] in
/-- The clipping letter has the identity gate. -/
theorem readingGates_clip (E : ι → LocalPriceExtension p) (σ : ι → K →+* ℂ_[p])
    (y : ι → J → ℂ_[p]) (rel : ∀ k, R k ≃ P' k)
    (G : ∀ k, α → (Matrix (P' k) (P' k) (Puiseux J K))ˣ) (good : ι → Prop) (h h' hb)
    (o : α) : readingGates W R P' E σ y rel G good h h' hb o o = ValuedAction.Gate.identity W R :=
  ite_eq_left rfl

omit [CharZero K] [Nonempty (Rows u v)] in
/-- **On a good window, every leaf gate is the frozen unit of its gate**, provided the clipping
letter has the identity gate there. -/
theorem readingGates_matrix (E : ι → LocalPriceExtension p) (σ : ι → K →+* ℂ_[p])
    (y : ι → J → ℂ_[p]) (rel : ∀ k, R k ≃ P' k)
    (G : ∀ k, α → (Matrix (P' k) (P' k) (Puiseux J K))ˣ) (good : ι → Prop) (h h' hb)
    (o : α) {k : ι} (hk : good k) (hG : G k o = 1) (a : α) :
    (readingGates W R P' E σ y rel G good h h' hb o a).matrix k =
      frozenUnit (E k) (σ k) (y k) (rel k) (G k a) (h k hk a) (h' k hk a) := by
  unfold readingGates
  split_ifs with ha
  · subst ha
    exact (frozenUnit_eq_one (E k) (σ k) (y k) (rel k) _ _ _ hG).symm
  · exact frozenGate_matrix W R P' E σ y rel (fun k => G k a) good _ _ (hb a) hk

end Leaf

end

end SectionConjecture.LogBound.FullRows
