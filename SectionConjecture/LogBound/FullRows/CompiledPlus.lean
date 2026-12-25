import SectionConjecture.LogBound.FullRows.EvaluatePlus
import SectionConjecture.LogBound.FullRows.CompiledMinus

/-!
# The positive full row of a compiled reading

Lemma 22.1 (`lem:compile5`), equations (22.1)–(22.3), at a receiver, for the positive sign. A
compiled reading (`ValuedReading.Compiled.reading`) has at the window `k`:

* the last gates `1 ⊗ T_b` of the passive gates `T`, replicated over the belt
  (`ScanReading.gates`);
* the block `embed · Q · read` of the frequency cut (`Gain.Cut.block`).

The present permutation is absorbed into a last permutation that is the same for all windows
(flagpivot.tex l.56–99, trmean.tex l.77–88), so the transfer `Q` is the identity at the window.
Then the block is the `0/1` projection onto the present coordinates of the window:

* `Gain.Cut.embed_mul_read`: `embed · read = nonpast − future` for every cut;
* `block_eq_proj`: the block of a compiled reading with identity transfer at `k` is
  `proj (presentSet …)`, from `Frequency.nonpast_eq_proj` and `Frequency.future_eq_proj`. This is
  the relabelled frozen evaluation of the full row's `qProj = proj present` (`FullRows.marked`).

So if the leaf gates and the replicated last gates are the frozen units of the gates and last
gates of a full row, relabelled along a plain wire, the positive price `plus q k` of the reading is
the hub limit at `z` of the receiver row of the positive full row (`compiled_plus_eq_limit`).
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.Gain.Cut

open Matrix OAI.NumberTheory.Transcendence Schanuel Schanuel.Presentation

variable {ι : Type} {X Y A : Frame ι} (c : Cut X Y A)

/-- Including the present after reading it is the nonpast projector minus the future one. -/
theorem embed_mul_read (i : ι) : c.embed i * c.read i = c.nonpast i - c.future i := by
  simp only [embed, read, nonpast, future, tail, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
    Matrix.mul_assoc, sub_sub_cancel]

end SectionConjecture.LogBound.Gain.Cut

namespace SectionConjecture.LogBound.FullRows

noncomputable section

open Matrix OAI.NumberTheory.Transcendence VolumeComparison PeriodBounds Puiseux
open PadicSchanuel.LocalWeights Schanuel Schanuel.Presentation Schanuel.Window
open Schanuel.Pairing Pivot
open scoped Classical Kronecker

variable [HasFullValueGroup] {p : ℕ} [Fact p.Prime] {J K : Type} [Field K] [CharZero K]
  [Fintype J] {α : Type} {u v : Term α} [Nonempty (Rows u v)] {N' : ℕ} {box : DenseValueField}
  {ι : Type} {W : ValuedEnvironment ι} {P : ℕ} [NeZero P] {m : ι → ℕ} [∀ i, NeZero (m i)]
  {X : Reg ι}

omit [Nonempty (Rows u v)] in
/-- **With identity transfer, the block of a compiled reading is the present projection.** -/
theorem block_eq_proj [ValuedLatticeLaws]
    (A : ValuedReading.Compiled W ((belt P m).prod X) u v) (pp : Fin P)
    (T : Bool → ValuedAction.Gate W X) (Q : ValuedAction.Gate W ((rack m).prod X)) (k : ι)
    (hQ : Q.matrix k = 1) :
    (A.reading pp T Q).block k = proj ℂ (presentSet pp m X k) := by
  change (Frequency.split pp m X).embed k * ((Q.matrix k).val * (Frequency.split pp m X).read k)
    = _
  rw [hQ, Units.val_one, Matrix.one_mul, Gain.Cut.embed_mul_read, Frequency.nonpast_eq_proj,
    Frequency.future_eq_proj]
  ext a b
  simp only [proj, Matrix.sub_apply, diagonal_apply, presentSet]
  by_cases hab : a = b
  · subst hab
    have hsub := Frequency.range_port_subset pp (m := m) k
    by_cases ha : ∃ y, port pp (m k) y = a.1
    · have hs : ∃ y, seat pp (m k) y = a.1 := hsub ha
      simp [ha, hs]
    · have ha' : ∀ y, ¬port pp (m k) y = a.1 := fun y hy => ha ⟨y, hy⟩
      by_cases hs : ∃ y, seat pp (m k) y = a.1 <;> simp [ha', hs]
  · simp [hab]

omit [CharZero K] [Nonempty (Rows u v)] in
/-- The block of a compiled reading with identity transfer is the relabelled frozen evaluation
of the projection onto the present ports, the `qProj` of the full row. -/
theorem block_eq_frozen [ValuedLatticeLaws]
    (A : ValuedReading.Compiled W ((belt P m).prod X) u v) (pp : Fin P)
    (T : Bool → ValuedAction.Gate W X) (Q : ValuedAction.Gate W ((rack m).prod X)) (k : ι)
    (hQ : Q.matrix k = 1) (E : LocalPriceExtension p) (σ : K →+* ℂ_[p]) (y : J → ℂ_[p])
    {P' : Type} [Fintype P'] [DecidableEq P'] (r : (belt P m) k × X k ≃ P') :
    (A.reading pp T Q).block k = ((Port.frozen box E σ fun j => glaze E (y j)).evalM
      (proj (Puiseux J K) (r.symm ⁻¹' presentSet pp m X k))).submatrix r r := by
  rw [block_eq_proj A pp T Q k hQ, frozen_proj]
  ext a b
  simp only [proj, diagonal_apply, Set.mem_preimage, Equiv.symm_apply_apply]

/-- **The positive full row of a compiled reading.** At the window `k`, let the leaf gates of
the compiled program `A` be the frozen units of the gates `G` of a full row at the embedded tuple
`x · z_{slot}^{wind}`, and the last gates `1 ⊗ T_b` the frozen units of the last gates `L₁`, `L₂`,
all relabelled along a plain wire `r`. Let the transfer be the identity at `k` and the clipping
bounds be `C₁` and `C₂`. Then the positive price `plus q k` of the reading is the hub limit at `z`
of the receiver row of the positive full row with the gates `G`, the last gates `L₁`, `L₂`, the
projection onto the present ports as `qProj`, the fills of the window pushed forward along `r`
and the column scores `canonicalScore u v q C₁ C₂`, at the lifted price and the east hub. -/
theorem compiled_plus_eq_limit [ValuedLatticeLaws]
    (A : ValuedReading.Compiled W ((belt P m).prod X) u v) (pp : Fin P)
    (T : Bool → ValuedAction.Gate W X) (Q : ValuedAction.Gate W ((rack m).prod X))
    (q C₁ C₂ : ℝ) (k : ι) (hθ : W.t k ≠ 0) (hC₁ : A.r false = C₁) (hC₂ : A.r true = C₂)
    (hY : (A.bank k).sites.Nonempty) (hQ : Q.matrix k = 1)
    (σ : K →+* ℂ_[p]) (x : J → ℂ_[p]) (wind : J → ℕ) (slot : J → Fin N')
    (z : UnitGrid.Torus p N') (G : α → (Block (A.bank k).W.gen.portLayout J K)ˣ)
    (L₁ L₂ : (Block (A.bank k).W.gen.portLayout J K)ˣ)
    (hG : ∀ b, AbsoluteM σ (fun j => x j * ReceiverRows.restrict slot z j ^ wind j) (G b).val)
    (hG' : ∀ b, AbsoluteM σ (fun j => x j * ReceiverRows.restrict slot z j ^ wind j) (G b).inv)
    (hA₁ : AbsoluteM σ (fun j => x j * ReceiverRows.restrict slot z j ^ wind j) L₁.val)
    (hA₁' : AbsoluteM σ (fun j => x j * ReceiverRows.restrict slot z j ^ wind j) L₁.inv)
    (hA₂ : AbsoluteM σ (fun j => x j * ReceiverRows.restrict slot z j ^ wind j) L₂.val)
    (hA₂' : AbsoluteM σ (fun j => x j * ReceiverRows.restrict slot z j ^ wind j) L₂.inv)
    (E : LocalPriceExtension p) (r : (belt P m) k × X k ≃ (A.bank k).Leg)
    (hW : (A.bank k).W.Plain r)
    (hV : ∀ b, (A.V b).matrix k = frozenUnit E σ
      (fun j => x j * ReceiverRows.restrict slot z j ^ wind j) r (G b) (hG b) (hG' b))
    (hT₁ : ScanReading.replicate (P * m k) ((T false).matrix k) = frozenUnit E σ
      (fun j => x j * ReceiverRows.restrict slot z j ^ wind j) r L₁ hA₁ hA₁')
    (hT₂ : ScanReading.replicate (P * m k) ((T true).matrix k) = frozenUnit E σ
      (fun j => x j * ReceiverRows.restrict slot z j ^ wind j) r L₂ hA₂ hA₂')
    (y : (A.bank k).sites) (w : Cols u v ⊕ Fills → ℂ_[p]) (hw : ∀ c, w c ≠ 0)
    (Pr : NonarchimedeanPrice ℂ_[p] (W.t k)) (hbell : W.bell k = ⟨W.t k, E.up Pr, .east⟩)
    (hsw : (row u v G L₁ L₂ (proj (Puiseux J K) (r.symm ⁻¹' presentSet pp m X k))
      (proj (Puiseux J K) (r.symm ⁻¹' futureSet pp m X k))
      (proj (Puiseux J K) (r.symm ⁻¹' presentSet pp m X k ∪ r.symm ⁻¹' futureSet pp m X k))
      true hY (canonicalScore u v q C₁ C₂)).Scored (.frost box) (W.t k) 0 (E.ι ∘ w)) :
    (A.reading pp T Q).plus q k = (ReceiverRows.row (row u v G L₁ L₂
      (proj (Puiseux J K) (r.symm ⁻¹' presentSet pp m X k))
      (proj (Puiseux J K) (r.symm ⁻¹' futureSet pp m X k))
      (proj (Puiseux J K) (r.symm ⁻¹' presentSet pp m X k ∪ r.symm ⁻¹' futureSet pp m X k))
      true hY (canonicalScore u v q C₁ C₂)) y σ w x wind slot hw Pr).limit z :=
  plus_eq_limit_of_absolute (box := box) (A.reading pp T Q) q C₁ C₂ k hθ hC₁ hC₂ hY σ x wind
    slot z G L₁ L₂ _ _ _ hG hG' hA₁ hA₁' hA₂ hA₂' (absoluteM_proj_at σ _ _)
    (absoluteM_proj_at σ _ _) (absoluteM_proj_at σ _ _) E r hW
    (fun b => by
      change ((A.V b).matrix k).val = _
      rw [hV b]
      exact frozenUnit_val box E σ _ r (G b) (hG b) (hG' b))
    (fills_false_eq pp m X box E σ _ k r) (fills_true_eq pp m X box E σ _ k r)
    (by
      change (ScanReading.replicate (P * m k) ((T false).matrix k)).val = _
      rw [hT₁]
      exact frozenUnit_val box E σ _ r L₁ hA₁ hA₁')
    (by
      change (ScanReading.replicate (P * m k) ((T true).matrix k)).val = _
      rw [hT₂]
      exact frozenUnit_val box E σ _ r L₂ hA₂ hA₂')
    (block_eq_frozen A pp T Q k hQ E σ _ r) y w hw Pr hbell hsw

end

end SectionConjecture.LogBound.FullRows
