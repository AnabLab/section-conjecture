import SectionConjecture.LogBound.SeedEstimates.SamplePages
import SectionConjecture.LogBound.MarkedWires.CentralBand

/-!
# The two sampled pages at arithmetic size w²

trmark 7–64 and Proof-Bands §§5–6. The moving page uses the preimage
of the marked band under the common digit shift. The scalar page uses
the displayed band. The number of seats is fixed for all markings
before the depth and tolerance, including at the rounded endpoints.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.SamplePages

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds Schanuel
open OAI.AlgebraicGeometry.ZilberPink Grid
open HodgeBounds HodgeBounds.DiagramBounds Arena DigitWindows Circuit Seating MarkedWires
open scoped Alphabet

variable (b : CentralBand) (w : ℕ)

/-- The actual digit count, including the cost of rounding, for
each arithmetic size above one. -/
theorem length_bound (hw : 2 ≤ w ^ 2) :
    ((b.band w).len : ℝ) ≤ b.width / Real.log 2 * Real.log (↑(w ^ 2 : ℕ) : ℝ) := by
  have hn : (2 : ℝ) ≤ ↑(w ^ 2 : ℕ) := by exact_mod_cast hw
  have h := ScalarCopy.Fits.rounded (J := b.cuts (w ^ 2))
    (x := -(b.span * Real.log (↑(w ^ 2 : ℕ) : ℝ)))
    (y := b.span * Real.log (↑(w ^ 2 : ℕ) : ℝ)) rfl rfl
  rw [div_mul_eq_mul_div, le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
  unfold CentralBand.width CentralBand.band
  linarith [Real.log_le_log (by norm_num) hn]

variable {J : Type} [Finite J] {W : J → Type} [∀ j, Finite (W j)]

variable (W) in
/-- One format for every mixture of preimage and ordinary bands.
The chosen pattern and the grades can still depend on the marking. -/
theorem central_format :
    ∃ N : ℕ, ∀ w : ℕ, 2 ≤ w ^ 2 → ∀ {K : J → Region},
      (∀ j, (K j).len ≤ (b.band w).len) →
      ∀ {B : Type} {I : B → Type} {R : B → ℕ → Type}
        (v : ∀ j, Block I R (W j) (K j)), (sources v).Fits N (w ^ 2 : ℕ) := by
  obtain ⟨N, hN⟩ := format W (b.width / Real.log 2)
  refine ⟨N, fun w hw K h => hN (by exact_mod_cast (le_trans (by decide : 1 ≤ 2) hw))
    (fun j => (Nat.cast_le.mpr (h j)).trans (length_bound b w hw))⟩

variable (D : Groups.FI)

/-- Undo the shift defining the preimage, restoring the actual
marked register. -/
def restore : (Band.regionWire (b.preimage w) D).X ≃+ (Band.regionWire (b.band w) D).X :=
  (((b.band w).all (D.α × Bool)).slide (fun _ => -b.move (w ^ 2))).symm

theorem restore_val (x : (Band.regionWire (b.preimage w) D).X) (i : D.α × Bool) :
    (restore b w D x i).val = (x i).val := by
  let e := ((b.band w).all (D.α × Bool)).slide (fun _ => -b.move (w ^ 2))
  have h := ((b.band w).all (D.α × Bool)).slide_val
    (fun _ => -b.move (w ^ 2)) (e.symm x) i
  change (e (e.symm x) i).val = _ at h
  exact h.symm.trans (congrArg (fun z => (z i).val) (e.apply_symm_apply x))

private theorem word_pair {n m : ℕ} (h : n = m) (x y : DigitRing n) (a c : DigitRing m)
    (hx : x.val = a.val) (hy : y.val = c.val) :
    QZ.ofZMod _ (x * y) = QZ.ofZMod _ (a * c) := by
  subst m
  rw [ZMod.val_injective _ hx, ZMod.val_injective _ hy]

/-- Restoring the digits on the wires acts by the inverse
permutation on the character page. -/
theorem tr_restore :
    PairedData.tr (Band.regionWire (b.preimage w) D) (Band.regionWire (b.band w) D)
      (restore b w D).toAddMonoidHom = (restore b w D).symm.toAddMonoidHom := by
  refine (PairedData.tr_eq_iff ..).mpr fun x y => ?_
  rw [PairedData.char_pi, PairedData.char_pi]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [PairedData.char_wordSigned, PairedData.char_wordSigned]
  refine congrArg (PairedData.signAct i.2)
    (word_pair (b.len_preimage w) _ _ _ _ ?_ (restore_val b w D y i).symm)
  have h := restore_val b w D ((restore b w D).symm x) i
  rw [AddEquiv.apply_symm_apply] at h
  exact h.symm

variable {B : Type} {I : B → Type} {R : B → ℕ → Type}
    {a : Arena} (T : ℝ) (song : BlockStates I R a)

/-- The moving pattern can take the prescribed subquotient on the
original wires before applying the shared shift. -/
def moving {K : J → Region} (v : ∀ j, Block I R (W j) (K j))
    (p : Pattern (∀ j, panel (W j) (K j)) (Band.regionWire (b.preimage w) D).X) :
    SampleProduct I R (Band.regionWire (b.band w) D).X :=
  sample v (p.post (restore b w D))

theorem moving_sample [Arena.Facts] {K : J → Region} (v : ∀ j, Block I R (W j) (K j))
    (p : Pattern (∀ j, panel (W j) (K j)) (Band.regionWire (b.preimage w) D).X) :
    (moving b w D v p).sample T song =
      run (restore b w D).toEquiv (p.eval ((sources v).emit T song)) :=
  Pattern.eval_post _ _ _

section Invoice

variable [Fintype B] [∀ z, Finite (I z)] [OriginalSpaceLaws]

variable (W) in
/-- Fix the number of seats before issuing the budget. A single
choice suffices for every source array within the central band
length, for any target and any pair of pre-specialization charts. -/
theorem seating :
    ∃ N₀ : ℕ, ∀ {N : ℕ}, N₀ ≤ N → ∀ {T J₀ A ε : ℝ} (d : Budget I N T J₀ A ε),
      ∀ w : ℕ, 2 ≤ w ^ 2 → ∀ {R : B → ℕ → Type}, (∀ z, Nonempty (R z 0)) →
      ∀ {K : J → Region}, (∀ j, (K j).len ≤ (b.band w).len) →
      ∀ (v : ∀ j, Block I R (W j) (K j)) {Y : Type} [AddCommGroup Y]
        [PeriodBounds.Alphabet Y] (p : Pattern (∀ j, panel (W j) (K j)) Y),
      let m := sample v p
      let k : ℝ := ↑(w ^ 2 : ℕ)
      ∃ q : Plan R N, Ready k m q ∧ (d.invoice.order k m q).recipe = d.invoice.recipe ∧
        width (Y × (d.invoice.order k m q).W) ≤ d.invoice.budget * Real.log k := by
  obtain ⟨n, h⟩ := central_format b W
  refine ⟨n, ?_⟩
  intro N hn T J₀ A ε d w hw R hR K len v Y _ _ p m k
  have hk : 1 ≤ k := by
    unfold k
    exact_mod_cast (le_trans (by decide : 1 ≤ 2) hw)
  exact d.seat hR hk m ((h w hw len v).mono hk hn)

end Invoice

end
end SectionConjecture.LogBound.SeedEstimates.SamplePages
