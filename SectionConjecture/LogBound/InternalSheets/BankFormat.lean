import SectionConjecture.LogBound.MarkedCatalogue.RowFormat

/-!
# Format of a negative row on the marked bank

For Lemma 22.4(b), trmean 135–180 and 277–313, use the same bank
as the unsigned row. Count the two fill columns as well as all leaf
occurrences. Taking half the level scale ensures that the temperature
test holds even at the smallest level.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.InternalSheets

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison PeriodBounds
open Schanuel.Presentation Schanuel.ThermalPrice Schanuel.Pairing Pivot
open PriceRows MarkedCatalogue
open scoped Classical

variable {X α : Type} [Fintype X] {bank : Scored.Bank X}
    {k D N E : ℝ} {hk : 2 ≤ k} {b j : ℕ}

private theorem half_dimension (hX : BankSize k b j D X)
    (hD : 8 * D + 2 ≤ N) (hN : 2 ≤ N) (hE : N ^ 2 ≤ E) (B : Scored.Bank X) :
    let d := units hk b j
    (d.lam * (d.k / 2)) ^ 2 * Real.log (Fintype.card X) ≤ d.R ^ 2 * E := by
  let d := units hk b j
  have hp := d.k_pos
  have hm := hX.dimension hk B
  rw [B.W.card] at hm
  change d.lam ^ 2 * Real.log (Fintype.card X) ≤ (d.R / d.k) ^ 2 * (8 * D + 2) at hm
  have he : 8 * D + 2 ≤ E := hD.trans ((show N ≤ N ^ 2 by nlinarith).trans hE)
  have he0 : 0 ≤ E := (sq_nonneg _).trans hE
  calc
    _ = d.k ^ 2 / 4 * (d.lam ^ 2 * Real.log (Fintype.card X)) := by dsimp [d]; ring
    _ ≤ d.k ^ 2 / 4 * ((d.R / d.k) ^ 2 * E) := by
      exact mul_le_mul_of_nonneg_left (hm.trans (mul_le_mul_of_nonneg_left he
        (sq_nonneg _))) (by positivity)
    _ = d.R ^ 2 * E / 4 := by field_simp
    _ ≤ _ := div_le_self (by positivity) (by norm_num)

/-- A heated bank of the prescribed dimension supplies the whole format
test of the negative row. The count is unchanged by the strike `q`. -/
theorem format_of_heated (u v : Term α) (q : ℝ)
    (ht : bank.Heated (units hk b j) N) (hX : BankSize k b j D X)
    (hD : 8 * D + 2 ≤ N) (hn : (u.size + v.size : ℝ) + 2 ≤ N)
    (hE : N ^ 2 ≤ E) (z : VolumeData) (hz : z.t = (units hk b j).lam) :
    let d := units hk b j
    let A := Branch.compile u
    let δ := SignalTerms.scores 1 (-q) (Branch.compile v)
    Format bank (Stack.Window.Rows A δ) (Stack.Window.Cols A δ) z (d.k / 2) d.R E := by
  let d := units hk b j
  have hk' := d.k_ge
  have hN : 2 ≤ N := by linarith [Nat.cast_nonneg (α := ℝ) u.size, Nat.cast_nonneg (α := ℝ) v.size]
  have hc : (Fintype.card (FullRows.Cols u v ⊕ Bool) : ℝ) ≤ N := by
    simpa only [FullRows.Cols, Fintype.card_sum, Branch.card_leaves, Fintype.card_bool,
      Nat.cast_add, Nat.cast_ofNat] using hn
  have hr : (Fintype.card (FullRows.Rows u v) : ℝ) ≤ N := by
    have h := Nat.cast_le (α := ℝ) |>.mpr (FullRows.card_rows (u := u) (v := v))
    rw [Nat.cast_add] at h
    linarith
  refine ⟨?_, (sq_nonneg _).trans hE, ?_, ?_, ?_, ?_, ?_⟩
  · change 1 ≤ d.k / 2
    linarith
  · rw [hz]
    change d.lam * (d.k / 2) ≤ d.R
    linarith [(le_div_iff₀ d.k_pos).mp (show d.lam ≤ 2 * d.R / d.k by
      rw [mul_div_assoc]; exact d.lam_le)]
  · rw [hz]
    exact half_dimension (hk := hk) hX hD hN hE bank
  · intro y hy
    rw [hz]
    have h : 2 * N ≤ E := (show 2 * N ≤ N ^ 2 by nlinarith).trans hE
    calc
      _ ≤ d.lam * d.k * N := ht.site y hy
      _ = 2 * N * (d.lam * (d.k / 2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h (mul_nonneg d.lam_pos.le (by linarith))
  · refine le_trans ?_ hE
    rw [sq]
    exact mul_le_mul ht.count ((Real.log_le_self (by positivity)).trans hc)
      (Real.log_natCast_nonneg _) (by linarith)
  · refine (Real.log_le_self (by positivity)).trans (le_trans ?_ hE)
    rw [sq]
    exact mul_le_mul hr hc (by positivity) (by linarith)

end
end SectionConjecture.LogBound.InternalSheets
