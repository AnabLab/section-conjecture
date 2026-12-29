import SectionConjecture.LogBound.InternalSheets.Control
import SectionConjecture.LogBound.SignalTerms.Rows
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue

/-!
# Uniform bound on the scalar coefficients of a negative row

The rational matrices in (22.3) have a bound determined by the two term sizes.
This bounds the unscored coefficients in trmean 277–313 and Addendum (22.3).
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.InternalSheets

open OAI.NumberTheory.Transcendence.Schanuel.Pairing Pivot Matrix

private def UnitEntry (x : ℚ) : Prop := x = 0 ∨ x = 1 ∨ x = -1

private theorem UnitEntry.zero : UnitEntry 0 := Or.inl rfl

private theorem UnitEntry.one : UnitEntry 1 := Or.inr (Or.inl rfl)

private theorem UnitEntry.neg {x : ℚ} (h : UnitEntry x) : UnitEntry (-x) := by
  rcases h with rfl | rfl | rfl
  · simpa only [neg_zero] using UnitEntry.zero
  · exact Or.inr (Or.inr rfl)
  · simpa only [neg_neg] using UnitEntry.one

private theorem UnitEntry.int {x : ℚ} (h : UnitEntry x) : ∃ z : ℤ, x = z := by
  rcases h with rfl | rfl | rfl
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  · exact ⟨-1, by simp⟩

private theorem UnitEntry.abs_le {x : ℚ} (h : UnitEntry x) : |x| ≤ 1 := by
  rcases h with rfl | rfl | rfl <;> norm_num

private theorem compile_entries {α : Type} (u : Term α) :
    (∀ i j, UnitEntry ((Branch.compile u).C i j)) ∧ ∀ j, UnitEntry ((Branch.compile u).out j) := by
  induction u with
  | leaf => exact ⟨(fun i _ => nomatch i), fun _ => UnitEntry.one⟩
  | sup u v hu hv =>
    constructor
    · rintro (i | i) (j | j)
      · exact hu.1 i j
      · exact UnitEntry.zero
      · exact UnitEntry.zero
      · exact hv.1 i j
    · rintro (j | j)
      · exact hu.2 j
      · exact hv.2 j
  | inf u v hu hv =>
    constructor
    · intro i j
      rcases i with _ | i
      · rcases j with j | j
        · exact hu.2 j
        · exact (hv.2 j).neg
      · rcases i with i | i <;> rcases j with j | j
        · exact hu.1 i j
        · exact UnitEntry.zero
        · exact UnitEntry.zero
        · exact hv.1 i j
    · rintro (j | j)
      · exact hu.2 j
      · exact UnitEntry.zero

private theorem packed_entries {α : Type} (u : Term α) (i : Option (Branch.compile u).E)
    (j : (Branch.compile u).L) : UnitEntry ((Branch.compile u).packed i j) := by
  cases i with
  | none => exact (compile_entries u).2 j
  | some i => exact (compile_entries u).1 i j

private theorem abs_inv_entry_le {I : Type} [Fintype I] [DecidableEq I]
    (Q : (Matrix I I ℚ)ˣ) (h : ∀ i j, UnitEntry (Q.val i j)) (i j : I) :
    |Q.inv i j| ≤ ((Fintype.card I).factorial : ℚ) := by
  have hd : Q.val.det ≠ 0 := Matrix.det_ne_zero_of_right_inverse Q.val_inv
  choose z hz using fun a b => (h a b).int
  let Z : Matrix I I ℤ := Matrix.of z
  have hZ : Q.val = Z.map (Int.castRingHom ℚ) := by
    ext a b
    exact hz a b
  have hdet : Q.val.det = (Z.det : ℚ) := hZ ▸ ((Int.castRingHom ℚ).map_det Z).symm
  have hn : Z.det ≠ 0 := by
    intro hzero
    apply hd
    simp [hdet, hzero]
  have hden : 1 ≤ |Q.val.det| := by
    rw [hdet, ← Int.cast_abs]
    have hp : (0 : ℤ) < |Z.det| := abs_pos.mpr hn
    exact_mod_cast (show (1 : ℤ) ≤ |Z.det| by omega)
  have hadj : |Q.val.adjugate i j| ≤ ((Fintype.card I).factorial : ℚ) := by
    rw [Matrix.adjugate_apply]
    have hrow (a b : I) : |(Q.val.updateRow j (Pi.single i 1)) a b| ≤ (1 : ℚ) := by
      by_cases ha : a = j
      · subst a
        simp only [Matrix.updateRow_self, Pi.single_apply]
        split <;> norm_num
      · rw [Matrix.updateRow_ne ha]
        exact (h a b).abs_le
    simpa [nsmul_eq_mul] using (Matrix.det_le (abv := AbsoluteValue.abs) hrow)
  change |(↑Q⁻¹ : Matrix I I ℚ) i j| ≤ _
  rw [Matrix.coe_units_inv, Matrix.inv_def, Ring.inverse_eq_inv,
    Matrix.smul_apply, smul_eq_mul, abs_mul, abs_inv]
  exact (mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ hden)).trans hadj

/-- The constant of the reduced unscored negative row is bounded in terms of the two
term sizes alone. The bound holds with arbitrary leaf labels and shifts and with any
strike (trmean 277–313 and Addendum (22.3)). -/
theorem coef_compile_le {α : Type} (u v : Term α) (q : ℝ) :
    let n := u.size + v.size
    coef (Branch.compile u) (SignalTerms.scores 1 (-q) (Branch.compile v)) ≤
      (n : ℝ) ^ 2 * (n.factorial : ℝ) * (1 + n) := by
  let A := Branch.compile u
  let C := Branch.compile v
  let n := u.size + v.size
  change coef A C ≤ (n : ℝ) ^ 2 * (n.factorial : ℝ) * (1 + n)
  let F := A.operands C
  let I := Stack.Window.Rows A C
  have hI : Fintype.card I ≤ n := Branch.row_bound u v
  have hL : Fintype.card (A.L ⊕ C.L) = n := by
    simp [A, C, n, Branch.card_leaves]
  have hA (i : I) (l : A.L ⊕ C.L) : UnitEntry (F.A i l) := by
    change UnitEntry ((A.operands C).A i l)
    rw [Branch.operands_matrix]
    rcases i with i | i <;> rcases l with l | l
    · exact packed_entries u i l
    · exact UnitEntry.zero
    · exact UnitEntry.zero
    · exact packed_entries v i l
  have hQ (i k : I) : UnitEntry (F.Q.val i k) := by
    rw [← F.selected]
    exact hA i (F.j k)
  have hnQ (i k : I) : ‖(frame A C).Q.inv i k‖ ≤ (n.factorial : ℝ) := by
    change ‖(F.Q.inv i k : ℂ)‖ ≤ _
    rw [Complex.norm_ratCast, ← Rat.cast_abs]
    exact_mod_cast (abs_inv_entry_le F.Q hQ i k).trans
      (Nat.cast_le.mpr (Nat.factorial_le hI))
  have hnA (k : I) (l : A.L ⊕ C.L) : ‖(frame A C).A k l‖ ≤ 1 := by
    change ‖(F.A k l : ℂ)‖ ≤ _
    rw [Complex.norm_ratCast, ← Rat.cast_abs]
    exact_mod_cast (hA k l).abs_le
  unfold coef
  calc
    _ ≤ ∑ _i : I, ∑ _k : I, (n.factorial : ℝ) * (1 + n) := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => ?_
      have hr : ∑ l, ‖(frame A C).A k l‖ ≤ (n : ℝ) := calc
        _ ≤ ∑ _l : A.L ⊕ C.L, (1 : ℝ) := Finset.sum_le_sum fun l _ => hnA k l
        _ = _ := by simp [hL]
      exact mul_le_mul (hnQ i k) (add_le_add le_rfl hr)
        (by positivity) (Nat.cast_nonneg _)
    _ = (Fintype.card I : ℝ)^2 * (n.factorial : ℝ) * (1 + n) := by
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      ring
    _ ≤ _ := by gcongr

end SectionConjecture.LogBound.InternalSheets
