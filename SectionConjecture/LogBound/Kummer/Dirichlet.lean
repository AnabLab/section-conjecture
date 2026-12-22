import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite simultaneous approximation for (11.3)

We need the order of one element of the saturation quotient.
Two multiples with the same tuple of residue intervals give the
required short relation, with no real extension of the height norm.
-/

namespace SectionConjecture.LogBound.Kummer

noncomputable section

namespace Residue

variable {a q : ℕ}

def cell (ha : 0 < a) (hq : 0 < q) (z : ℤ) : Fin q := by
  have ha' : (0 : ℤ) < a := by exact_mod_cast ha
  have hq' : (0 : ℤ) < q := by exact_mod_cast hq
  let r := (q : ℤ) * (z % a)
  have hr : 0 ≤ r := mul_nonneg hq'.le (Int.emod_nonneg _ ha'.ne')
  exact ⟨(r / a).toNat, (Int.toNat_lt (Int.ediv_nonneg hr ha'.le)).mpr
    ((Int.ediv_lt_iff_lt_mul ha').mpr (mul_lt_mul_of_pos_left
      (Int.emod_lt_of_pos z ha') hq'))⟩

lemma value (ha : 0 < a) (hq : 0 < q) (z : ℤ) :
    ((cell ha hq z).val : ℤ) = q * (z % a) / a := by
  have ha' : (0 : ℤ) < a := by exact_mod_cast ha
  exact Int.toNat_of_nonneg (Int.ediv_nonneg
    (mul_nonneg (Int.natCast_nonneg _) (Int.emod_nonneg _ ha'.ne')) ha'.le)

lemma close {ha : 0 < a} {hq : 0 < q} {x y : ℤ} (h : cell ha hq x = cell ha hq y) :
    (q : ℤ) * |x - y - a * (x / a - y / a)| < a := by
  have ha' : (0 : ℤ) < a := by exact_mod_cast ha
  have he : x - y - a * (x / a - y / a) = x % a - y % a := by
    rw [mul_sub]
    linarith [Int.emod_add_mul_ediv x a, Int.emod_add_mul_ediv y a]
  have hc := congrArg (fun t : Fin q => (t.val : ℤ)) h
  simp only [value] at hc
  have h₁ := Int.ediv_mul_le ((q : ℤ) * (x % a)) ha'.ne'
  have h₂ := Int.lt_ediv_add_one_mul_self ((q : ℤ) * (x % a)) ha'
  rw [hc] at h₁ h₂
  rw [he, ← Int.abs_natCast q, ← abs_mul, abs_lt, mul_sub]
  constructor <;> linarith [Int.ediv_mul_le ((q : ℤ) * (y % a)) ha'.ne',
    Int.lt_ediv_add_one_mul_self ((q : ℤ) * (y % a)) ha']

end Residue

/-- The simultaneous denominator is at most q^r, including the empty tuple. -/
theorem simultaneous {a q r : ℕ} (ha : 0 < a) (hq : 0 < q) (w : Fin r → ℤ) :
    ∃ D : ℕ, 0 < D ∧ D ≤ q ^ r ∧ ∃ v : Fin r → ℤ,
      ∀ i, (q : ℤ) * |D * w i - a * v i| < a := by
  let f (j : Fin (q ^ r + 1)) (i : Fin r) := Residue.cell ha hq (j.val * w i)
  obtain ⟨j, l, hj, he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
    exact Nat.lt_succ_self _)
  obtain ⟨m, n, hmn, h⟩ : ∃ m n : Fin (q ^ r + 1), n.val < m.val ∧ f m = f n := by
    rcases hj.lt_or_gt with h | h
    · exact ⟨l, j, h, he.symm⟩
    · exact ⟨j, l, h, he⟩
  refine ⟨m.val - n.val, Nat.sub_pos_of_lt hmn, by omega,
    fun i => m.val * w i / a - n.val * w i / a, fun i => ?_⟩
  rw [Nat.cast_sub hmn.le, sub_mul]
  exact Residue.close (congrFun h i)

end
end SectionConjecture.LogBound.Kummer
