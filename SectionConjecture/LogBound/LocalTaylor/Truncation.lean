import SectionConjecture.LogBound.LocalTaylor.Data

/-!
# An inverse for truncated multiplication

Lemma 21.5 (`lem:fixD`) uses the inverse frame on the incoming
side of the change of coordinates. Only products through the last
retained coefficient matter.
-/

open Matrix

namespace SectionConjecture.LogBound.LocalTaylor

noncomputable section

variable {X : Type} [Fintype X] [DecidableEq X] {n : ℕ}

/-- Lemma 21.5 (`lem:fixD`) and [S], lines 9238–9257.
The (i,j) block of the matrix product vanishes for i < j.
Otherwise the sum over intermediate modes from j to i is the
degree i−j coefficient of the product, in the given matrix order. -/
theorem jet_inverse {F G : ℕ → Matrix X X ℂ} (h : InverseTo n F G) :
    jet n F * jet n G = 1 := by
  apply Matrix.ext
  rintro ⟨x, i⟩ ⟨y, j⟩
  let modes := Finset.univ.filter fun k : Fin n ↦ j.val ≤ k.val ∧ k.val ≤ i.val
  have hprod :
      (jet n F * jet n G) (x, i) (y, j) =
        ∑ k ∈ modes, (F (i.val - k.val) * G (k.val - j.val)) x y := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type_right]
    change _ = ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ j.val ≤ k.val ∧ k.val ≤ i.val),
      (F (i.val - k.val) * G (k.val - j.val)) x y
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hjk : j ≤ k <;> by_cases hki : k ≤ i <;>
      simp [jet, hjk, hki, Matrix.mul_apply]
  rw [hprod]
  by_cases hji : j.val ≤ i.val
  · have hm (k : Fin n) (hk : k ∈ modes) : j.val ≤ k.val ∧ k.val ≤ i.val :=
      (Finset.mem_filter.mp hk).2
    let shift (r : ℕ) : Fin n := ⟨i.val - r, (Nat.sub_le _ _).trans_lt i.isLt⟩
    have hsum : (∑ k ∈ modes, (F (i.val - k.val) * G (k.val - j.val)) x y) =
        ∑ r ∈ Finset.range (i.val - j.val + 1),
          (F r * G (i.val - j.val - r)) x y := by
      refine Finset.sum_bij' (fun k _ ↦ i.val - k.val) (fun r _ ↦ shift r) ?_ ?_ ?_ ?_ ?_
      · intro k hk
        have := (hm k hk).1
        exact Finset.mem_range.mpr (by omega)
      · intro r hr
        have := Finset.mem_range.mp hr
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          change j.val ≤ i.val - r ∧ i.val - r ≤ i.val
          omega⟩
      · intro k hk
        have := (hm k hk).2
        apply Fin.ext
        change i.val - (i.val - k.val) = k.val
        omega
      · intro r hr
        have := Finset.mem_range.mp hr
        change i.val - (i.val - r) = r
        omega
      · intro k hk
        have := hm k hk
        have he : i.val - j.val - (i.val - k.val) = k.val - j.val := by omega
        rw [he]
    rw [hsum]
    have hc := congrArg (fun A : Matrix X X ℂ ↦ A x y)
      (h (i.val - j.val) ((Nat.sub_le _ _).trans_lt i.isLt))
    simp only [Matrix.sum_apply] at hc
    rw [hc]
    by_cases hij : i = j
    · subst j
      simp [Matrix.one_apply]
    · have hne : i.val ≠ j.val := fun he ↦ hij (Fin.ext he)
      have hr : i.val - j.val ≠ 0 := by omega
      simp [hr, hij]
  · have hz : (∑ k ∈ modes, (F (i.val - k.val) * G (k.val - j.val)) x y) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      exact (hji ((Finset.mem_filter.mp hk).2.1.trans (Finset.mem_filter.mp hk).2.2)).elim
    have hij : i ≠ j := by
      intro he
      subst j
      exact hji le_rfl
    simp [hz, hij]

end
end SectionConjecture.LogBound.LocalTaylor
