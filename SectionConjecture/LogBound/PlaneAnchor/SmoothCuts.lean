import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Equal subdivisions of the unit time interval

The local time on the j-th piece is n times the global time minus j.
Both pieces meeting at a cut include the common endpoint.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Clock

variable {n : ℕ}

/-- The j-th cut in the subdivision into n pieces. -/
def cut (j : Fin (n + 1)) : ℝ := (j.val : ℝ) / n

/-- Global time associated to local time t in the j-th piece. -/
def atTime (j : Fin n) (t : ℝ) : ℝ :=
  cut j.castSucc + (cut j.succ - cut j.castSucc) * t

/-- The first cut is zero, also for the empty subdivision. -/
theorem start (n : ℕ) : cut (0 : Fin (n + 1)) = 0 := by
  simp [cut]

/-- The last cut of a nonempty subdivision is one. -/
theorem finish (hn : 0 < n) : cut (Fin.last n) = 1 := by
  exact div_self (Nat.cast_pos.mpr hn : (0 : ℝ) < n).ne'

/-- All cuts lie in the closed unit interval. -/
theorem cut_mem (j : Fin (n + 1)) : cut j ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    div_le_one_of_le₀ (Nat.cast_le.mpr (Nat.le_of_lt_succ j.isLt)) (Nat.cast_nonneg _)⟩

/-- Recover the local time from the global time on any piece. -/
theorem coord (j : Fin n) (t : ℝ) : (n : ℝ) * atTime j t - j.val = t := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.zero_lt_of_lt j.isLt)
  have h (i : Fin (n + 1)) : (n : ℝ) * cut i = i.val := mul_div_cancel₀ _ hn.ne'
  rw [atTime, mul_add, ← mul_assoc, mul_sub, h, h]
  simp

/-- Every global time belongs to some piece, including time one. -/
theorem cover (hn : 0 < n) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    ∃ j : Fin n, (n : ℝ) * x - j.val ∈ Set.Icc (0 : ℝ) 1 := by
  rcases hx.2.eq_or_lt with h | h
  · subst x
    cases n with
    | zero => exact (Nat.lt_irrefl _ hn).elim
    | succ k =>
      refine ⟨Fin.last k, ?_⟩
      simp
  have hp : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hx₀ : 0 ≤ (n : ℝ) * x := mul_nonneg hp.le hx.1
  have hlt : (n : ℝ) * x < n := mul_lt_of_lt_one_right hp h
  exact ⟨⟨⌊(n : ℝ) * x⌋₊, (Nat.floor_lt hx₀).mpr hlt⟩, sub_nonneg.mpr (Nat.floor_le hx₀),
    (sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one _)).le⟩

/-- A local time in the unit interval gives a global time there. -/
theorem atTime_mem (j : Fin n) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    atTime j t ∈ Set.Icc (0 : ℝ) 1 := by
  have h : cut j.castSucc ≤ cut j.succ :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ j.val)) (Nat.cast_nonneg _)
  refine ⟨add_nonneg (cut_mem _).1 (mul_nonneg (sub_nonneg.mpr h) ht.1), ?_⟩
  calc
    atTime j t ≤ cut j.castSucc + (cut j.succ - cut j.castSucc) :=
      add_le_add_right (mul_le_of_le_one_right (sub_nonneg.mpr h) ht.2) _
    _ = cut j.succ := add_sub_cancel _ _
    _ ≤ 1 := (cut_mem _).2

end SectionConjecture.LogBound.PlaneAnchor.Clock
