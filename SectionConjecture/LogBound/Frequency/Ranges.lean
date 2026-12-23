import SectionConjecture.LogBound.Frequency.Split

/-!
# Frequency support of the window projectors

Equation (22.1) `eq:sign5`. Identify the two endpoint conventions
using the actual maps of [S]. The first interval starts at zero and
the final interval has no future.
-/

open Matrix

namespace SectionConjecture.LogBound.Frequency

noncomputable section

open OAI.NumberTheory.Transcendence
open Schanuel.Window
open scoped Classical

/-- The orthogonal projector onto selected coordinates has diagonal
the indicator of the image. -/
theorem selected {I J : Type} [DecidableEq I] [Fintype J] (f : J → I)
    (hf : Function.Injective f) :
    (rd f)ᴴ * rd f = diagonal (fun i => if i ∈ Set.range f then (1 : ℂ) else 0) := by
  ext a b
  by_cases h : b ∈ Set.range f
  · obtain ⟨j, rfl⟩ := h
    rw [Matrix.mul_apply, Finset.sum_eq_single j]
    · rw [rd_adjoint_apply, rd_apply, ite_eq_left rfl, mul_one]
      by_cases hj : a = f j
      · subst a
        simp
      · rw [diagonal_apply_ne _ hj, ite_eq_right (Ne.symm hj)]
    · intro k _ hk
      rw [rd_apply, ite_eq_right (hf.ne hk), mul_zero]
    · simp
  · rw [mul_rd f _ h]
    by_cases hab : a = b
    · subst a
      rw [diagonal_apply_eq, ite_eq_right h]
    · rw [diagonal_apply_ne _ hab]

variable {P : ℕ} (p : Fin P) (k : ℕ)

/-- The suffix starts exactly at the lower endpoint. -/
theorem mem_seat (i : Fin (P * k)) :
    i ∈ Set.range (seat p k) ↔ p.val * k ≤ i.val := by
  constructor
  · rintro ⟨j, rfl⟩
    simp
  · intro h
    have hi := i.isLt
    refine ⟨⟨i.val - p.val * k, by unfold span; omega⟩, ?_⟩
    apply Fin.ext
    rw [val_seat]
    exact Nat.add_sub_of_le h

/-- A present interval is closed on the left and open on the right. -/
theorem mem_port (i : Fin (P * k)) :
    i ∈ Set.range (port p k) ↔ p.val * k ≤ i.val ∧ i.val < p.val * k + k := by
  constructor
  · rintro ⟨j, rfl⟩
    rw [val_port]
    exact ⟨Nat.le_add_right .., Nat.add_lt_add_left j.isLt _⟩
  · rintro ⟨h, h'⟩
    refine ⟨⟨i.val - p.val * k, by omega⟩, ?_⟩
    apply Fin.ext
    rw [val_port]
    exact Nat.add_sub_of_le h

/-- Nonpast projection before tensoring with the passive coordinates. -/
theorem suffix :
    cut p k * (cut p k)ᴴ = diagonal (fun i => if p.val * k ≤ i.val then (1 : ℂ) else 0) := by
  rw [cut, conjTranspose_conjTranspose, selected _ (seat_inj ..)]
  simp only [mem_seat]

/-- Subtracting the present projector leaves the interval strictly later
in the scan. The formula includes both endpoints of the window list. -/
theorem later :
    cut p k * (cut p k)ᴴ - (rd (port p k))ᴴ * rd (port p k) =
      diagonal (fun i => if p.val * k + k ≤ i.val then (1 : ℂ) else 0) := by
  rw [suffix, selected _ (port_inj ..)]
  ext i j
  by_cases h : i = j
  · subst j
    simp only [Matrix.sub_apply, diagonal_apply_eq, mem_port]
    split_ifs <;> first | omega | simp
  · simp [diagonal_apply_ne _ h]

end
end SectionConjecture.LogBound.Frequency
