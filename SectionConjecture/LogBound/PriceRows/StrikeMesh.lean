import SectionConjecture.LogBound.PriceRows.Scores
import SectionConjecture.LogBound.Volume.FixedMesh

/-!
# A common strike mesh for all retained receiver weights

Section 23.8, trperiod 972–979 and Proof-PrescribedRows §13. Choose the
unnormalized increment on the rational line through log p. Dividing its
coefficient by any positive integral receiver weight gives the same raw
strike on the grid for that charge. The normalized step lies between half
and all of the allowed error, uniformly bounding the size of the book.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceRows

noncomputable section

open Flags Volume

/-- Grid of exact raw receiver scores for weight w. -/
def scoreGrid (p : ℕ) (w : ℝ) : AddSubgroup ℝ where
  carrier := {x | ∃ r : ℚ, x = r * w * Real.log p}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨r, rfl⟩ ⟨s, rfl⟩
    exact ⟨r + s, by rw [Rat.cast_add, add_mul, add_mul]⟩
  neg_mem' := by
    rintro _ ⟨r, rfl⟩
    exact ⟨-r, by rw [Rat.cast_neg, neg_mul, neg_mul]⟩

variable {p : ℕ} {w M ε R : ℝ}

/-- A raw strike on the unit-weight grid is simultaneously on the grids
of all positive integral weights. -/
theorem scoreGrid_of_integral {x : ℝ} (hx : x ∈ scoreGrid p 1)
    (hw : 0 < w) (hi : ∃ n : ℕ, w = n) : x ∈ scoreGrid p w := by
  obtain ⟨r, rfl⟩ := hx
  obtain ⟨n, rfl⟩ := hi
  refine ⟨r / n, ?_⟩
  rw [Rat.cast_div, Rat.cast_natCast, div_mul_cancel₀ _ hw.ne', mul_one]

/-- The capacity bound depends only on the cutoff and the desired error. -/
def meshSize (M ε : ℝ) : ℕ := ⌊M / (ε / (1 + M) / 2)⌋₊ + 1

/-- One finite mesh for all alternatives and both orders at signal R. -/
structure StrikeMesh (p : ℕ) (M ε R : ℝ) where
  mesh : Increment.Mesh ε
  cutoff : mesh.M = M
  zero : 0 ∈ mesh.Q
  range : ∀ x ∈ mesh.Q, x ∈ Set.Icc 0 M
  size : mesh.Q.card ≤ meshSize M ε
  exact : ∀ x ∈ mesh.Q, R * x ∈ scoreGrid p 1

namespace StrikeMesh

/-- Choose the normalized step after the signal is fixed. Neither the
weights nor the number of alternatives enter this choice. -/
theorem exists_mesh (p : ℕ) [hp : Fact p.Prime] (hM : 0 < M) (he : 0 < ε) (hR : 0 < R) :
    Nonempty (StrikeMesh p M ε R) := by
  have hl : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.out.one_lt)
  let d := ε / (1 + M)
  have hd : 0 < d := by unfold d; positivity
  let c := Real.log p / R
  have hc : 0 < c := div_pos hl hR
  obtain ⟨r, hr, hr'⟩ := exists_rat_btwn (div_lt_div_of_pos_right (half_lt_self hd) hc)
  let h := (r : ℝ) * c
  have hh : d / 2 < h := (div_lt_iff₀ hc).mp hr
  have hu : h < d := (lt_div_iff₀ hc).mp hr'
  have h₀ := (half_pos hd).trans hh
  let t := Increment.Mesh.ofStep hM h₀ hu.le
  refine ⟨⟨t, rfl, ?_, ?_, ?_, ?_⟩⟩
  · exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos _), by simp⟩
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    refine ⟨by positivity, (le_div_iff₀ h₀).mp ?_⟩
    exact (Nat.cast_le.mpr hi').trans (Nat.floor_le (div_nonneg hM.le h₀.le))
  · apply (Increment.Mesh.card_ofStep_le hM h₀ hu.le).trans
    exact Nat.add_le_add_right (Nat.floor_mono
      (div_le_div_of_nonneg_left hM.le (half_pos hd) hh.le)) _
  · intro x hx
    obtain ⟨i, rfl⟩ := Increment.Mesh.mem_ofStep hx
    refine ⟨i * r, ?_⟩
    rw [Rat.cast_mul, Rat.cast_natCast]
    unfold h c
    field_simp

/-- Keep the chosen cutoff and hence all tail bounds when installing
this exact mesh in place of the original thresholds. -/
def thresholds {I : Type*} {A : I → Decay} {σ : ℝ} (t : Thresholds A σ)
    (s : StrikeMesh p t.mesh.M (σ ^ 2 / 12) R) : Thresholds A σ where
  positive := t.positive
  mesh := s.mesh
  range := by rw [s.cutoff]; exact s.range
  small := by rw [s.cutoff]; exact t.small

end StrikeMesh

end
end SectionConjecture.LogBound.PriceRows
