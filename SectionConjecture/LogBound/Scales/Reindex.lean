import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.PNat.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-!
# Reindexing full rows in §23.5

The sampling and ramp variables have their root orders multiplied by a
positive integer. Unchanged coordinates take multiplier one. The index on
the root cover stays integral and unchanged. Thus the same coefficient
array is used in the two presentations, also after taking tensor powers.
See addendum Lemma 3 and Proposition 4, and the convention for `depth` in
OAI's `VolumeComparison/Puiseux/Mesh.lean`.
-/

namespace SectionConjecture.LogBound.Scales.Reindex

noncomputable section

/-- §23.5, "Using the original radii in the row theorem",
addendum Lemma 3 (`lem:reindex`). One variable of positive depth S
is given depth dS. The last term allows either archimedean indicator. -/
theorem coordinate {S d : ℝ} (hS : 0 < S) (hd : 1 ≤ d)
    (I m h : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    d * S * (I / d) = S * I ∧
    d * S * (m / d) = S * m ∧
    (d * h) * (I / d + m / d) = h * (I + m) ∧
    ((-m ≤ I) ↔ -(m / d) ≤ I / d) ∧
    (d * h + ε) / (d * S) ≤ (h + ε) / S := by
  have hd' : 0 < d := zero_lt_one.trans_le hd
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · field_simp
  · field_simp
  · rw [← add_div]
    field_simp
  · rw [← neg_div, div_le_div_iff_of_pos_right hd']
  · rw [div_le_div_iff₀ (mul_pos hd' hS) hS]
    rw [mul_comm d S, ← mul_assoc, mul_right_comm (h + ε)]
    gcongr
    nlinarith [mul_nonneg (sub_nonneg.mpr hd) hε]

/-- §23.5, addendum Lemma 3 (`lem:reindex`), last sentence,
and Proposition 4(c). The root exponent i is unchanged. Dividing the
rational exponent by d is additive and injective, and the depth of the
root coordinate is unchanged. -/
theorem mesh (d e : ℕ+) (i : ℤ) (S : ℝ) :
    ((i : ℝ) / (e : ℕ)) / (d : ℕ) = (i : ℝ) / ((d * e : ℕ+) : ℕ) ∧
    Function.Injective (fun x : ℝ => x / (d : ℕ)) ∧
    (∀ x y : ℝ, (x + y) / (d : ℕ) = x / (d : ℕ) + y / (d : ℕ)) ∧
    ((d : ℕ) * S) / ((d * e : ℕ+) : ℕ) = S / (e : ℕ) := by
  have hd : (0 : ℝ) < (d : ℕ) := by exact_mod_cast d.pos
  have he : (0 : ℝ) < (e : ℕ) := by exact_mod_cast e.pos
  refine ⟨?_, fun x y h => (div_left_inj' hd.ne').mp h, fun x y => add_div x y _, ?_⟩ <;>
    simp only [PNat.mul_coe, Nat.cast_mul] <;> field_simp

variable {J : Type*} [Fintype J]

/-- §23.5, addendum Proposition 4(a),(d). Equality of the entire radial
sum. It applies also to the pole sum and the coefficient bound by taking
the slope vector in place of S and the index shifted by the pole orders. -/
theorem depth_eq (d e : J → ℕ+) (S : J → ℝ) (i : J → ℤ) :
    (∑ j, ((d j : ℕ) * S j / ((d j * e j : ℕ+) : ℕ)) * (i j : ℝ)) =
      ∑ j, (S j / (e j : ℕ)) * (i j : ℝ) := by
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [(mesh (d j) (e j) (i j) (S j)).2.2.2]

/-- §23.5, addendum Proposition 4(b). The sum at each individual place
does not increase. Offsets in (C2) are unchanged. -/
theorem price_le (d S h : J → ℝ) (hd : ∀ j, 1 ≤ d j)
    (hS : ∀ j, 0 < S j) {ε : ℝ} (hε : 0 ≤ ε) :
    (∑ j, (d j * h j + ε) / (d j * S j)) ≤ ∑ j, (h j + ε) / S j :=
  Finset.sum_le_sum fun j _ => (coordinate (hS j) (hd j) 0 0 (h j) hε).2.2.2.2

/-- Under the hypothesis on the individual slopes the same place
remains good, §23.5 and addendum Proposition 4(b). -/
theorem good {d S h ε A : ℝ} (hd : 1 ≤ d) (hS : 0 < S)
    (hε : 0 ≤ ε) (hA : 0 ≤ A) (hg : A * ((h + ε) / S) < 1 / 2) :
    A * ((d * h + ε) / (d * S)) < 1 / 2 :=
  (mul_le_mul_of_nonneg_left (coordinate hS hd 0 0 h hε).2.2.2.2 hA).trans_lt hg

end

end SectionConjecture.LogBound.Scales.Reindex
