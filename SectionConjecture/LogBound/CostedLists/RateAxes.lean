import SectionConjecture.LogBound.CostedLists.PacketRates
import SectionConjecture.LogBound.OperandCosts.Charges

/-!
# Reading the H charges from the reserved rates

Trchoice 34–107. Both slope and depth use the same factor on an axis.
The two offset terms at the distinguished finite place are separate
entries in the table, paid by their sum.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.CostedLists.PacketRates

open OperandCosts

variable {r : PacketRates} {k g : ℝ} (h : r.Paid k g)

include h

/-- An axis can use an individual multiplier even when the time and
ordinary height scales differ. -/
theorem Paid.axis {d X Y v S : ℝ} (hd : 1 ≤ d)
    (hX : 0 < X) (hY : 0 < Y) (hS : 0 < S)
    (price : r.Covers k ((v + 1) / (d * X))) (floor : r.Covers k (d * Y / S)) :
    AxisCharge g X Y v S := by
  have covered {x : ℝ} (hx : r.Covers k x) : x ≤ g := by
    obtain ⟨i, hi⟩ := hx
    simpa only [Finset.sum_singleton] using
      h.total {i} (fun _ => x) (by
        intro j hj
        obtain rfl := Finset.mem_singleton.mp hj
        exact hi)
  have pos : 0 < d := zero_lt_one.trans_le hd
  exact ⟨d, hd, mul_pos pos hY, (div_le_iff₀ (mul_pos pos hX)).mp (covered price),
    (div_le_iff₀ hS).mp (covered floor)⟩

/-- Read two *distinct* rates for the moving part and pure time part
of the local budget. No bound on the cardinality of the list is needed. -/
theorem Paid.two {a b : r.I} (hab : a ≠ b) {G₁ G₂ : ℝ}
    (h₁ : G₁ ≤ r.C a * (1 + Real.log k) ^ r.degree a)
    (h₂ : G₂ ≤ r.C b * (1 + Real.log k) ^ r.degree b) :
    G₁ + G₂ ≤ g := by
  classical
  let x : r.I → ℝ := fun i => if i = a then G₁ else G₂
  have bound := h.total {a, b} x (by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · simpa [x] using h₁
    obtain rfl := Finset.mem_singleton.mp hi
    simpa [x, Ne.symm hab] using h₂)
  rw [Finset.sum_pair hab] at bound
  simpa [x, Ne.symm hab] using bound

end SectionConjecture.LogBound.CostedLists.PacketRates
