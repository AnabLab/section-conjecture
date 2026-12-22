import SectionConjecture.LogBound.Flags.Chart

/-!
# Midpoint in one product chart, Lemma 15.1

Temperature is measured in units of the chosen reading time.
Only temperatures between 0 and cap are used. The normalized squared
speeds already incorporate the time and the logarithmic sizes of
the two independent coordinates at each position.
-/

namespace SectionConjecture.LogBound.Flags

noncomputable section

open Profile

variable {X : Type} [PseudoMetricSpace X] {n cap : ℕ}

/-- CAT(0) midpoint inequality on the ambient space. -/
def Midpoints (X : Type) [PseudoMetricSpace X] : Prop :=
  ∀ a b m : X, 2 * dist a m = dist a b → 2 * dist b m = dist a b →
    ∀ z, 4 * dist z m ^ 2 ≤ 2 * dist z a ^ 2 + 2 * dist z b ^ 2 - dist a b ^ 2

/-- Euclidean rule for a fixed product of independent coordinates. -/
structure Patch (X : Type) [PseudoMetricSpace X] (n cap : ℕ) where
  point : Profile → X
  w : ℕ → ℝ
  w' : ℕ → ℝ
  sq : ∀ p q, p.Fits n cap → q.Fits n cap →
    dist (point p) (point q) ^ 2 =
      ∑ j ∈ Finset.range n, (w j * ((p.u j : ℝ) - q.u j) ^ 2 +
        w' j * ((p.v j : ℝ) - q.v j) ^ 2)

namespace Patch

variable (a : Patch X n cap)

/-- Lemma 15.1 (`lem:convolution`), doubling a temperature change
in the template flat. Compare squared distances first. Zero weights
and zero speed are allowed. -/
theorem doubled (p : Profile) (hp : p.Fits n cap) (hp' : p.twice.Fits n cap) :
    Doubled (a.point zero) (a.point p) (a.point p.twice) := by
  have hz : zero.Fits n cap := fun _ _ => ⟨Nat.zero_le _, Nat.zero_le _⟩
  have e1 : dist (a.point zero) (a.point p.twice) ^ 2 =
      (2 * dist (a.point zero) (a.point p)) ^ 2 := by
    rw [mul_pow, a.sq _ _ hz hp', a.sq _ _ hz hp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [zero, twice]
    push_cast
    ring
  have e2 : dist (a.point p) (a.point p.twice) ^ 2 =
      dist (a.point zero) (a.point p) ^ 2 := by
    rw [a.sq _ _ hp hp', a.sq _ _ hz hp]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [zero, twice]
    push_cast
    ring
  exact ⟨(pow_left_inj₀ dist_nonneg (by positivity) two_ne_zero).1 e1,
    (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 e2⟩

/-- Lemma 15.1 (`lem:convolution`), the midpoint in the common chart.
The changes (0,2) and (2j,2j) average to (j,j+1). Use `sq` three
times, multiply through by 4 and compare the summands. -/
theorem middle (hr : row.twice.Fits n cap) (hc : col.twice.Fits n cap)
    (hm : merged.Fits n cap) :
    2 * dist (a.point row.twice) (a.point merged) = dist (a.point row.twice) (a.point col.twice) ∧
    2 * dist (a.point col.twice) (a.point merged) = dist (a.point row.twice) (a.point col.twice) := by
  have e1 : dist (a.point row.twice) (a.point col.twice) ^ 2 =
      (2 * dist (a.point row.twice) (a.point merged)) ^ 2 := by
    rw [mul_pow, a.sq _ _ hr hc, a.sq _ _ hr hm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [row, col, merged, twice, id]
    push_cast
    ring
  have e2 : dist (a.point row.twice) (a.point col.twice) ^ 2 =
      (2 * dist (a.point col.twice) (a.point merged)) ^ 2 := by
    rw [mul_pow, a.sq _ _ hr hc, a.sq _ _ hc hm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [row, col, merged, twice, id]
    push_cast
    ring
  exact ⟨((pow_left_inj₀ (by positivity) dist_nonneg two_ne_zero).1 e1.symm),
    ((pow_left_inj₀ (by positivity) dist_nonneg two_ne_zero).1 e2.symm)⟩

/-- Lemma 15.1 (`lem:convolution`), equality of the quadratic
corrections at the anchor. Expand `sq`, take every term inside
the finite sum, then use the coordinate parallelogram identity. -/
theorem anchor (hr : row.twice.Fits n cap) (hc : col.twice.Fits n cap)
    (hm : merged.Fits n cap) :
    4 * dist (a.point zero) (a.point merged) ^ 2 =
      2 * dist (a.point zero) (a.point row.twice) ^ 2 +
      2 * dist (a.point zero) (a.point col.twice) ^ 2 -
      dist (a.point row.twice) (a.point col.twice) ^ 2 := by
  have hz : zero.Fits n cap := fun _ _ => ⟨Nat.zero_le _, Nat.zero_le _⟩
  rw [a.sq _ _ hz hm, a.sq _ _ hz hr, a.sq _ _ hz hc, a.sq _ _ hr hc, Finset.mul_sum,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [zero, row, col, merged, twice, id]
  push_cast
  ring

theorem convolution (hc : Midpoints X) (hb : 2 * n ≤ cap + 2) (h₂ : 2 ≤ cap) :
    Convolution (a.point zero) (a.point row) (a.point col) (a.point merged) := by
  have hr : row.twice.Fits n cap := fun _ _ => ⟨Nat.zero_le _, h₂⟩
  have ht : col.twice.Fits n cap := by
    intro j hj
    simp only [twice, col, id]
    omega
  have hm : merged.Fits n cap := by
    intro j hj
    simp only [merged, id]
    omega
  have hf : row.Fits n cap := fun _ _ => ⟨Nat.zero_le _, by change 1 ≤ cap; omega⟩
  have hg : col.Fits n cap := by
    intro j hj
    simp only [col, id]
    omega
  obtain ⟨hx,hy⟩ := a.middle hr ht hm
  exact ⟨_, _, a.doubled _ hf hr, a.doubled _ hg ht,
    hc _ _ _ hx hy, a.anchor hr ht hm⟩

end Patch

end
end SectionConjecture.LogBound.Flags
