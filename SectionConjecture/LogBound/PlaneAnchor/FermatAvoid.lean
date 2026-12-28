import SectionConjecture.LogBound.PlaneAnchor.FermatNode
import Mathlib.Algebra.Polynomial.Roots

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Fermat

/-- The forbidden critical values miss the positive access path and
a sufficiently small punctured disk. The initial Fermat point is allowed. -/
theorem exists_avoid {d : ℕ} (hd : 3 ≤ d) {a : ℂ}
    (ha : (a ^ d).im = 0) (hn : (a ^ d).re ≤ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℂ, t ≠ 0 → (0 ≤ t.re ∨ ‖t‖ ≤ ε) →
      ∀ x y : ℂ, x ^ (d - 1) = a ^ (d - 1) → y ^ (d - 1) = a ^ (d - 1) →
      2 * ((d : ℂ) - 1) * a ^ d - t ≠ ((d : ℂ) - 1) * a ^ (d - 1) * (x + y) := by
  have pos : 0 < d - 1 := by omega
  by_cases h : a = 0
  · subst a
    refine ⟨1, one_pos, ?_⟩
    intro t ht _ x y _ _
    simpa [zero_pow (show d ≠ 0 by omega), zero_pow pos.ne'] using ht
  have hn' : (a ^ d).re < 0 :=
    lt_of_le_of_ne hn fun hre => pow_ne_zero d h (Complex.ext hre ha)
  let roots₀ := {x : ℂ | x ^ (d - 1) = a ^ (d - 1)}
  have fin : roots₀.Finite := by
    simpa [roots₀, Polynomial.IsRoot, sub_eq_zero] using
      Polynomial.finite_setOfPred_isRoot (Polynomial.X_pow_sub_C_ne_zero pos (a ^ (d - 1)))
  let value (z : ℂ × ℂ) :=
    2 * ((d : ℂ) - 1) * a ^ d - ((d : ℂ) - 1) * a ^ (d - 1) * (z.1 + z.2)
  let bad := (value '' (roots₀ ×ˢ roots₀)) \ {0}
  have finite : bad.Finite := ((fin.prod fin).image value).subset Set.diff_subset
  have outside : (0 : ℂ) ∈ badᶜ := fun hm => hm.2 rfl
  obtain ⟨ε, hε, avoid⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (finite.isClosed.isOpen_compl.mem_nhds outside)
  refine ⟨ε, hε, ?_⟩
  intro t ht near x y hx hy eq
  have tv : value (x, y) = t := by
    dsimp only [value]
    rw [← eq, sub_sub_cancel]
  rcases near with right | small
  · apply ht
    refine ((node hd ha hn' right x y).mp ⟨?_, ?_, ?_⟩).1
    · have power (z : ℂ) (hz : z ^ (d - 1) = a ^ (d - 1)) :
          z ^ d = a ^ (d - 1) * z := by
        rw [← hz, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ d)]
      rw [eval_summand, eval_summand, power x hx, power y hy, ← tv]
      dsimp only [value]
      ring
    · rw [eval_derivative_summand, hx, sub_self]
    · rw [eval_derivative_summand, hy, sub_self]
  · have mem : t ∈ Metric.closedBall (0 : ℂ) ε := by
      simpa [Metric.mem_closedBall] using small
    exact avoid mem ⟨⟨(x, y), ⟨hx, hy⟩, tv⟩, ht⟩

end SectionConjecture.LogBound.PlaneAnchor.Fermat
