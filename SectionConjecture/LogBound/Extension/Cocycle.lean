import SectionConjecture.AbelianVarieties.Local.Existence

/-!
# Vertical coordinates near the origin of a vector extension

§10, after (10.2) (`eq:uve`). In a trivialization through the identity,
the error in adding two vertical coordinates is a regular function of
the two projections. Its numerator vanishes on both axes, giving a
quadratic estimate using the abelian chart alone. We keep the choice
of an origin section separate from the lift of the input point.
-/

open Filter Topology SAV
open scoped TensorProduct

namespace SectionConjecture.LogBound.Vertical

open AV AV.Local

noncomputable section

variable {k : Type} [Field k] {L : Type} [NormedField L] [Algebra k L]
  {G : AbVar k} {O : OriginChart G}
  {B : Type} [AddCommGroup B] {π : B →+ G.Point L} {f : B → L}

/-- A vertical coordinate of a local trivialization. Values outside
the chart may be filled arbitrarily. The denominator can be shrunk to
account for the domain of the sum. -/
structure Coordinate (O : OriginChart G) (π : B →+ G.Point L) (f : B → L) where
  zero : f 0 = 0
  num : O.R ⊗[k] O.R
  den : O.R ⊗[k] O.R
  nonzero : pair (O.atZero L) (O.atZero L) den ≠ 0
  defect : ∀ (P Q : B) (x y : O.R →ₐ[k] L),
    O.toChart.point x = π P → O.toChart.point y = π Q → pair x y den ≠ 0 →
      pair x y num = pair x y den * (f (P + Q) - f P - f Q)

namespace Coordinate

variable (w : Coordinate O π f) {s : Finset O.R}

include w in
/-- Uniform quadratic estimate. The vertical coordinates need not
themselves be small and the field need not be complete. -/
theorem quadratic (hs : Algebra.adjoin k (s : Set O.R) = ⊤) :
    ∃ r K : ℝ, 0 < r ∧ 0 ≤ K ∧
      ∀ t : ℝ, 0 ≤ t → t ≤ r → ∀ (P Q : B) (x y : O.R →ₐ[k] L),
      O.toChart.point x = π P → O.toChart.point y = π Q →
      Near s (O.atZero L) x t → Near s (O.atZero L) y t →
      ‖f (P + Q) - f P - f Q‖ ≤ K * t ^ 2 := by
  let a := O.atZero L
  obtain ⟨r, c, hr, hr', hc, hl⟩ := lower_den hs w.nonzero
  obtain ⟨_, H, _, hH, hm⟩ := pair_bounds a hs w.num
  refine ⟨r, H / c, hr, by positivity, fun t ht ht' P Q x y hp hq hx hy => ?_⟩
  have ha := Near.refl s a hr.le
  have ho : O.toChart.point a = π 0 := by simp [a]
  have h₁ : pair x a w.num = 0 := by
    rw [w.defect P 0 _ _ hp ho (norm_pos_iff.mp (hc.trans_le (hl x a (hx.mono ht') ha)))]
    simp [w.zero]
  have h₂ : pair a y w.num = 0 := by
    rw [w.defect 0 Q _ _ ho hq (norm_pos_iff.mp (hc.trans_le (hl a y ha (hy.mono ht'))))]
    simp [w.zero]
  have h₃ : pair a a w.num = 0 := by
    rw [w.defect 0 0 _ _ ho ho w.nonzero]
    simp [w.zero]
  have hd := hl x y (hx.mono ht') (hy.mono ht')
  have he := (hm t ht (ht'.trans hr') x y hx hy).2
  rw [h₁, h₂, h₃, sub_zero, sub_zero, add_zero,
    w.defect P Q x y hp hq (norm_pos_iff.mp (hc.trans_le hd)), norm_mul] at he
  rw [div_mul_eq_mul_div, le_div_iff₀ hc, mul_comm _ c]
  exact (mul_le_mul_of_nonneg_right hd (norm_nonneg _)).trans he

end Coordinate

open IsUltrametricDist

variable [IsUltrametricDist L] {p : ℕ}

/-- Given a sequence of multiples of a single lift, control the
additive error at every subprogression of step r. -/
def Quadratic (v : ℕ → L) (K : ℝ) : Prop :=
  ∀ r i j : ℕ, ‖v ((i + j) * r) - v (i * r) - v (j * r)‖ ≤ K * ‖(r : L)‖ ^ 2

namespace Quadratic

variable {v : ℕ → L} {K : ℝ} (hv : Quadratic v K) (hz : v 0 = 0) (hk : 0 ≤ K)

include hv hz hk

/-- The ultrametric triangle inequality avoids a factor for the
number of additions. -/
theorem repeated (r n : ℕ) :
    ‖v (n * r) - (n : L) * v r‖ ≤ K * ‖(r : L)‖ ^ 2 := by
  induction n with
  | zero =>
    simp only [zero_mul, Nat.cast_zero, hz, sub_zero, norm_zero]
    positivity
  | succ n ih =>
    have he : v ((n + 1) * r) - ((n + 1 : ℕ) : L) * v r =
        (v ((n + 1) * r) - v (n * r) - v (1 * r)) + (v (n * r) - (n : L) * v r) := by
      rw [Nat.cast_add, Nat.cast_one, one_mul]
      ring
    rw [he]
    exact (norm_add_le_max _ _).trans (max_le (hv r n 1) ih)

/-- A bound homogeneous in the multiplier, including p-divisible
multipliers. This is the vertical analogue of `AV.Local.Law.scaled`. -/
theorem scaled (hp : p.Prime) (h : ‖(p : L)‖ < 1) {D : ℝ} (hd : 0 ≤ D)
    (hK : K ≤ D * ‖(p : L)‖) (n : ℕ) :
    ‖v n - (n : L) * v 1‖ ≤ D * ‖(n : L)‖ := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · simp [hn, hz]
    by_cases hh : p ∣ n
    · obtain ⟨q, rfl⟩ := hh
      have hq : 0 < q := Nat.pos_of_ne_zero (right_ne_zero_of_mul hn)
      have hlt : q < p * q := by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hq
      rw [Nat.cast_mul, norm_mul, ← mul_assoc]
      have h₁ : ‖v (p * q) - (p : L) * v q‖ ≤ D * ‖(p : L)‖ * ‖(q : L)‖ := by
        refine (hv.repeated hz hk q p).trans (mul_le_mul hK ?_ (sq_nonneg _) (by positivity))
        rw [sq]
        exact mul_le_of_le_one_right (norm_nonneg _) (norm_natCast_le_one L q)
      have h₂ : ‖(p : L) * (v q - (q : L) * v 1)‖ ≤ D * ‖(p : L)‖ * ‖(q : L)‖ := by
        rw [norm_mul, mul_comm D, mul_assoc]
        exact mul_le_mul_of_nonneg_left (ih q hlt) (norm_nonneg _)
      have he : v (p * q) - (p : L) * q * v 1 =
          (v (p * q) - (p : L) * v q) + (p : L) * (v q - (q : L) * v 1) := by ring
      rw [he]
      exact (norm_add_le_max _ _).trans (max_le h₁ h₂)
    · rw [norm_unit hp h hh, mul_one]
      simpa using (hv.repeated hz hk 1 n).trans
        (show K * ‖((1 : ℕ) : L)‖ ^ 2 ≤ D by
          simpa using hK.trans (mul_le_of_le_one_right hd h.le))

end Quadratic

end
end SectionConjecture.LogBound.Vertical
