import SectionConjecture.LogBound.Coding.OutputJets

/-!
# A rational polynomial that rounds a nilpotent perturbation of a root

Proof-Bands §3 and pocode 135–162. For a separable polynomial f,
take an inverse of f' modulo f. Subtract the product of this inverse
and f from X. The resulting polynomial fixes all roots simultaneously
and has zero derivative there. Iterating it kills the displacement in
any nilpotent extension of the prescribed order.
-/

namespace SectionConjecture.LogBound.Coding.Interpolation

noncomputable section

open Polynomial

variable {F A : Type} [Field F] [CommRing A] [Algebra F A] {f : F[X]}

/-- One correction works in any commutative algebra, including the
truncated output jets. -/
theorem correction (hf : f.Separable) :
    ∃ p : F[X], ∀ {A : Type} [CommRing A] [Algebra F A] (x : A),
      aeval x f = 0 → aeval x p = x ∧ aeval x (derivative p) = 0 := by
  obtain ⟨u, v, huv⟩ := hf
  refine ⟨X - v * f, ?_⟩
  intro A _ _ x hx
  have h := congrArg (aeval x) huv
  simp only [map_add, map_mul, map_one, hx, mul_zero, zero_add] at h
  simp only [map_sub, map_mul, hx, mul_zero, aeval_X, sub_zero,
    derivative_X, derivative_mul, map_one, map_add, zero_add, h, sub_self, and_self]

/-- At a fixed point with vanishing derivative, the error is divisible
by the square of the original displacement. -/
theorem quadratic {x : A} (hp : aeval x f = x) (hd : aeval x (derivative f) = 0) (y : A) :
    (y - x) ^ 2 ∣ aeval y f - x := by
  obtain ⟨c, hc⟩ := exists_mul_sq_add_linear_part_eq_eval_add (f.map (algebraMap F A)) x (y - x)
  rw [derivative_map, eval_map_algebraMap, eval_map_algebraMap, eval_map_algebraMap, hp, hd,
    add_sub_cancel, zero_mul, add_zero] at hc
  exact ⟨c, by rw [← hc, add_sub_cancel_right, mul_comm]⟩

/-- The N-th iterate suffices, uniformly for all roots and embeddings. -/
theorem retract (hf : f.Separable) (N : ℕ) :
    ∃ p : F[X], ∀ {A : Type} [CommRing A] [Algebra F A] {x y : A},
      aeval x f = 0 → (y - x) ^ (N + 1) = 0 → aeval y p = x := by
  obtain ⟨q, hq⟩ := correction hf
  induction N with
  | zero =>
    refine ⟨X, ?_⟩
    intro A _ _ x y _ h
    rw [zero_add, pow_one, sub_eq_zero] at h
    exact (aeval_X y).trans h
  | succ N ih =>
    obtain ⟨p, hp⟩ := ih
    refine ⟨p.comp q, ?_⟩
    intro A _ _ x y hx h
    rw [aeval_comp]
    refine hp hx ?_
    obtain ⟨hq₁, hq₂⟩ := hq x hx
    obtain ⟨c, hc⟩ := quadratic hq₁ hq₂ y
    rw [hc, mul_pow, ← pow_mul, pow_eq_zero_of_le (by omega) h, zero_mul]

end
end SectionConjecture.LogBound.Coding.Interpolation
