import SectionConjecture.AbelianVarieties.Local.Multiples

/-!
# Uniform scaling of the logarithm coordinates

At every multiplication by p the point has already shrunk by the
absolute value of the previous multiplier. This allows one loss of
1 / |p| for the entire calculation.
-/

open SAV Filter Topology
open scoped TensorProduct

namespace SectionConjecture.AV.Local

noncomputable section

variable {k : Type} [Field k] {L : Type} [NormedField L] [Algebra k L]
  {R : Type} [CommRing R] [Algebra k R] {G : AbVar k}

variable {O : OriginChart G} {s : Finset O.R} {x y : O.R →ₐ[k] L} {t r c : ℝ}

open IsUltrametricDist

variable [IsUltrametricDist L]

namespace Law

variable (F : Law O L s) {p : ℕ} {D : ℝ}

/-- A first-order bound with small quadratic remainder also controls
the size of the new point. -/
private lemma near_of_error (ht : 0 ≤ t) (hd : D * t ≤ 1)
    (hx : Near s (O.atZero L) x t) {n : ℕ}
    (he : ∀ a ∈ s, ‖y a - O.atZero L a - (n : L) * (x a - O.atZero L a)‖ ≤
      D * ‖(n : L)‖ * t ^ 2) : Near s (O.atZero L) y (‖(n : L)‖ * t) := by
  intro a ha
  have hm : ‖(n : L) * (x a - O.atZero L a)‖ ≤ ‖(n : L)‖ * t := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hx _ ha) (norm_nonneg _)
  have hn : D * ‖(n : L)‖ * t ^ 2 ≤ ‖(n : L)‖ * t := by
    calc
      _ = D * t * (‖(n : L)‖ * t) := by ring
      _ ≤ _ := mul_le_of_le_one_left (by positivity) hd
  simpa only [sub_add_cancel] using
    (norm_add_le_max _ _).trans (max_le ((he a ha).trans hn) hm)

/-- One exponent-independent estimate for every positive integer,
including highly divisible multipliers. -/
theorem scaled (hp : p.Prime) (hv : ‖(p : L)‖ < 1) (hD : 0 ≤ D) (hK : F.K ≤ D * ‖(p : L)‖)
    (ht : 0 ≤ t) (hr : t ≤ F.radius) (hd : D * t ≤ 1)
    (hx : Near s (O.atZero L) x t) (n : ℕ) :
    ∃ y : O.R →ₐ[k] L, O.toChart.point y = n • O.toChart.point x ∧
      Near s (O.atZero L) y (‖(n : L)‖ * t) ∧ ∀ a ∈ s,
        ‖y a - O.atZero L a - (n : L) * (x a - O.atZero L a)‖ ≤ D * ‖(n : L)‖ * t ^ 2 := by
  have hk := hK.trans (mul_le_of_le_one_right hD hv.le)
  have hkt := (mul_le_mul_of_nonneg_right hk ht).trans hd
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst n
      refine ⟨O.atZero L, by simp, Near.refl _ _ (by simp), fun a _ => ?_⟩
      simp
    by_cases hdiv : p ∣ n
    · obtain ⟨q, rfl⟩ := hdiv
      have hq : 0 < q := Nat.pos_of_ne_zero (right_ne_zero_of_mul hn)
      have hlt : q < p * q := by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hq
      obtain ⟨v, he, hnear, herror⟩ := ih q hlt
      have hle := mul_le_of_le_one_left ht (norm_natCast_le_one L q)
      have hkr := (mul_le_mul_of_nonneg_left hle F.nonneg).trans hkt
      obtain ⟨w, hw, _, herr⟩ := F.repeated (by positivity) (hle.trans hr) hkr hnear p
      have hfinal (a) (ha : a ∈ s) :
          ‖w a - O.atZero L a - ((p * q : ℕ) : L) * (x a - O.atZero L a)‖ ≤
            D * ‖((p * q : ℕ) : L)‖ * t ^ 2 := by
        rw [Nat.cast_mul, norm_mul]
        have h₁ : F.K * (‖(q : L)‖ * t) ^ 2 ≤ D * (‖(p : L)‖ * ‖(q : L)‖) * t ^ 2 := by
          rw [mul_pow, ← mul_assoc, ← mul_assoc D]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul hK (pow_le_of_le_one (norm_nonneg _) (norm_natCast_le_one L q)
              (by decide : 2 ≠ 0)) (sq_nonneg _) (by positivity)) (sq_nonneg _)
        have h₂ : ‖(p : L) * (v a - O.atZero L a - (q : L) * (x a - O.atZero L a))‖ ≤
            D * (‖(p : L)‖ * ‖(q : L)‖) * t ^ 2 := by
          rw [norm_mul]
          exact (mul_le_mul_of_nonneg_left (herror a ha) (norm_nonneg _)).trans_eq (by ring)
        have h := (norm_add_le_max _ _).trans (max_le ((herr a ha).trans h₁) h₂)
        convert h using 2
        ring
      exact ⟨w, by rw [hw, he, mul_smul], near_of_error ht hd hx hfinal, hfinal⟩
    · obtain ⟨v, he, hnear, herr⟩ := F.repeated ht hr hkt hx n
      refine ⟨v, he, ?_, fun a ha => ?_⟩
      · rwa [norm_unit hp hv hdiv, one_mul]
      · rw [norm_unit hp hv hdiv, mul_one]
        exact (herr a ha).trans (mul_le_mul_of_nonneg_right hk (sq_nonneg _))

end Law
end
end SectionConjecture.AV.Local
