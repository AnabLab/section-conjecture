import SectionConjecture.AbelianVarieties.Local.Law
import Mathlib.Analysis.Normed.Field.Ultra

/-!
# Multiples in a local group chart

The unscaled quadratic error is uniform in the number of additions,
because the norm is ultrametric. The second estimate gains the full
norm of the multiplying integer. This gain permits subsequent division
by a factorial.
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

/-- Prime-to-p integers act by units. -/
theorem norm_unit {p n : ℕ} (hp : p.Prime) (hv : ‖(p : L)‖ < 1)
    (hn : ¬p ∣ n) : ‖(n : L)‖ = 1 := by
  refine (norm_natCast_le_one L n).eq_of_not_lt ?_
  intro h
  obtain ⟨a, b, he⟩ := (hp.coprime_iff_not_dvd.mpr hn).isCoprime
  have h' : (a : L) * (p : L) + (b : L) * (n : L) = 1 := by
    simpa using congrArg (Int.castRingHom L) he
  have hs := norm_add_le_max ((a : L) * p) ((b : L) * n)
  rw [h', norm_one, norm_mul, norm_mul] at hs
  apply hs.not_gt
  exact max_lt ((mul_le_of_le_one_left (norm_nonneg _) (norm_intCast_le_one L a)).trans_lt hv)
    ((mul_le_of_le_one_left (norm_nonneg _) (norm_intCast_le_one L b)).trans_lt h)

namespace Law

variable (F : Law O L s)

/-- Repeatedly adding one small point accumulates at most the error
of a single addition. -/
theorem repeated (ht : 0 ≤ t) (hr : t ≤ F.radius) (hc : F.K * t ≤ 1)
    (hx : Near s (O.atZero L) x t) (n : ℕ) :
    ∃ y : O.R →ₐ[k] L, O.toChart.point y = n • O.toChart.point x ∧
      Near s (O.atZero L) y t ∧ ∀ a ∈ s,
        ‖y a - O.atZero L a - (n : L) * (x a - O.atZero L a)‖ ≤ F.K * t ^ 2 := by
  let b := O.atZero L
  have hk : F.K * t ^ 2 ≤ t := by
    rw [sq, ← mul_assoc]
    exact mul_le_of_le_one_left ht hc
  induction n with
  | zero =>
    refine ⟨b, by simp [b], Near.refl _ _ ht, fun a _ => ?_⟩
    simp only [b, Nat.cast_zero, zero_mul, sub_self, norm_zero]
    exact mul_nonneg F.nonneg (sq_nonneg _)
  | succ n ih =>
    obtain ⟨y, hy, hy', he⟩ := ih
    obtain ⟨z, hz, he'⟩ := F.add t ht hr y x hy' hx
    refine ⟨z, by rw [hz, hy, succ_nsmul], ?_, ?_⟩
    · intro a ha
      have h₀ := (norm_add_le_max (y a - b a) (x a - b a)).trans (max_le (hy' a ha) (hx a ha))
      have h₁ := (he' a ha).trans hk
      exact (show ‖z a - b a‖ ≤ t by
        simpa only [b, sub_add_cancel] using (norm_add_le_max _ _).trans (max_le h₁ h₀))
    · intro a ha
      have h := (norm_add_le_max _ _).trans (max_le (he' a ha) (he a ha))
      rw [Nat.cast_succ]
      convert h using 2
      ring

end Law

end
end SectionConjecture.AV.Local
