import SectionConjecture.Masser.S8.Core.Extrapolation
import SectionConjecture.Masser.S8.Core.Liouville

/-!
# S8a. Vanishing of the auxiliary polynomial on the long segment (Masser 1984, Lemma 15)

If the auxiliary function vanishes at `1, …, S₀`, it is small at `1, …, S` (Lemma 14).
At an `s` where `ψ(s) ≠ 0` it equals `s ψ(s)^(g L') P₀(y s)`, and a nonzero value
`P₀(y s)` is bounded below by Liouville's inequality. When the parameters satisfy the final
inequality of Masser's proof, the two bounds are incompatible, so `P₀(y s) = 0`.
-/

open OAI.NumberTheory.Transcendence Arith Real

namespace SectionConjecture.Masser.S8a

noncomputable section

/-- Masser's Lemma 15 with one variable. -/
theorem exists_vanishing :
    ∃ c : ℝ, 2 ≤ c ∧ ∀ (g L' S₀ S : ℕ) (R G X a cL : ℝ)
      (x : (Option (Fin g) → Fin (L' + 1)) → ℤ) (φ : Fin g → ℂ → ℂ) (ψ : ℂ → ℂ),
      (∀ i, Differentiable ℂ (φ i)) → Differentiable ℂ ψ → 1 ≤ S₀ → S₀ ≤ S →
      c * S ≤ R → 1 ≤ G → (∀ z, ‖z‖ ≤ R → (∀ i, ‖φ i z‖ ≤ G) ∧ ‖ψ z‖ ≤ G) →
      0 ≤ X → (∀ j, |(x j : ℝ)| ≤ exp X) →
      (∀ s : ℕ, 1 ≤ s → s ≤ S₀ → auxFun x φ ψ s = 0) →
      (c * S / R) ^ (S₀ + 1) * (c * S / S₀) ^ S₀ ≤ exp (-(S₀ : ℝ)) →
      ((L' : ℝ) + 1) * log R + log ((L' + 1) ^ (g + 1) : ℕ) + X + g * L' * log G +
        g * L' * a + cL * ((g + 1) * (g + 1) * L' + X + (g + 1) * L' * cL) < S₀ →
      ∀ s : ℕ, 1 ≤ s → s ≤ S → ψ s ≠ 0 → exp (-a) ≤ ‖ψ s‖ →
        HasBoundedHeightCost (auxPt φ ψ s) cL →
        ∑ j, (∏ k, auxPt φ ψ s k ^ (j k : ℕ)) * x j = 0 := by
  obtain ⟨c, hc, hext⟩ := exists_extrapolation
  refine ⟨c, hc, fun g L' S₀ S R G X a cL x φ ψ hφ hψ hS₀ hS₀S hR hG hbound hX hx hzero
    hdec hineq s hs1 hsS hψs hψlow hy => ?_⟩
  by_contra hne
  have hup := hext g L' S₀ S R G X x φ ψ hφ hψ hS₀ hS₀S hR hG hbound hx hzero s hsS
  have hlow := exp_le_norm_box x hX hx hy hne
  simp only [Fintype.card_option, Fintype.card_fin] at hlow
  push_cast at hlow
  rw [auxFun_eq x φ ψ hψs, norm_mul, norm_mul, norm_pow, Complex.norm_natCast] at hup
  have hS1 : (1 : ℝ) ≤ S := by exact_mod_cast hS₀.trans hS₀S
  have hR0 : 0 < R := by nlinarith
  have hG0 : 0 < G := by linarith
  have hJ0 : (0 : ℝ) < ((L' + 1) ^ (g + 1) : ℕ) := by positivity
  set Q := ∑ j, (∏ k, auxPt φ ψ s k ^ (j k : ℕ)) * x j
  set Liou := cL * ((g + 1) * ((g + 1) * L') + X + (g + 1) * L' * cL) with hLiou
  have hs : (1 : ℝ) ≤ s := by exact_mod_cast hs1
  have hψpow : exp (-a) ^ (g * L') ≤ ‖ψ s‖ ^ (g * L') :=
    pow_le_pow_left₀ (exp_pos _).le hψlow _
  have hL : exp (-(g * L' * a + Liou)) ≤ (s : ℝ) * ‖ψ s‖ ^ (g * L') * ‖Q‖ := by
    rw [neg_add, exp_add, show -(g * L' * a : ℝ) = (g * L' : ℕ) * (-a) by push_cast; ring,
      exp_nat_mul]
    calc exp (-a) ^ (g * L') * exp (-Liou) ≤ ‖ψ s‖ ^ (g * L') * ‖Q‖ :=
          mul_le_mul hψpow hlow (exp_pos _).le (by positivity)
      _ ≤ (s : ℝ) * (‖ψ s‖ ^ (g * L') * ‖Q‖) := le_mul_of_one_le_left (by positivity) hs
      _ = _ := by ring
  have hU : (s : ℝ) * ‖ψ s‖ ^ (g * L') * ‖Q‖ ≤
      exp (((L' : ℝ) + 1) * log R + log ((L' + 1) ^ (g + 1) : ℕ) + X + g * L' * log G -
        S₀) := by
    refine hup.trans ?_
    have e : exp (((L' : ℝ) + 1) * log R + log ((L' + 1) ^ (g + 1) : ℕ) + X +
        g * L' * log G - S₀) = R ^ (L' + 1) * ((L' + 1) ^ (g + 1) : ℕ) * exp X *
          G ^ (g * L') * exp (-(S₀ : ℝ)) := by
      rw [sub_eq_add_neg, exp_add, exp_add, exp_add, exp_add, exp_log hJ0,
        show ((L' : ℝ) + 1) * log R = ((L' + 1 : ℕ) : ℝ) * log R by push_cast; ring,
        show (g : ℝ) * L' * log G = ((g * L' : ℕ) : ℝ) * log G by push_cast; ring,
        exp_nat_mul, exp_nat_mul, exp_log hR0, exp_log hG0]
    rw [e, mul_assoc (R ^ (L' + 1) * _ * _ * _)]
    gcongr
  have := hL.trans hU
  rw [exp_le_exp] at this
  have e2 : Liou = cL * ((g + 1) * (g + 1) * L' + X + (g + 1) * L' * cL) := by
    rw [hLiou]; ring
  rw [e2] at this
  linarith

end

end SectionConjecture.Masser.S8a
