import SectionConjecture.Masser.S8.Core.Siegel
import SectionConjecture.Masser.S1.Grid

/-!
# S8a. The auxiliary function and its extrapolation (Masser 1984, Lemma 14)

Given entire functions `φ₁, …, φ_g, ψ` of one variable (in the application
`φᵢ(z) = θ_{ℓᵢ}(z v)` and `ψ(z) = θ_k(z v)`) and integers `x j` indexed by the box
monomials, the auxiliary function is
`F(z) = z ∑_j x_j z^(j₀) ∏ᵢ φᵢ(z)^(jᵢ) ψ(z)^(g L' - ∑ᵢ jᵢ)`.
It is entire, and where `ψ(z) ≠ 0` it equals `z ψ(z)^(g L') P₀(z, φ(z)/ψ(z))`.
The factor `z` makes it vanish at `0`. If it also vanishes at `1, …, S₀`, the grid
Schwarz lemma (S1c with `t = 1`) bounds it at `0, …, S`.
-/

open OAI.NumberTheory.Transcendence Arith Real

namespace SectionConjecture.Masser.S8a

noncomputable section

variable {g L' : ℕ}

/-- Masser's auxiliary function in one variable. -/
def auxFun (x : (Option (Fin g) → Fin (L' + 1)) → ℤ) (φ : Fin g → ℂ → ℂ) (ψ : ℂ → ℂ)
    (z : ℂ) : ℂ :=
  z * ∑ j, (x j : ℂ) * (z ^ (j none : ℕ) * ((∏ i, φ i z ^ (j (some i) : ℕ)) *
    ψ z ^ (g * L' - ∑ i, (j (some i) : ℕ))))

theorem sum_some_le (j : Option (Fin g) → Fin (L' + 1)) :
    ∑ i, (j (some i) : ℕ) ≤ g * L' := by
  calc ∑ i, (j (some i) : ℕ) ≤ ∑ _i : Fin g, L' :=
        Finset.sum_le_sum fun i _ => Nat.lt_succ_iff.mp (j (some i)).2
    _ = g * L' := by simp

/-- The point `(z, φ(z)/ψ(z))`. -/
def auxPt (φ : Fin g → ℂ → ℂ) (ψ : ℂ → ℂ) (z : ℂ) : Option (Fin g) → ℂ :=
  fun k => Option.elim k z fun i => φ i z / ψ z

theorem auxFun_eq (x : (Option (Fin g) → Fin (L' + 1)) → ℤ) (φ : Fin g → ℂ → ℂ)
    (ψ : ℂ → ℂ) {z : ℂ} (hz : ψ z ≠ 0) :
    auxFun x φ ψ z = z * ψ z ^ (g * L') *
      ∑ j, (∏ k, auxPt φ ψ z k ^ (j k : ℕ)) * x j := by
  rw [auxFun, mul_assoc z]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.prod_option]
  simp only [auxPt, Option.elim_none, Option.elim_some, div_pow, Finset.prod_div_distrib,
    Finset.prod_pow_eq_pow_sum]
  rw [pow_sub₀ _ hz (sum_some_le j)]
  field_simp

theorem differentiable_auxFun (x : (Option (Fin g) → Fin (L' + 1)) → ℤ)
    {φ : Fin g → ℂ → ℂ} {ψ : ℂ → ℂ} (hφ : ∀ i, Differentiable ℂ (φ i))
    (hψ : Differentiable ℂ ψ) : Differentiable ℂ (auxFun x φ ψ) := by
  unfold auxFun
  refine differentiable_id.mul (Differentiable.fun_sum fun j _ => ?_)
  refine (differentiable_const _).mul ((differentiable_id.pow _).mul ?_)
  refine (Differentiable.fun_finsetProd fun i _ => (hφ i).pow _).mul (hψ.pow _)

theorem norm_auxFun_le (x : (Option (Fin g) → Fin (L' + 1)) → ℤ) (φ : Fin g → ℂ → ℂ)
    (ψ : ℂ → ℂ) {R G X : ℝ} (hR : 1 ≤ R) (hG : 1 ≤ G) (hx : ∀ j, |(x j : ℝ)| ≤ exp X)
    {z : ℂ} (hz : ‖z‖ ≤ R) (hφ : ∀ i, ‖φ i z‖ ≤ G) (hψ : ‖ψ z‖ ≤ G) :
    ‖auxFun x φ ψ z‖ ≤ R ^ (L' + 1) * ((L' + 1) ^ (g + 1) : ℕ) * exp X * G ^ (g * L') := by
  have hterm : ∀ j : Option (Fin g) → Fin (L' + 1),
      ‖(x j : ℂ) * (z ^ (j none : ℕ) * ((∏ i, φ i z ^ (j (some i) : ℕ)) *
        ψ z ^ (g * L' - ∑ i, (j (some i) : ℕ))))‖ ≤ exp X * (R ^ L' * G ^ (g * L')) := by
    intro j
    rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_prod]
    have h1 : ‖(x j : ℂ)‖ ≤ exp X := by
      rw [show ‖(x j : ℂ)‖ = |(x j : ℝ)| by simp]
      exact hx j
    have h2 : ‖z‖ ^ (j none : ℕ) ≤ R ^ L' :=
      (pow_le_pow_left₀ (norm_nonneg z) hz _).trans
        (pow_le_pow_right₀ hR (Nat.lt_succ_iff.mp (j none).2))
    have h3 : (∏ i, ‖φ i z ^ (j (some i) : ℕ)‖) ≤ G ^ ∑ i, (j (some i) : ℕ) := by
      rw [← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_le_prod₀ (fun i _ => norm_nonneg _)
        fun i _ => by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hφ i) _
    have h4 : ‖ψ z‖ ^ (g * L' - ∑ i, (j (some i) : ℕ)) ≤
        G ^ (g * L' - ∑ i, (j (some i) : ℕ)) := pow_le_pow_left₀ (norm_nonneg _) hψ _
    have h5 : G ^ (∑ i, (j (some i) : ℕ)) * G ^ (g * L' - ∑ i, (j (some i) : ℕ)) =
        G ^ (g * L') := by
      rw [← pow_add, Nat.add_sub_cancel' (sum_some_le j)]
    have hG0 : 0 ≤ G := zero_le_one.trans hG
    calc ‖(x j : ℂ)‖ * (‖z‖ ^ (j none : ℕ) * ((∏ i, ‖φ i z ^ (j (some i) : ℕ)‖) *
          ‖ψ z‖ ^ (g * L' - ∑ i, (j (some i) : ℕ))))
        ≤ exp X * (R ^ L' * (G ^ (∑ i, (j (some i) : ℕ)) *
          G ^ (g * L' - ∑ i, (j (some i) : ℕ)))) := by gcongr
      _ = exp X * (R ^ L' * G ^ (g * L')) := by rw [h5]
  rw [auxFun, norm_mul]
  have hsum := (norm_sum_le Finset.univ _).trans
    (Finset.sum_le_sum (s := Finset.univ) fun j _ => hterm j)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have hcard : (Fintype.card (Option (Fin g) → Fin (L' + 1)) : ℝ) =
      ((L' + 1) ^ (g + 1) : ℕ) := by
    simp [Fintype.card_option]
  rw [hcard] at hsum
  calc ‖z‖ * ‖∑ j, (x j : ℂ) * (z ^ (j none : ℕ) * ((∏ i, φ i z ^ (j (some i) : ℕ)) *
        ψ z ^ (g * L' - ∑ i, (j (some i) : ℕ))))‖
      ≤ R * (((L' + 1) ^ (g + 1) : ℕ) * (exp X * (R ^ L' * G ^ (g * L')))) :=
        mul_le_mul hz hsum (norm_nonneg _) (zero_le_one.trans hR)
    _ = R ^ (L' + 1) * ((L' + 1) ^ (g + 1) : ℕ) * exp X * G ^ (g * L') := by ring

/-- Masser's Lemma 14 with one variable. -/
theorem exists_extrapolation :
    ∃ c : ℝ, 2 ≤ c ∧ ∀ (g L' S₀ S : ℕ) (R G X : ℝ)
      (x : (Option (Fin g) → Fin (L' + 1)) → ℤ) (φ : Fin g → ℂ → ℂ) (ψ : ℂ → ℂ),
      (∀ i, Differentiable ℂ (φ i)) → Differentiable ℂ ψ → 1 ≤ S₀ → S₀ ≤ S →
      c * S ≤ R → 1 ≤ G → (∀ z, ‖z‖ ≤ R → (∀ i, ‖φ i z‖ ≤ G) ∧ ‖ψ z‖ ≤ G) →
      (∀ j, |(x j : ℝ)| ≤ exp X) →
      (∀ s : ℕ, 1 ≤ s → s ≤ S₀ → auxFun x φ ψ s = 0) →
      ∀ s : ℕ, s ≤ S → ‖auxFun x φ ψ s‖ ≤
        R ^ (L' + 1) * ((L' + 1) ^ (g + 1) : ℕ) * exp X * G ^ (g * L') *
          (c * S / R) ^ (S₀ + 1) * (c * S / S₀) ^ S₀ := by
  obtain ⟨c, hc, hgrid⟩ := Masser.norm_le_of_grid 1
  refine ⟨c, hc, fun g L' S₀ S R G X x φ ψ hφ hψ hS₀ hS₀S hR hG hbound hx hzero s hs => ?_⟩
  have hS1 : (1 : ℝ) ≤ S := by exact_mod_cast hS₀.trans hS₀S
  have hR1 : 1 ≤ R := by nlinarith
  let F : (Fin 1 → ℂ) → ℂ := fun w => auxFun x φ ψ (w 0)
  have hF : Differentiable ℂ F :=
    (differentiable_auxFun x hφ hψ).comp (differentiable_apply 0)
  have hFz : ∀ t : Fin 1 → ℕ, (∀ i, t i ≤ S₀) → F (fun i => (t i : ℂ)) = 0 := by
    intro t ht
    simp only [F]
    by_cases h0 : t 0 = 0
    · rw [h0, Nat.cast_zero, auxFun, zero_mul]
    · exact hzero (t 0) (Nat.one_le_iff_ne_zero.mpr h0) (ht 0)
  have hFb : ∀ w, ‖w‖ ≤ R → ‖F w‖ ≤
      R ^ (L' + 1) * ((L' + 1) ^ (g + 1) : ℕ) * exp X * G ^ (g * L') := by
    intro w hw
    have hw0 : ‖w 0‖ ≤ R := (norm_le_pi_norm w 0).trans hw
    exact norm_auxFun_le x φ ψ hR1 hG hx hw0 (hbound _ hw0).1 (hbound _ hw0).2
  have hzS : ‖(fun _ : Fin 1 => (s : ℂ))‖ ≤ S := by
    rw [pi_norm_const, Complex.norm_natCast]
    exact_mod_cast hs
  have h := hgrid S₀ S R _ hS₀ (by exact_mod_cast hS₀S) hR F hF hFz hFb _ hzS
  simpa [F] using h

end

end SectionConjecture.Masser.S8a
