import OAI.NumberTheory.Transcendence.Modularity.Pat.BettiDivided

/-!
# A primitive scalar quotient before and after restriction

Fxstart 24–42 and [S] 8361–8393. Keep the chosen integral generator
through every change of coefficients, including the finite levels.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.CuspRoute

open OAI.NumberTheory.Transcendence Modularity.Pat Matrix
open scoped Matrix

/-- On the even divided power with its Tate twist the scalar quotient
has character χ to the power -a. The formula after specialization
holds on the whole finite module, including vectors with no prescribed
integral lift. The section exhibits the same primitive generator. -/
theorem tate_specialization {R S : Type} [CommRing R] [CommRing S]
    (a : ℕ) (q v : Fin 2 → R) (unit : q ⬝ᵥ v = 1)
    (A : DP.Mat R) (χ : Rˣ) (ψ : R)
    (quot : q ᵥ* A = ψ • q) (square : ψ ^ 2 = (↑(χ⁻¹) : R) ^ 2)
    (f : R →+* S) :
    let π : DP.Col (2*a) S →ₗ[S] S := DP.eval (f ∘ q)
    (∀ c : S, π (c • DP.pure (2*a) (f ∘ v)) = c) ∧
    (∀ x, π (f (χ : R) ^ a • (DP.mat (2*a) (A.map f) *ᵥ x)) =
      f (↑(χ⁻¹) : R) ^ a * π x) := by
  have row : (f ∘ q) ᵥ* A.map f = f ψ • (f ∘ q) := by
    funext i
    rw [← f.map_vecMul, quot, Pi.smul_apply, smul_eq_mul, map_mul]
    rfl
  have twist : f (χ : R) ^ a * f ψ ^ (2 * a) = f (↑(χ⁻¹) : R) ^ a := by
    rw [pow_mul, ← f.map_pow ψ 2, square, map_pow, ← mul_pow, pow_two, ← mul_assoc,
      ← map_mul, Units.mul_inv, map_one, one_mul]
  dsimp only
  constructor
  · intro c
    rw [map_smul, DP.eval_pure, ← f.map_dotProduct, unit, map_one, one_pow,
      smul_eq_mul, mul_one]
  · intro x
    rw [map_smul, smul_eq_mul, DP.eval_mat, row, DP.eval_smul, ← mul_assoc, twist]

end SectionConjecture.LogBound.SeedEstimates.CuspRoute
