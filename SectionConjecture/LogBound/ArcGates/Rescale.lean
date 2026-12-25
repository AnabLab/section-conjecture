import SectionConjecture.LogBound.ScalarGates.Taylor

/-!
# From multiplicative to additive jets

Bridge item (4) for the arc gates (`#542`, R5). The gates of `ScalarGates.centreGate` use the
jets in the multiplicative variable `y = (u − β)/β` at a centre `β`. openai/math's
`FourierFrames.transitionMatrix` uses the additive variable `X = u − β`. As `X = β y`, the
two are related by the diagonal rescaling `S_β = diag(β^k)` of the mode index:

  `centreGate D (Φ_β ∘ (β·)) (Ψ_α ∘ (α·)) α β · S_α = S_β · taylorGate D Φ_β Ψ_α (β − α) 1`,

where `Φ_β` and `Ψ_α` are the additive expansions (`jetMat_rescale`, `recentre_scale`,
`centreGate_rescale`). The right-hand gate is the additive one: truncated multiplication by
the expansions, and the Taylor translation by `β − α` (`recentre D x 1`, whose entries are
`binom(j,i) x^{j−i}`). `S` fixes the mode origin.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.ScalarGates

open scoped Kronecker
open OAI.NumberTheory.Transcendence (jetMat jetMat_apply)

variable {R : Type*} [CommRing R]

/-- The rescaling `diag(c^k)` of the mode index `k < D`. -/
def modeScale (D : ℕ) (c : R) : Matrix (Fin D) (Fin D) R :=
  Matrix.diagonal fun k => c ^ (k : ℕ)

/-- Rescaling the variable of the expansions conjugates truncated multiplication by the
rescaling of the modes. -/
theorem jetMat_rescale {Λ : Type*} [Fintype Λ] [DecidableEq Λ] (D : ℕ)
    (Φ : Matrix Λ Λ (PowerSeries R)) (c : R) :
    jetMat D (Φ.map (PowerSeries.rescale c)) * ((1 : Matrix Λ Λ R) ⊗ₖ modeScale D c) =
      ((1 : Matrix Λ Λ R) ⊗ₖ modeScale D c) * jetMat D Φ := by
  have hd : ((1 : Matrix Λ Λ R) ⊗ₖ modeScale D c) =
      Matrix.diagonal fun x : Λ × Fin D => c ^ (x.2 : ℕ) := by
    rw [modeScale, ← Matrix.diagonal_one, Matrix.diagonal_kronecker_diagonal]
    simp
  rw [hd]
  ext ⟨a, i⟩ ⟨b, j⟩
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [jetMat_apply, Matrix.map_apply, PowerSeries.coeff_rescale]
  split_ifs with h
  · rw [← pow_mul_pow_sub c h]
    ring
  · simp

/-- The multiplicative re-expansion between unit centres, conjugated by the rescalings, is
the additive Taylor translation by `β − α`. -/
theorem recentre_scale (D : ℕ) (α β : Rˣ) :
    recentre D (((β * α⁻¹ : Rˣ) : R) - 1) ((β * α⁻¹ : Rˣ) : R) * modeScale D (α : R) =
      modeScale D (β : R) * recentre D ((β : R) - α) 1 := by
  rw [modeScale, modeScale]
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, recentre_apply, recentre_apply]
  by_cases hij : (i : ℕ) ≤ j
  · have hb : (↑(β * α⁻¹) : R) - 1 = ((β : R) - α) * ↑α⁻¹ := by
      rw [Units.val_mul, sub_mul, Units.mul_inv]
    rw [hb, Units.val_mul, mul_pow, mul_pow, one_pow, mul_one]
    have ha : (α : R) ^ (j : ℕ) = (α : R) ^ (i : ℕ) * (α : R) ^ ((j : ℕ) - i) := by
      rw [← pow_add, Nat.add_sub_cancel' hij]
    rw [ha]
    have hu : (↑α⁻¹ : R) * α = 1 := Units.inv_mul α
    calc _ = ((j : ℕ).choose i : R) * β ^ (i : ℕ) * ((β : R) - α) ^ ((j : ℕ) - i) *
          ((↑α⁻¹ * α) ^ (i : ℕ) * (↑α⁻¹ * α) ^ ((j : ℕ) - i)) := by ring
      _ = _ := by rw [hu, one_pow, one_pow]; ring
  · rw [Nat.choose_eq_zero_of_lt (not_le.1 hij)]
    simp

/-- The gate between unit centres, with expansions in the multiplicative variables, is the
additive gate conjugated by the rescalings of the modes. -/
theorem centreGate_rescale {Λ : Type*} [Fintype Λ] [DecidableEq Λ] (D : ℕ)
    (Φ Ψ : Matrix Λ Λ (PowerSeries R)) (α β : Rˣ) :
    centreGate D (Φ.map (PowerSeries.rescale (β : R))) (Ψ.map (PowerSeries.rescale (α : R)))
        α β * ((1 : Matrix Λ Λ R) ⊗ₖ modeScale D (α : R)) =
      ((1 : Matrix Λ Λ R) ⊗ₖ modeScale D (β : R)) *
        taylorGate D Φ Ψ ((β : R) - α) 1 := by
  rw [centreGate, taylorGate, taylorGate]
  set Sα := (1 : Matrix Λ Λ R) ⊗ₖ modeScale D (α : R)
  set Sβ := (1 : Matrix Λ Λ R) ⊗ₖ modeScale D (β : R)
  have hrec : ((1 : Matrix Λ Λ R) ⊗ₖ
      recentre D (((β * α⁻¹ : Rˣ) : R) - 1) ((β * α⁻¹ : Rˣ) : R)) * Sα =
      Sβ * ((1 : Matrix Λ Λ R) ⊗ₖ recentre D ((β : R) - α) 1) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, recentre_scale]
  calc _ = jetMat D (Φ.map (PowerSeries.rescale (β : R))) *
        ((1 : Matrix Λ Λ R) ⊗ₖ recentre D (((β * α⁻¹ : Rˣ) : R) - 1) ((β * α⁻¹ : Rˣ) : R)) *
        (jetMat D (Ψ.map (PowerSeries.rescale (α : R))) * Sα) := by
          simp only [Matrix.mul_assoc, Sα]
    _ = jetMat D (Φ.map (PowerSeries.rescale (β : R))) *
        (((1 : Matrix Λ Λ R) ⊗ₖ
          recentre D (((β * α⁻¹ : Rˣ) : R) - 1) ((β * α⁻¹ : Rˣ) : R)) * Sα) * jetMat D Ψ := by
          rw [jetMat_rescale]; simp only [Matrix.mul_assoc, Sα]
    _ = (jetMat D (Φ.map (PowerSeries.rescale (β : R))) * Sβ) *
        ((1 : Matrix Λ Λ R) ⊗ₖ recentre D ((β : R) - α) 1) * jetMat D Ψ := by
          rw [hrec]; simp only [Matrix.mul_assoc, Sβ]
    _ = _ := by
          rw [jetMat_rescale]; simp only [Matrix.mul_assoc, Sβ]

end SectionConjecture.LogBound.ScalarGates
