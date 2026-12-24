import OAI.NumberTheory.Transcendence.Shared.JetMat
import OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux.BlockCost

/-!
# The Taylor gate of a frame, with its cost

[S] (`main.tex`, eq:energy-gate and eq:energy-reexpand, l.9244–9267): for a frame `F`
and two nonzero centres `α, β` of the moving coordinate, `U_α P = J_α(F P)` takes the
first `D` Taylor coefficients of `F P` in the variable `(u − α)/α`, and
`T_{αβ} = U_β U_α⁻¹`. In the basis of the jets at `α`,

  `T_{αβ} = J_D(F(β(1+y))) · R · J_D(F⁻¹(α(1+x)))`,

where `J_D` is the truncated multiplication (`jetMat`) and `R` re-expands a polynomial
of degree below `D` from powers of `x = (u−α)/α` to powers of `y = (u−β)/β`. As
`x = γ + s y` with `γ = (β−α)/α` and `s = β/α`, its entries are
`binom(j,i) γ^{j−i} s^i` (eq:energy-reexpand): no denominator `β − α`.

Here the gate is stated for arbitrary expansions `Φ` (of `F` at the output centre) and
`Ψ` (of `F⁻¹` at the input centre), and an arbitrary affine change `x = γ + s y`, over
any commutative ring (`taylorGate`). The chain rule `T_{βγ} T_{αβ} = T_{αγ}` is
`taylorGate_trans`. Its cost (`quote_taylorGate`) is the sum of the costs of the
first `D` coefficients of `Φ` and `Ψ` and of the powers of `γ` and `s`, plus `O(D)` at
infinity.
-/

namespace SectionConjecture.LogBound.ScalarGates

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith Real
open scoped Kronecker

section Ring

variable {R : Type*} [CommRing R]

/-- The re-expansion of polynomials of degree below `D` under `x = γ + s y`: the column
`j` holds the coefficients of `(γ + s y)^j`. -/
def recentre (D : ℕ) (γ s : R) : Matrix (Fin D) (Fin D) R :=
  Matrix.of fun i j => ((Polynomial.C γ + Polynomial.C s * Polynomial.X) ^ (j : ℕ)).coeff i

theorem recentre_apply (D : ℕ) (γ s : R) (i j : Fin D) :
    recentre D γ s i j = (j : ℕ).choose i * s ^ (i : ℕ) * γ ^ ((j : ℕ) - i) := by
  rw [recentre, Matrix.of_apply, add_comm, add_pow, Polynomial.finsetSum_coeff]
  simp_rw [mul_pow, ← Polynomial.C_pow, mul_assoc, mul_comm (Polynomial.X ^ _),
    ← mul_assoc, ← Polynomial.C_mul, ← Polynomial.C_eq_natCast, ← Polynomial.C_mul,
    Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single (i : ℕ)]
  · rw [ite_eq_left rfl]
    by_cases hij : (i : ℕ) ≤ j
    · ring
    · rw [Nat.choose_eq_zero_of_lt (not_le.1 hij)]
      simp
  · intro k _ hk
    rw [ite_eq_right (Ne.symm hk)]
  · intro hi
    rw [ite_eq_left rfl, Nat.choose_eq_zero_of_lt (by simpa [Nat.lt_succ_iff] using hi)]
    simp

/-- Coefficients of `p ∘ q` for `p` of degree below `D`. -/
private theorem coeff_comp_of_lt {p q : Polynomial R} {D : ℕ} (hp : p.natDegree < D)
    (i : ℕ) :
    (p.comp q).coeff i = ∑ k : Fin D, (q ^ (k : ℕ)).coeff i * p.coeff k := by
  rw [Polynomial.comp, Polynomial.eval₂_eq_sum_range' _ hp, Polynomial.finsetSum_coeff,
    ← Fin.sum_univ_eq_sum_range (fun k => (Polynomial.C (p.coeff k) * q ^ k).coeff i)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Polynomial.coeff_C_mul, mul_comm]

/-- Composing the substitutions `x = γ + s y` and `y = γ' + s' z`. -/
theorem recentre_mul (D : ℕ) (γ s γ' s' : R) :
    recentre D γ' s' * recentre D γ s = recentre D (γ + s * γ') (s * s') := by
  ext i j
  rw [Matrix.mul_apply]
  set q := Polynomial.C γ' + Polynomial.C s' * Polynomial.X
  have hdeg : ((Polynomial.C γ + Polynomial.C s * Polynomial.X) ^ (j : ℕ)).natDegree < D := by
    refine lt_of_le_of_lt (Polynomial.natDegree_pow_le_of_le (m := 1) _ ?_)
      (by rw [mul_one]; exact j.isLt)
    rw [add_comm]
    exact Polynomial.natDegree_linear_le
  have := coeff_comp_of_lt hdeg (q := q) i
  simp only [recentre, Matrix.of_apply] at this ⊢
  rw [← this, Polynomial.pow_comp]
  congr 2
  simp only [q, Polynomial.add_comp, Polynomial.C_comp, Polynomial.mul_comp, Polynomial.X_comp,
    Polynomial.C_add, Polynomial.C_mul]
  ring

theorem recentre_zero_one (D : ℕ) : recentre D (0 : R) 1 = 1 := by
  ext i j
  rw [recentre_apply, one_pow, mul_one, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    simp
  · rw [ite_eq_right hij]
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
    · rw [zero_pow (Nat.sub_ne_zero_of_lt h), mul_zero]
    · rw [Nat.choose_eq_zero_of_lt h, Nat.cast_zero, zero_mul]

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ]

/-- The Taylor gate: the jet at the input centre is turned into a polynomial with
`Ψ` (the expansion of `F⁻¹` there), re-expanded at the output centre, and multiplied
by `Φ` (the expansion of `F` there). Ports are `Λ × Fin D`. -/
def taylorGate (D : ℕ) (Φ Ψ : Matrix Λ Λ (PowerSeries R)) (γ s : R) :
    Matrix (Λ × Fin D) (Λ × Fin D) R :=
  jetMat D Φ * ((1 : Matrix Λ Λ R) ⊗ₖ recentre D γ s) * jetMat D Ψ

/-- `T_{βγ} T_{αβ} = T_{αγ}`, when the expansions of `F⁻¹` and `F` at the middle centre
are inverse. -/
theorem taylorGate_trans (D : ℕ) {Φ₁ Ψ₁ Φ₂ Ψ₂ : Matrix Λ Λ (PowerSeries R)}
    (h : Ψ₂ * Φ₁ = 1) (γ s γ' s' : R) :
    taylorGate D Φ₂ Ψ₂ γ' s' * taylorGate D Φ₁ Ψ₁ γ s =
      taylorGate D Φ₂ Ψ₁ (γ + s * γ') (s * s') := by
  have hj : jetMat D Ψ₂ * jetMat D Φ₁ = 1 := by rw [← jetMat_mul, h, jetMat_one]
  simp only [taylorGate]
  calc _ = jetMat D Φ₂ * ((1 : Matrix Λ Λ R) ⊗ₖ recentre D γ' s') *
        (jetMat D Ψ₂ * jetMat D Φ₁) * ((1 : Matrix Λ Λ R) ⊗ₖ recentre D γ s) *
          jetMat D Ψ₁ := by simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [hj, Matrix.mul_one, Matrix.mul_assoc (jetMat D Φ₂), ← Matrix.mul_kronecker_mul,
        Matrix.mul_one, recentre_mul]

/-- The gate from a centre to itself is the identity. -/
theorem taylorGate_self (D : ℕ) {Φ Ψ : Matrix Λ Λ (PowerSeries R)} (h : Φ * Ψ = 1) :
    taylorGate D Φ Ψ 0 1 = 1 := by
  rw [taylorGate, recentre_zero_one, Matrix.one_kronecker_one, Matrix.mul_one, ← jetMat_mul, h,
    jetMat_one]

/-- The gate between two unit centres `α`, `β`: `x = (β/α − 1) + (β/α) y`. -/
def centreGate (D : ℕ) (Φ Ψ : Matrix Λ Λ (PowerSeries R)) (α β : Rˣ) :
    Matrix (Λ × Fin D) (Λ × Fin D) R :=
  taylorGate D Φ Ψ (↑(β * α⁻¹) - 1) ↑(β * α⁻¹)

theorem centreGate_trans (D : ℕ) {Φ₁ Ψ₁ Φ₂ Ψ₂ : Matrix Λ Λ (PowerSeries R)}
    (h : Ψ₂ * Φ₁ = 1) (α β γ : Rˣ) :
    centreGate D Φ₂ Ψ₂ β γ * centreGate D Φ₁ Ψ₁ α β = centreGate D Φ₂ Ψ₁ α γ := by
  rw [centreGate, centreGate, taylorGate_trans D h, centreGate]
  have hb : (β : R) * ↑β⁻¹ = 1 := Units.mul_inv β
  congr 1 <;> simp only [Units.val_mul] <;> linear_combination (↑α⁻¹ * ↑γ) * hb

/-- The gate back is the inverse. -/
theorem centreGate_inv (D : ℕ) {Φα Ψα Φβ Ψβ : Matrix Λ Λ (PowerSeries R)}
    (hα : Φα * Ψα = 1) (hβ : Ψβ * Φβ = 1) (α β : Rˣ) :
    centreGate D Φα Ψβ β α * centreGate D Φβ Ψα α β = 1 := by
  rw [centreGate_trans D hβ, centreGate, mul_inv_cancel, Units.val_one, sub_self,
    taylorGate_self D hα]

end Ring

/-! ### Cost -/

variable {L K : Type} [Fintype L] [Field K] {Λ : Type} [Fintype Λ] [DecidableEq Λ]
  {e : L → ℕ+} {v : Option Nat.Primes} {σ : K →+* completedAt v} {h : L → ℝ}

/-- The cost of the re-expansion, from the costs of the powers of `γ` and `s`. -/
theorem quote_recentre {D : ℕ} {γ s : Puiseux L K} {m : L → ℤ} {b c : ℝ}
    (Hγ : ∀ k < D, Bill e v σ h m b (γ ^ k)) (Hs : ∀ k < D, Bill e v σ h m c (s ^ k)) :
    Quote e v σ h (m + m) (b + c + infinity v * (3 * D)) (recentre D γ s) := by
  have fee : b + c + infinity v * (3 * D) =
      infinity v * D + (c + b) + infinity v * ((Fintype.card (Fin D) : ℝ) + Fintype.card (Fin D)) := by
    simp only [Fintype.card_fin]
    ring
  rw [fee]
  refine quote_entries fun i j => ?_
  rw [recentre_apply]
  have h1 := ((bill_choose (e := e) (σ := σ) (h := h) j.val i.val).mul (Hs i i.isLt)).mul
    (Hγ (j.val - i.val) (lt_of_le_of_lt (Nat.sub_le ..) j.isLt))
  rw [zero_add] at h1
  refine h1.mono_b ?_
  linarith [mul_le_mul_of_nonneg_left (show (j : ℝ) ≤ D by exact_mod_cast j.isLt.le)
    (infinity_nonneg v)]

/-- The cost of the Taylor gate: the costs of the first `D` coefficients of the two
expansions, of the re-expansion, and `O(D)` at infinity. -/
theorem quote_taylorGate {D : ℕ} {Φ Ψ : Matrix Λ Λ (PowerSeries (Puiseux L K))}
    {γ s : Puiseux L K} {m₁ m₂ m : L → ℤ} {b₁ b₂ b c : ℝ}
    (HΦ : ∀ k < D, Quote e v σ h m₁ b₁ (Φ.map (PowerSeries.coeff k)))
    (HΨ : ∀ k < D, Quote e v σ h m₂ b₂ (Ψ.map (PowerSeries.coeff k)))
    (Hγ : ∀ k < D, Bill e v σ h m b (γ ^ k)) (Hs : ∀ k < D, Bill e v σ h m c (s ^ k)) :
    Quote e v σ h (m₁ + (m + m) + m₂) (b₁ + (b + c) + b₂ + infinity v * (7 * D))
      (taylorGate D Φ Ψ γ s) := by
  have H := ((quote_jetMat HΦ).mul ((quote_one (X := Λ)).kron (quote_recentre Hγ Hs))).mul
    (quote_jetMat HΨ)
  rw [zero_add, zero_add] at H
  refine H.mono_b (le_of_eq ?_)
  ring

end

end SectionConjecture.LogBound.ScalarGates
