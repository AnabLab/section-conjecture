import SectionConjecture.LogBound.PlaneAnchor.LimitColumns
import SectionConjecture.LogBound.CurveAnchor.Turn

/-!
# The two turn tests in an arbitrary ray marking

A rational matrix `h` intertwines the inertia `T` of a ray basis with the truncated
exponential `F = 1 + c N + (c² / 2) N²` of a nonzero multiple of the Hom logarithm `N`.
The coinvariant projection, read in the ray marking and in any marking of the quotient, is
then fixed by `T`, and it sends the kernel of `(T - 1) ^ r` into the weight step `r - 1` of
the plane factor. These are the two conclusions of `CurveDetection.Link.turn`
(C2, steps 14 and 15 of the plan on issue #2721). Neither `h` nor the change of marking on
the quotient has to be invertible.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.LimitColumns

open Matrix

namespace RayTurn

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- If `N ^ 3 = 0`, the logarithm `N` is a multiple of `F - 1`, where `F` is the exponential
of `c N` truncated after the quadratic term. -/
theorem log_eq_mul {𝕜 : Type*} [Field 𝕜] {N : Matrix m m 𝕜} (cube : N ^ 3 = 0)
    {c : 𝕜} (hc : c ≠ 0) :
    N = (c⁻¹ • 1 - (2 : 𝕜)⁻¹ • N) * (1 + c • N + (c ^ 2 / 2) • N ^ 2 - 1) := by
  have e : 1 + c • N + (c ^ 2 / 2) • N ^ 2 - 1 = c • N + (c ^ 2 / 2) • N ^ 2 := by abel
  have h3 : N * N ^ 2 = 0 := by rw [← pow_succ', cube]
  rw [e, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, h3, smul_zero, add_zero,
    ← pow_two, smul_smul]
  rw [mul_inv_cancel₀ hc, one_smul, show c ^ 2 / 2 * c⁻¹ = c * 2⁻¹ by field_simp,
    add_sub_cancel_right]

/-- The factor in `log_eq_mul` commutes with `F - 1`. -/
theorem commute_factor {𝕜 : Type*} [Field 𝕜] (N : Matrix m m 𝕜) (c : 𝕜) :
    Commute (c⁻¹ • 1 - (2 : 𝕜)⁻¹ • N) (1 + c • N + (c ^ 2 / 2) • N ^ 2 - 1) := by
  have hN : Commute N (1 + c • N + (c ^ 2 / 2) • N ^ 2 - 1) :=
    (((Commute.one_right N).add_right ((Commute.refl N).smul_right c)).add_right
      (((Commute.refl N).pow_right 2).smul_right _)).sub_right (Commute.one_right N)
  exact ((Commute.one_left _).smul_left _).sub_left (hN.smul_left _)

/-- An intertwining matrix sends the kernel of each power of `T - 1` into the corresponding
kernel for `F - 1`. It need not be invertible. -/
theorem map_ker_le {𝕜 : Type*} [Field 𝕜] {h T F : Matrix m m 𝕜} (ht : h * T = F * h) (r : ℕ) :
    (LinearMap.ker ((T - 1) ^ r).mulVecLin).map h.mulVecLin ≤
      LinearMap.ker ((F - 1) ^ r).mulVecLin := by
  have hs : SemiconjBy h (T - 1) (F - 1) := by
    change h * (T - 1) = (F - 1) * h
    rw [Matrix.mul_sub, Matrix.sub_mul, ht, Matrix.mul_one, Matrix.one_mul]
  rintro _ ⟨x, hx, rfl⟩
  change (T - 1) ^ r *ᵥ x = 0 at hx
  change (F - 1) ^ r *ᵥ (h *ᵥ x) = 0
  rw [mulVec_mulVec, ← (hs.pow_right r).eq, ← mulVec_mulVec, hx, mulVec_zero]

end RayTurn

/-- Both tests in Link.turn, written in the actual ray and quotient markings.
The factor c can absorb a reversal of the orientation or a nonzero winding.
Only the transport equation in the marked tensor basis is an input. -/
theorem ray_turn {n y : Type} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℚ) (L : Matrix (Fin 2) (Fin 2) ℚ)
    {j k : Fin 2 → ℚ} {a : ℚ}
    (sq : A ^ 2 = 0) (basis : IsUnit (frame j k)) (ha : a ≠ 0)
    (hj : L *ᵥ j = 0) (hk : L *ᵥ k = a • j)
    (g : Matrix y n ℚ) (h T : Matrix (n × Fin 2) (n × Fin 2) ℚ)
    {c : ℚ} (hc : c ≠ 0)
    (ht : h * T = (1 + c • homLog A L + (c ^ 2 / 2) • (homLog A L) ^ 2) * h) :
    let q := g * projection A j k a * h
    q * T = q ∧ ∀ r : ℕ,
      (LinearMap.ker ((T.map (algebraMap ℚ ℂ) - 1) ^ r).mulVecLin).map
          (q.map (algebraMap ℚ ℂ)).mulVecLin ≤
        (LimitWeight.weight (A.map (algebraMap ℚ ℂ)).mulVecLin ((r : ℤ) - 1)).map
          (g.map (algebraMap ℚ ℂ)).mulVecLin := by
  intro q
  have d := columns sq basis ha hj hk
  constructor
  · have hp : projection A j k a * (1 + c • homLog A L + (c ^ 2 / 2) • (homLog A L) ^ 2) =
        projection A j k a := by
      rw [Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
        pow_two (homLog A L), ← Matrix.mul_assoc, d.kill, Matrix.zero_mul, smul_zero, smul_zero,
        Matrix.mul_one, add_zero, add_zero]
    change g * projection A j k a * h * T = g * projection A j k a * h
    rw [Matrix.mul_assoc, ht, ← Matrix.mul_assoc, Matrix.mul_assoc g, hp]
  intro r
  let σ : Matrix (n × Fin 2) (n × Fin 2) ℚ →+* Matrix (n × Fin 2) (n × Fin 2) ℂ :=
    (algebraMap ℚ ℂ).mapMatrix
  have hσ : σ h * σ T =
      σ (1 + c • homLog A L + (c ^ 2 / 2) • (homLog A L) ^ 2) * σ h := by
    rw [← map_mul, ht, map_mul]
  have hN := congrArg σ (RayTurn.log_eq_mul d.cube hc)
  have hR := (RayTurn.commute_factor (homLog A L) c).map σ
  rw [map_mul, map_sub σ _ 1, map_one] at hN
  rw [map_sub σ _ 1, map_one] at hR
  have key := CurveAnchor.turnOfFactor _ _ _ ((g * projection A j k a).map (algebraMap ℚ ℂ))
    (fun i => (LimitWeight.weight (A.map (algebraMap ℚ ℂ)).mulVecLin i).map
      (g.map (algebraMap ℚ ℂ)).mulVecLin)
    (fun i => (map_mw sq basis ha hj hk g i).le) hN hR r
  refine le_trans ?_ key
  rw [show q.map (algebraMap ℚ ℂ) = (g * projection A j k a).map (algebraMap ℚ ℂ) * σ h from
    Matrix.map_mul, mulVecLin_mul, Submodule.map_comp]
  exact Submodule.map_mono (RayTurn.map_ker_le hσ r)

end SectionConjecture.LogBound.PlaneAnchor.LimitColumns
