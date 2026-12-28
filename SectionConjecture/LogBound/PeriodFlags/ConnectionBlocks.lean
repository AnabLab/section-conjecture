import SectionConjecture.LogBound.PeriodFlags.RelativeFlag

/-!
# Horizontal sections in the two polynomial blocks

Read the connection after embedding the coefficients and the section
into a common differential algebra. Only the logarithmic velocities
have to be compared there. The matrices of polynomial differentiation
have integer entries in both frames.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PeriodFlags

open Matrix

variable {K B A : Type} [Field K] [CharZero K] [CommRing B] [Algebra ℚ B]
    [CommRing A] [Algebra ℚ A] {h d R : ℕ}
    (S : FlagData K h) (σ : K →+* B) (ι : A →+* B)
    (δ : Derivation ℚ A A) (Δ : Derivation ℚ B B)

omit [CharZero K] in
private theorem lift_block {m : ℕ}
    (compat : ∀ x, Δ (ι x) = ι (δ x))
    (p : Fin h → K) (q : Fin h → A) (velocity : ∀ l, ι (q l) = σ (p l))
    (x : Request h m → A)
    (dx : δ ∘ x = (∑ l, q l •
      (diffMat (K := ℚ) (Request.exp (d := m)) l).map (algebraMap ℚ A)) *ᵥ x)
    (u : Request h m) :
    Δ (ι (x u)) +
      (((-∑ l, p l • diffMat (Request.exp (d := m)) l).map σ) *ᵥ (ι ∘ x)) u = 0 := by
  have mat : (-∑ l, p l • diffMat (Request.exp (d := m)) l).map σ =
      -(∑ l, q l • (diffMat (K := ℚ) (Request.exp (d := m)) l).map (algebraMap ℚ A)).map ι := by
    ext a b
    simp only [Matrix.map_apply, Matrix.neg_apply, map_neg, Matrix.sum_apply, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [Matrix.smul_apply, smul_eq_mul, map_mul, velocity, Matrix.map_apply,
      diffMat, Matrix.of_apply]
    split <;> simp
  rw [compat, show δ (x u) = _ from congrFun dx u, RingHom.map_mulVec, mat,
    Matrix.neg_mulVec, Pi.neg_apply, add_neg_cancel]

/-- The bottom block acts on a single copy at a time. The velocity
on the Lie and on the torus variables may be completely different. -/
theorem horizontal_blocks (j : Fin h)
    (compat : ∀ x, Δ (ι x) = ι (δ x))
    (p q : Fin h → A)
    (hp : ∀ l, ι (p l) = σ (S.dlog (S.δ j) l))
    (hq : ∀ l, ι (q l) = σ (S.δ j (S.y l) / S.y l))
    (f : Ix h d R → A)
    (lie : δ ∘ (fun μ => f (.inl μ)) = (∑ l, p l •
      (diffMat (K := ℚ) (Request.exp (d := d)) l).map (algebraMap ℚ A)) *ᵥ
        (fun μ => f (.inl μ)))
    (torus : ∀ μ, δ ∘ (fun ν => f (.inr (μ, ν))) = (∑ l, q l •
      (diffMat (K := ℚ) (Request.exp (d := R - 1)) l).map (algebraMap ℚ A)) *ᵥ
        (fun ν => f (.inr (μ, ν)))) :
    Δ ∘ (ι ∘ f) + (conn S d R (S.δ j)).map σ *ᵥ (ι ∘ f) = 0 := by
  funext i
  rcases i with μ | ⟨μ, ν⟩
  · have eq := lift_block σ ι δ Δ compat _ p hp (fun μ => f (.inl μ)) lie μ
    simpa only [Pi.add_apply, Function.comp_apply, conn, connV, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, Matrix.map_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
      Matrix.zero_apply, map_zero, zero_mul, Finset.sum_const_zero, add_zero, Pi.zero_apply] using eq
  · have eq := lift_block σ ι δ Δ compat _ q hq (fun ν => f (.inr (μ, ν))) (torus μ) ν
    simp only [Pi.add_apply, Function.comp_apply, conn, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, Matrix.map_apply, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
      Matrix.zero_apply, map_zero, zero_mul, Finset.sum_const_zero, zero_add, Pi.zero_apply,
      Fintype.sum_prod_type, Matrix.of_apply]
    rw [Finset.sum_eq_single μ]
    · simpa only [ite_true, connD, Matrix.mulVec, dotProduct, Matrix.map_apply,
        Function.comp_apply] using eq
    · intro k _ hk
      simp [Ne.symm hk]
    · simp

end SectionConjecture.LogBound.PeriodFlags
