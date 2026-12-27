import SectionConjecture.LogBound.PlaneAnchor.LimitColumns

/-!
# The rational Hom turn and its coinvariants

Two turns `D` and `V` whose differences from `1` square to zero act on the Hom system by
`D ⊗ (V⁻¹)ᵀ`. This turn is the exponential polynomial `1 + N + N² / 2` of the logarithm `N` of
`LimitColumns.homLog`. Hence its coinvariants are those of `N`, and the projection of
`LimitColumns.projection` computes them, in any marking of the source and any basis of the
quotient. This is step C2.13 of the plan on issue #2721.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.LimitColumns

open Matrix
open scoped Kronecker

namespace HomTurn

/-- A unit whose difference from `1` squares to zero has inverse `1 - (u - 1)`. -/
theorem inv_eq {R : Type*} [Ring R] (u : Rˣ) (h : (u.val - 1) ^ 2 = 0) :
    u.inv = 1 - (u.val - 1) := by
  refine left_inv_eq_right_inv u.inv_val ?_
  calc u.val * (1 - (u.val - 1)) = 1 - (u.val - 1) ^ 2 := by
        simp only [pow_two, mul_sub, sub_mul, mul_one, one_mul]
        abel
    _ = 1 := by rw [h, sub_zero]

/-- The tensor turn is the exponential polynomial of the logarithm on the Hom system. -/
theorem kronecker_eq {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℚ}
    {L : Matrix (Fin 2) (Fin 2) ℚ} (hA : A ^ 2 = 0) (hL : L ^ 2 = 0) :
    (1 + A) ⊗ₖ (1 - L)ᵀ = 1 + homLog A L + (2⁻¹ : ℚ) • homLog A L ^ 2 := by
  have hL' : Lᵀ * Lᵀ = 0 := by rw [← transpose_mul, ← pow_two, hL, transpose_zero]
  have sq : homLog A L ^ 2 = -((2 : ℚ) • (A ⊗ₖ Lᵀ)) := by
    rw [homLog, pow_two, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
    simp only [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    rw [← pow_two A, hA, hL', zero_kronecker, kronecker_zero, two_smul]
    abel
  rw [sq, smul_neg, inv_smul_smul₀ two_ne_zero, homLog, transpose_sub, transpose_one,
    sub_eq_add_neg (1 : Matrix (Fin 2) (Fin 2) ℚ), add_kronecker, kronecker_add, kronecker_add,
    one_kronecker_one, ← neg_one_smul ℚ Lᵀ, kronecker_smul, kronecker_smul,
    neg_one_smul, neg_one_smul]
  abel

/-- For `N ^ 3 = 0` the matrix `N + N ^ 2 / 2` has the same range as `N`. -/
theorem range_eq {m : Type*} [Fintype m] [DecidableEq m] {N : Matrix m m ℚ} (h : N ^ 3 = 0) :
    LinearMap.range (N + (2⁻¹ : ℚ) • N ^ 2).mulVecLin = LinearMap.range N.mulVecLin := by
  have e : N + (2⁻¹ : ℚ) • N ^ 2 = N * (1 + (2⁻¹ : ℚ) • N) := by
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, pow_two]
  have e' : (N + (2⁻¹ : ℚ) • N ^ 2) * (1 - (2⁻¹ : ℚ) • N + (4⁻¹ : ℚ) • N ^ 2) = N := by
    have h4 : (N ^ 2) ^ 2 = 0 := by rw [← pow_mul]; exact pow_eq_zero_of_le (by omega) h
    simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_one, Matrix.mul_smul,
      Matrix.smul_mul, ← pow_succ, ← pow_succ', ← pow_two, Nat.reduceAdd, h, h4]
    module
  apply le_antisymm
  · rw [e, mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
  · conv_lhs => rw [← e', mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _

end HomTurn

/-- Pass from the two actual rational turns to the coinvariants of the Hom
turn. g changes the quotient basis, and h changes the full ray marking. -/
theorem hom_turn {n : Type} [Fintype n] [DecidableEq n]
    (D : GL n ℚ) (V : GL (Fin 2) ℚ)
    (sd : (D.val - 1) ^ 2 = 0) (sv : (V.val - 1) ^ 2 = 0)
    {j k : Fin 2 → ℚ} {a : ℚ} (basis : IsUnit (frame j k)) (ha : a ≠ 0)
    (hj : (V.val - 1) *ᵥ j = 0) (hk : (V.val - 1) *ᵥ k = a • j)
    (g : GL n ℚ) (h : GL (n × Fin 2) ℚ) :
    let N := homLog (D.val - 1) (V.val - 1)
    let T := D.val ⊗ₖ V.invᵀ
    let q := g.val * projection (D.val - 1) j k a * h.val
    T = 1 + N + (2⁻¹ : ℚ) • N ^ 2 ∧
      Function.Surjective q.mulVec ∧
      LinearMap.ker q.mulVecLin =
        LinearMap.range (h.inv * T * h.val - 1).mulVecLin := by
  intro N T q
  have d := columns sd basis ha hj hk
  have hT : T = 1 + N + (2⁻¹ : ℚ) • N ^ 2 := by
    have := HomTurn.kronecker_eq sd sv
    rwa [add_sub_cancel, ← HomTurn.inv_eq V sv] at this
  have hg : Function.Injective g.val.mulVec := mulVec_injective_iff_isUnit.mpr g.isUnit
  have hq (x) : q *ᵥ x = g.val *ᵥ (projection (D.val - 1) j k a *ᵥ (h.val *ᵥ x)) := by
    simp only [q, mulVec_mulVec, Matrix.mul_assoc]
  have hr : LinearMap.range (T - 1).mulVecLin =
      LinearMap.ker (projection (D.val - 1) j k a).mulVecLin := by
    rw [d.ker_eq_range, ← HomTurn.range_eq d.cube, hT, add_assoc, add_sub_cancel_left]
  have hc : h.inv * T * h.val - 1 = h.inv * (T - 1) * h.val := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, h.inv_val]
  refine ⟨hT, ?_, ?_⟩
  · intro y
    obtain ⟨u, rfl⟩ := mulVec_surjective_iff_isUnit.mpr g.isUnit y
    obtain ⟨v, rfl⟩ := d.onto u
    obtain ⟨x, rfl⟩ := mulVec_surjective_iff_isUnit.mpr h.isUnit v
    exact ⟨x, hq x⟩
  · ext x
    have hx : x ∈ LinearMap.ker q.mulVecLin ↔
        h.val *ᵥ x ∈ LinearMap.range (T - 1).mulVecLin := by
      rw [hr, LinearMap.mem_ker, LinearMap.mem_ker, mulVecLin_apply, mulVecLin_apply, hq]
      exact ⟨fun e => hg (e.trans (mulVec_zero _).symm), fun e => by rw [e, mulVec_zero]⟩
    rw [hx, hc]
    constructor
    · rintro ⟨z, hz⟩
      rw [mulVecLin_apply] at hz
      refine ⟨h.inv *ᵥ z, ?_⟩
      rw [mulVecLin_apply, mulVec_mulVec, Matrix.mul_assoc, h.val_inv, Matrix.mul_one,
        ← mulVec_mulVec, hz, mulVec_mulVec, h.inv_val, one_mulVec]
    · rintro ⟨z, rfl⟩
      refine ⟨h.val *ᵥ z, ?_⟩
      rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, mulVec_mulVec, ← Matrix.mul_assoc,
        ← Matrix.mul_assoc, h.val_inv, Matrix.one_mul]

end SectionConjecture.LogBound.PlaneAnchor.LimitColumns
