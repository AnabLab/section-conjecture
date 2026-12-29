import OAI.AlgebraicGeometry.ZilberPink.Coefficients.BinarySym

/-!
# The last divided-power coordinate at the scalar cusp

Fxstart 10–31 and [S] 8340–8385. Compute the top quotient before
passing to integral or finite labels.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.CuspRoute

open OAI.NumberTheory.Transcendence Modularity.Pat Matrix
open scoped Matrix

/-- Pairing with the last coordinate covector reads off the last coordinate. -/
private lemma eval_last {K : Type} [Field K] (m : ℕ) (c : DP.Col m K) :
    DP.eval ![0, 1] c = c (Fin.last m) := by
  rw [DP.eval_apply, dotProduct, Fintype.sum_eq_single (fun _ => 1)]
  · have : DP.count (m := m) (fun _ => 1) = Fin.last m := by
      apply Fin.ext; simp [DP.count]
    simp [MatrixApprox.piKVec_apply, DP.into, this]
  · intro b hb
    obtain ⟨a, ha⟩ : ∃ a, b a ≠ 1 := by
      by_contra h; push Not at h; exact hb (funext h)
    have h0 : b a = 0 := by omega
    rw [MatrixApprox.piKVec_apply, Finset.prod_eq_zero (Finset.mem_univ a) (by simp [h0]),
      zero_mul]

/-- In the normal basis the difference vanishes on and below the diagonal. -/
private lemma N_lower {K : Type} [Field K] (m : ℕ) {j k : Fin (m + 1)} (hk : k ≤ j) :
    (DP.mat m (!![1,1;0,1] : DP.Mat K) - 1) j k = 0 := by
  rw [Matrix.sub_apply, DP.mat_upper (by simp) hk, one_apply]
  simp [eq_comm]

/-- Its first superdiagonal entries are `m - k`, from `(1 + X) ^ (m - k) * X ^ k`. -/
private lemma N_super {K : Type} [Field K] (m k : ℕ) (hk : k < m) :
    (DP.mat m (!![1,1;0,1] : DP.Mat K) - 1) ⟨k, by omega⟩ ⟨k + 1, by omega⟩ = (m - k : ℕ) := by
  have hne : (⟨k, by omega⟩ : Fin (m + 1)) ≠ ⟨k + 1, by omega⟩ := by simp [Fin.ext_iff]
  rw [Matrix.sub_apply, one_apply_ne hne]
  simp only [DP.mat, of_apply, DP.pure]
  simp only [Fin.isValue, cons_val', cons_val_zero, cons_val_fin_one, cons_val_one,
    Polynomial.C_1, one_mul, Polynomial.C_0, zero_add, sub_zero]
  rw [show k + 1 = 1 + k by omega, Polynomial.coeff_mul_X_pow,
    Polynomial.coeff_one_add_X_pow, Nat.choose_one_right]

/-- Columns of the normal-form difference span the hyperplane of last coordinate zero. -/
private lemma N_range {K : Type} [Field K] [CharZero K] (m : ℕ) :
    ∀ k ≤ m, ∀ x : DP.Col m K, (∀ j : Fin (m + 1), k ≤ j.val → x j = 0) →
      ∃ y, (DP.mat m (!![1,1;0,1] : DP.Mat K) - 1) *ᵥ y = x := by
  intro k
  induction k with
  | zero =>
    intro _ x hx
    exact ⟨0, by rw [mulVec_zero]; exact (funext fun j => hx j (Nat.zero_le _)).symm⟩
  | succ k ih =>
    intro hk x hx
    have hmk : ((m - k : ℕ) : K) ≠ 0 := by exact_mod_cast (show m - k ≠ 0 by omega)
    set c : K := x ⟨k, by omega⟩ / ((m - k : ℕ) : K)
    let e : DP.Col m K := Pi.single ⟨k + 1, by omega⟩ 1
    obtain ⟨y, hy⟩ := ih (by omega)
        (x - c • (DP.mat m (!![1,1;0,1] : DP.Mat K) - 1) *ᵥ e) (by
      intro j hj
      have hNe : ((DP.mat m (!![1,1;0,1] : DP.Mat K) - 1) *ᵥ e) j =
          (DP.mat m (!![1,1;0,1] : DP.Mat K) - 1) j ⟨k + 1, by omega⟩ := by
        simp [e, mulVec_single]
      rw [Pi.sub_apply, Pi.smul_apply, hNe, smul_eq_mul]
      rcases hj.eq_or_lt with h | h
      · have hj' : j = ⟨k, by omega⟩ := Fin.ext h.symm
        rw [hj', N_super m k (by omega), div_mul_cancel₀ _ hmk, sub_self]
      · rw [hx j h, N_lower m (show (⟨k + 1, by omega⟩ : Fin (m + 1)) ≤ j from
          Fin.mk_le_of_le_val h), mul_zero, sub_zero])
    exact ⟨y + c • e, by rw [mulVec_add, mulVec_smul, hy, sub_add_cancel]⟩

/-- Its image lies in the hyperplane of last coordinate zero. -/
private lemma N_last {K : Type} [Field K] (m : ℕ) (y : DP.Col m K) :
    ((DP.mat m (!![1,1;0,1] : DP.Mat K) - 1) *ᵥ y) (Fin.last m) = 0 := by
  simp only [mulVec, dotProduct]
  exact Finset.sum_eq_zero fun k _ => by rw [N_lower m (Fin.le_last k), zero_mul]

/-- A nontrivial transvection has one-dimensional coinvariants in
each symmetric power. The covector is given in the original basis.
The image statement is over a characteristic-zero field. -/
theorem tate_coinvariants {K : Type} [Field K] [CharZero K]
    (m : ℕ) (U : DP.Mat K) (g : GL (Fin 2) K)
    (normal : U * g.val = g.val * !![1,1;0,1])
    (q : Fin 2 → K) (last : q ᵥ* g.val = ![0,1]) (x : DP.Col m K) :
    DP.eval q x = 0 ↔ ∃ y : DP.Col m K, (DP.mat m U - 1) *ᵥ y = x := by
  set G := DP.mat m g.val
  set H := DP.mat m (g⁻¹ : GL (Fin 2) K).val
  set N := DP.mat m (!![1,1;0,1] : DP.Mat K) - 1
  have hGH : G * H = 1 := by
    rw [← DP.mat_mul, Units.mul_inv, DP.mat_one]
  have hHG : H * G = 1 := by
    rw [← DP.mat_mul, Units.inv_mul, DP.mat_one]
  have hcomm : (DP.mat m U - 1) * G = G * N := by
    rw [sub_mul, mul_sub, ← DP.mat_mul, normal, DP.mat_mul, one_mul, mul_one]
  have hx : x = G *ᵥ (H *ᵥ x) := by rw [mulVec_mulVec, hGH, one_mulVec]
  have heval : DP.eval q x = (H *ᵥ x) (Fin.last m) := by
    rw [hx, DP.eval_mat, last, eval_last, ← hx]
  rw [heval]
  constructor
  · intro h0
    obtain ⟨y, hy⟩ := N_range m m le_rfl (H *ᵥ x) fun j hj => by
      rwa [show j = Fin.last m from Fin.ext (le_antisymm (Nat.lt_succ_iff.mp j.isLt) hj)]
    refine ⟨G *ᵥ y, ?_⟩
    rw [mulVec_mulVec, hcomm, ← mulVec_mulVec, hy, ← hx]
  · rintro ⟨y, rfl⟩
    have : H *ᵥ ((DP.mat m U - 1) *ᵥ y) = N *ᵥ (H *ᵥ y) := by
      rw [mulVec_mulVec, mulVec_mulVec]
      congr 1
      calc H * (DP.mat m U - 1) = H * (DP.mat m U - 1) * (G * H) := by rw [hGH, mul_one]
        _ = H * ((DP.mat m U - 1) * G) * H := by simp only [mul_assoc]
        _ = N * H := by rw [hcomm, ← mul_assoc, hHG, one_mul]
    rw [this]
    exact N_last m _

end SectionConjecture.LogBound.SeedEstimates.CuspRoute
