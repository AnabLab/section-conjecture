import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# The two coprime factors of the divided norm equation

In the special fibre write the factors as `J P₁` and `J U₁`, with J the
product of the two exceptional linear factors. The difference `U₁ - P₁`
is a multiple of the polynomial D of the remaining nodes. The quotient B
is coprime to the original first factor, including at the two exceptional
nodes where both original factors vanish.
-/

namespace SectionConjecture.Phase2.OuterNorm

open Polynomial

variable {k : Type*} [Field k] {a b : k} {d q : ℕ} {P₁ U₁ H₁ D B : k[X]}

/-- The special-fibre data before choosing the two affine corrections. -/
structure DividedSolution (a b : k) (q d : ℕ) (D P₁ U₁ H₁ B : k[X]) : Prop where
  glue : U₁ = P₁ + D * B
  coprime : IsCoprime P₁ U₁
  norm : P₁ * U₁ = ((X - C a) * (X - C b)) ^ (q - 2) * H₁ ^ q
  left : U₁.eval a ≠ 0
  right : P₁.eval b ≠ 0
  degP : P₁.natDegree = q - 2 + q * d
  degU : U₁.natDegree = q - 2 + q * d
  degH : H₁.natDegree = 2 * d
  degB : B.natDegree ≤ (q - 2 + q * d) - d
  sum : ∀ x, x = a ∨ x = b → (P₁ + U₁).eval x ≠ 0
  unit : ∀ x, x = a ∨ x = b → B.eval x ≠ 0
  coprime_full : IsCoprime ((X - C a) * (X - C b) * P₁) B

private theorem linear_coprime {x : k} {P : k[X]} (h : P.eval x ≠ 0) :
    IsCoprime (X - C x) P :=
  (irreducible_X_sub_C x).coprime_iff_not_dvd.mpr fun hd ↦ h (dvd_iff_isRoot.mp hd)

/-- Cancelling the common linear factors in the gluing equation does
not lose control of the quotient at the two nodes. -/
private theorem quotient_properties (h : U₁ = P₁ + D * B) (hcop : IsCoprime P₁ U₁)
    (hpa : P₁.eval a = 0) (hpb : P₁.eval b ≠ 0)
    (hua : U₁.eval a ≠ 0) (hub : U₁.eval b = 0) :
    (∀ x, x = a ∨ x = b → B.eval x ≠ 0) ∧ IsCoprime ((X - C a) * (X - C b) * P₁) B := by
  have ha : B.eval a ≠ 0 := by
    intro hz
    apply hua
    rw [h, eval_add, eval_mul, hpa, hz, mul_zero, add_zero]
  have hb : B.eval b ≠ 0 := by
    intro hz
    apply hpb
    rwa [h, eval_add, eval_mul, hz, mul_zero, add_zero] at hub
  have hp : IsCoprime P₁ (1 * P₁ + D * B) := by rwa [one_mul, ← h]
  refine ⟨fun x hx ↦ ?_, ((linear_coprime ha).mul_left (linear_coprime hb)).mul_left
    hp.of_mul_add_right_right.of_mul_right_right⟩
  rcases hx with rfl | rfl
  · exact ha
  · exact hb

/-- The factorization with the two opposite multiplicities gives a
solution of all the equations except for the affine corrections. -/
theorem dividedSolution_of_factors (hab : a ≠ b) (hq : 2 < q)
    (hD : D.Monic) (hd : D.natDegree = d) {Q R : k[X]}
    (hQ : Q.natDegree = d) (hR : R.natDegree = d)
    (hQa : Q.eval a ≠ 0) (hQb : Q.eval b ≠ 0) (hRa : R.eval a ≠ 0) (hRb : R.eval b ≠ 0)
    (hcop : IsCoprime Q R)
    (h : D ∣ (X - C b) ^ (q - 2) * R ^ q - (X - C a) ^ (q - 2) * Q ^ q) :
    ∃ P₁ U₁ H₁ B : k[X], DividedSolution a b q d D P₁ U₁ H₁ B := by
  let P := (X - C a) ^ (q - 2) * Q ^ q
  let U := (X - C b) ^ (q - 2) * R ^ q
  obtain ⟨B, hB⟩ := (show D ∣ U - P from h)
  have hu : U = P + D * B := by rw [← hB, add_comm, sub_add_cancel]
  have hq' := (Nat.sub_pos_of_lt hq).ne'
  have hpa : P.eval a = 0 := by simp [P, zero_pow hq']
  have hub : U.eval b = 0 := by simp [U, zero_pow hq']
  have hpb : P.eval b ≠ 0 := by simp [P, sub_ne_zero.mpr hab.symm, hQb]
  have hua : U.eval a ≠ 0 := by simp [U, sub_ne_zero.mpr hab, hRa]
  have hlin : IsCoprime (X - C a) (X - C b) :=
    linear_coprime (by simpa using sub_ne_zero.mpr hab)
  have hc : IsCoprime P U :=
    (hlin.pow.mul_right (linear_coprime hRa).pow).mul_left
      ((linear_coprime hQb).symm.pow.mul_right hcop.pow)
  have hq0 : Q ≠ 0 := fun h ↦ hQa (by rw [h, eval_zero])
  have hr0 : R ≠ 0 := fun h ↦ hRb (by rw [h, eval_zero])
  have hpd : P.natDegree = q - 2 + q * d := by
    unfold P
    rw [natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero a))
      (pow_ne_zero _ hq0), natDegree_pow, natDegree_pow, natDegree_X_sub_C, mul_one, hQ]
  have hud : U.natDegree = q - 2 + q * d := by
    unfold U
    rw [natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero b))
      (pow_ne_zero _ hr0), natDegree_pow, natDegree_pow, natDegree_X_sub_C, mul_one, hR]
  obtain ⟨hunit, hfull⟩ := quotient_properties hu hc hpa hpb hua hub
  refine ⟨P, U, Q * R, B, hu, hc, ?_, hua, hpb, hpd, hud, ?_, ?_, ?_, hunit, hfull⟩
  · unfold P U
    rw [mul_pow, mul_pow, mul_mul_mul_comm]
  · rw [natDegree_mul hq0 hr0, hQ, hR, two_mul]
  · have hb0 : B ≠ 0 := fun h ↦ hunit a (.inl rfl) (by rw [h, eval_zero])
    have hh := natDegree_sub_le U P
    rw [hB, natDegree_mul hD.ne_zero hb0, hd, hud, hpd, max_self] at hh
    omega
  · intro x hx
    rcases hx with rfl | rfl
    · rwa [eval_add, hpa, zero_add]
    · rwa [eval_add, hub, add_zero]

end SectionConjecture.Phase2.OuterNorm
