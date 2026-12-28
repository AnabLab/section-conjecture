import SectionConjecture.LogBound.PeriodFlags.RelativeFlag
import Mathlib.Algebra.MvPolynomial.PDeriv
import OAI.ArithmeticGeometry.OrdinaryLocus.Openness.PolynomialSubstitutionDegree

/-!
# The horizontal equation for translated polynomial coefficients

Differentiate the coefficients in a differential algebra, keeping the
polynomial variables fixed. A translation by `Z` of a constant polynomial
turns this operation into differentiation in the direction `D ∘ Z`.
On ordinary coefficients this is the negative of the connection matrix.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PeriodFlags

noncomputable section

open Matrix MvPolynomial

variable {B : Type} [CommRing B] [Algebra ℚ B] {h d : ℕ}

/-- The coefficientwise derivative agrees with formal differentiation in
the direction `c`. This equation does not require a degree bound. -/
def HorizontalPolynomial (D : Derivation ℚ B B) (c : Fin h → B)
    (F : MvPolynomial (Fin h) B) : Prop :=
  ∀ m, D (F.coeff m) = (∑ j, c j • pderiv j F).coeff m

namespace HorizontalPolynomial

variable {D : Derivation ℚ B B} {c : Fin h → B}
    {F G : MvPolynomial (Fin h) B}

theorem constant {a : B} (ha : D a = 0) : HorizontalPolynomial D c (C a) := by
  intro m
  simp only [coeff_C, pderiv_C, smul_zero, Finset.sum_const_zero]
  split <;> simp [ha]

theorem one : HorizontalPolynomial D c 1 := by
  simpa only [map_one] using constant (c := c) D.map_one_eq_zero

theorem sum {ι : Type} (s : Finset ι) (f : ι → MvPolynomial (Fin h) B)
    (hf : ∀ i ∈ s, HorizontalPolynomial D c (f i)) :
    HorizontalPolynomial D c (∑ i ∈ s, f i) := by
  intro m
  have hs : ∑ j, c j • pderiv j (∑ i ∈ s, f i) =
      ∑ i ∈ s, ∑ j, c j • pderiv j (f i) := by
    simp only [map_sum, Finset.smul_sum]
    exact Finset.sum_comm
  rw [hs, coeff_sum, coeff_sum, map_sum]
  exact Finset.sum_congr rfl fun i hi => hf i hi m

theorem mul (hF : HorizontalPolynomial D c F) (hG : HorizontalPolynomial D c G) :
    HorizontalPolynomial D c (F * G) := by
  intro m
  have hp : ∑ j, c j • pderiv j (F * G) =
      (∑ j, c j • pderiv j F) * G + F * (∑ j, c j • pderiv j G) := by
    simp only [pderiv_mul, smul_add, Finset.sum_add_distrib, Finset.sum_mul,
      Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
  rw [hp, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_mul, coeff_mul, coeff_mul,
    map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hF k.1, hG k.2]
  ring

theorem pow (hF : HorizontalPolynomial D c F) (n : ℕ) :
    HorizontalPolynomial D c (F ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact one
  | succ n ih => rw [pow_succ]; exact ih.mul hF

/-- Substitution into a polynomial whose coefficients are constants
preserves the horizontal equation. -/
theorem of_aeval {ι : Type} {q : ι → MvPolynomial (Fin h) B}
    (hq : ∀ i, HorizontalPolynomial D c (q i))
    {p : MvPolynomial ι B} (hp : ∀ m, D (p.coeff m) = 0) :
    HorizontalPolynomial D c (aeval q p) := by
  classical
  rw [p.as_sum, map_sum]
  refine sum _ _ fun m _ => ?_
  rw [aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.prod]
  refine (constant (hp m)).mul ?_
  suffices ∀ s : Finset ι, HorizontalPolynomial D c (∏ i ∈ s, q i ^ m i) from
    this m.support
  intro s
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact one
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact ((hq i).pow _).mul ih

/-- The translated variable itself satisfies the equation. -/
theorem shifted (D : Derivation ℚ B B) (Z : Fin h → B) (i : Fin h) :
    HorizontalPolynomial D (D ∘ Z) (C (Z i) + X i) := by
  intro m
  have hs : (∑ j, (D ∘ Z) j • pderiv j (C (Z i) + X i : MvPolynomial (Fin h) B)) =
      C (D (Z i)) := by
    rw [Finset.sum_eq_single i]
    · rw [Function.comp_apply, map_add, pderiv_C, zero_add, pderiv_X_self, smul_eq_C_mul,
        mul_one]
    · intro j _ hji
      rw [map_add, pderiv_C, pderiv_X_of_ne (Ne.symm hji), add_zero, smul_zero]
    · simp
  rw [hs, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, map_add, coeff_C, coeff_X, coeff_C]
  split_ifs <;> simp

/-- A constant linear change of the translated variables leaves the
direction of differentiation in the original variables unchanged. -/
theorem translated {ι : Type} (Z : Fin h → B) (M : Matrix ι (Fin h) B)
    (hM : ∀ i j, D (M i j) = 0) {p : MvPolynomial ι B}
    (hp : ∀ m, D (p.coeff m) = 0) :
    HorizontalPolynomial D (D ∘ Z)
      (aeval (fun i => ∑ j, M i j • (C (Z j) + X j)) p) := by
  refine of_aeval (fun i => ?_) hp
  refine sum _ _ fun j _ => ?_
  rw [smul_eq_C_mul]
  exact (constant (hM i j)).mul (shifted D Z j)

section Coefficients

variable {K : Type} [Field K] (σ : K →+* B)

omit [Algebra ℚ B] in
/-- The matrix of one partial derivative reads the next coefficient.
If the next exponent is outside the simplex, the coefficient is zero. -/
theorem diffMat_mulVec_coeff (hdeg : F.totalDegree ≤ d) (j : Fin h) (μ : Request h d) :
    (((diffMat (Request.exp (h := h) (d := d)) j : Matrix _ _ K).map σ) *ᵥ
      (fun ν => F.coeff (Finsupp.equivFunOnFinite.symm ν.exp))) μ =
      (pderiv j F).coeff (Finsupp.equivFunOnFinite.symm μ.exp) := by
  let a := Finsupp.equivFunOnFinite.symm μ.exp + Finsupp.single j 1
  have he : μ.exp + Pi.single j 1 = (a : Fin h → ℕ) := by
    funext i
    simp [a, Pi.single_apply, Finsupp.single_apply, eq_comm]
  rw [coeff_pderiv]
  change (∑ ν : Request h d, σ (if ν.exp = μ.exp + Pi.single j 1 then
      ((μ.exp j + 1 : ℕ) : K) else 0) * F.coeff (Finsupp.equivFunOnFinite.symm ν.exp)) =
    F.coeff a * ((μ.exp j : B) + 1)
  rw [he]
  by_cases ha : ∑ i, a i ≤ d
  · let ν : Request h d := ⟨a, ha⟩
    rw [Finset.sum_eq_single ν]
    · have hn : Finsupp.equivFunOnFinite.symm ν.exp = a :=
        Finsupp.equivFunOnFinite_symm_coe a
      rw [ite_eq_left (show ν.exp = (a : Fin h → ℕ) from rfl), hn, map_natCast,
        Nat.cast_add, Nat.cast_one, mul_comm]
    · intro β _ hβ
      have hn : β.exp ≠ (a : Fin h → ℕ) := fun e => hβ (Request.ext fun i => congrFun e i)
      rw [ite_eq_right hn, map_zero, zero_mul]
    · simp
  · have hz : F.coeff a = 0 := by
      apply coeff_eq_zero_of_totalDegree_lt
      change F.totalDegree < a.sum (fun _ n => n)
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
      exact hdeg.trans_lt (Nat.lt_of_not_ge ha)
    rw [hz, zero_mul]
    refine Finset.sum_eq_zero fun ν _ => ?_
    have hn : ν.exp ≠ (a : Fin h → ℕ) := by
      intro e
      have hν := ν.bound
      rw [e] at hν
      exact ha hν
    rw [ite_eq_right hn, map_zero, zero_mul]

/-- The symbolic differential equation on a bounded polynomial is the
horizontal equation in ordinary monomial coordinates. -/
theorem coefficients (hF : HorizontalPolynomial D c F) (hdeg : F.totalDegree ≤ d) :
    D ∘ (fun μ : Request h d => F.coeff (Finsupp.equivFunOnFinite.symm μ.exp)) =
      (∑ j, c j • (diffMat (Request.exp (h := h) (d := d)) j : Matrix _ _ K).map σ) *ᵥ
        (fun μ => F.coeff (Finsupp.equivFunOnFinite.symm μ.exp)) := by
  funext μ
  rw [Function.comp_apply, hF _, coeff_sum, Matrix.sum_mulVec, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.smul_mulVec, Pi.smul_apply, coeff_smul, diffMat_mulVec_coeff σ hdeg j μ]

end Coefficients

omit [Algebra ℚ B] in
open OAI.ArithmeticGeometry.OrdinaryLocus.Openness.PolynomialSubstitutionDegree.Construction in
/-- The same degree bound works after the affine change of variables. -/
theorem translated_degree {ι : Type} (Z : Fin h → B) (M : Matrix ι (Fin h) B)
    (p : MvPolynomial ι B) :
    (aeval (fun i => ∑ j, M i j • (C (Z j) + X j)) p).totalDegree ≤ p.totalDegree := by
  have hx (j : Fin h) : (X j : MvPolynomial (Fin h) B).totalDegree ≤ 1 := by
    cases subsingleton_or_nontrivial B with
    | inl hB =>
      rw [Subsingleton.elim (X j : MvPolynomial (Fin h) B) 0, totalDegree_zero]
      exact Nat.zero_le _
    | inr hB => exact (totalDegree_X j).le
  have hq (i : ι) :
      (∑ j, M i j • (C (Z j) + X j) : MvPolynomial (Fin h) B).totalDegree ≤ 1 := by
    refine totalDegree_finsetSum_le fun j _ => (totalDegree_smul_le _ _).trans ?_
    exact (totalDegree_add _ _).trans (max_le (by simp) (hx j))
  simpa only [mul_one] using totalDegree_aeval_le _ 1 hq p

end HorizontalPolynomial

end
end SectionConjecture.LogBound.PeriodFlags
