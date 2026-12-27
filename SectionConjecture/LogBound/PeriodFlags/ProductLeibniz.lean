import SectionConjecture.LogBound.PeriodFlags.JetOrdinary
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Polarizations.HodgeOperators
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.SystemMaps

/-!
# The signed product rule in the jet coordinates

Trperiod 1035–1157, step 7 of the ordinary diagram (#2721). Multiplication
`productMatrix` from `Sym^m ⊗ (path, variables)` to `Sym^(m+1)` intertwines the
connection `D m ⊗ 1 + 1 ⊗ boundaryConnection v` with `D (m+1)`, where `D r` is
minus differentiation in direction `v` on monomial coefficients. This is the
algebraic step of `JetConnection`.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PeriodFlags
noncomputable section
open OAI.NumberTheory.Transcendence MatrixApprox
open Matrix Function
open scoped Kronecker

namespace ProductLeibniz

variable {K : Type} [Field K] [CharZero K] {h : ℕ}

omit [CharZero K] in
/-- Summing over requests against the indicator of a fixed exponent vector. -/
theorem sum_ite_exp_eq {r : ℕ} (g : Fin h → ℕ) (f : Request h r → K) :
    ∑ β : Request h r, (if β.exp = g then f β else 0) =
      if hg : ∑ j, g j ≤ r then f ⟨g, hg⟩ else 0 := by
  split_ifs with hg
  · rw [Finset.sum_eq_single ⟨g, hg⟩]
    · simp
    · intro β _ hβ
      exact ite_eq_right_iff.2 fun he => (hβ (Request.ext fun i => congrFun he i)).elim
    · simp
  · refine Finset.sum_eq_zero fun β _ => ite_eq_right_iff.2 ?_
    rintro rfl
    exact (hg β.bound).elim

/-- Adding a unit vector raises the total degree by one. -/
theorem sum_add_single (b : Fin h → ℕ) (j : Fin h) :
    ∑ k, (b + Pi.single j (1 : ℕ) : Fin h → ℕ) k = ∑ k, b k + 1 := by
  simp [Finset.sum_add_distrib]

/-- `a = b + eⱼ` exactly when `aⱼ` is positive and `b = a - eⱼ`. -/
theorem eq_add_single_iff (a b : Fin h → ℕ) (j : Fin h) :
    a = b + Pi.single j 1 ↔ 0 < a j ∧ b = a - Pi.single j 1 := by
  constructor
  · rintro rfl
    refine ⟨by simp, ?_⟩
    funext k
    simp
  · rintro ⟨hj, rfl⟩
    funext k
    by_cases hk : k = j
    · subst hk; simp; omega
    · simp [hk]

/-- Lowering a positive exponent keeps the degree bound one step down. -/
theorem sub_single_bound {r : ℕ} (a : Fin h → ℕ) (ha : ∑ k, a k ≤ r + 1) (j : Fin h)
    (hj : 0 < a j) : ∑ k, (a - Pi.single j (1 : ℕ) : Fin h → ℕ) k ≤ r := by
  have := sum_add_single (a - Pi.single j 1) j
  rw [← (eq_add_single_iff a _ j).2 ⟨hj, rfl⟩] at this
  omega

omit [CharZero K] in
/-- Summing over requests `α` against the indicator of `a = α + eⱼ`. -/
theorem sum_ite_exp_add_single {r : ℕ} (a : Fin h → ℕ) (ha : ∑ k, a k ≤ r + 1) (j : Fin h)
    (f : Request h r → K) :
    ∑ α : Request h r, (if a = α.exp + Pi.single j 1 then f α else 0) =
      if hj : 0 < a j then f ⟨a - Pi.single j 1, sub_single_bound a ha j hj⟩ else 0 := by
  split_ifs with hj
  · simp_rw [eq_add_single_iff a _ j, hj, true_and]
    rw [sum_ite_exp_eq]
    split_ifs with hb
    · rfl
    · exact (hb (sub_single_bound a ha j hj)).elim
  · refine Finset.sum_eq_zero fun α _ => ite_eq_right_iff.2 fun he => ?_
    exact (hj ((eq_add_single_iff a _ j).1 he).1).elim

/-- The path column of the product matrix is minus the identity. -/
theorem productMatrix_map_inl (m : ℕ) (ν : Request h (m+1)) (μ : Request h m) (u : Unit) :
    (productMatrix h m).map (algebraMap ℚ K) ν (μ, Sum.inl u) =
      if ν.exp = μ.exp then -1 else 0 := by
  simp [productMatrix, apply_ite]

/-- The column of the variable `j` raises the exponent of `j`. -/
theorem productMatrix_map_inr (m : ℕ) (ν : Request h (m+1)) (μ : Request h m) (j : Fin h) :
    (productMatrix h m).map (algebraMap ℚ K) ν (μ, Sum.inr j) =
      if ν.exp = μ.exp + Pi.single j 1 then 1 else 0 := by
  simp [productMatrix, apply_ite]


omit [CharZero K] in
/-- `sum_ite_exp_eq` when the degree bound holds. -/
theorem sum_ite_exp_eq_of {r : ℕ} (g : Fin h → ℕ) (hg : ∑ j, g j ≤ r) (f : Request h r → K) :
    ∑ β : Request h r, (if β.exp = g then f β else 0) = f ⟨g, hg⟩ := by
  rw [sum_ite_exp_eq]
  split_ifs
  · rfl

/-- Entries of `diffMat` on request columns. -/
theorem diffMat_apply {r : ℕ} (i : Fin h) (α β : Request h r) :
    (diffMat (Request.exp (h := h) (d := r)) i : Matrix _ _ K) α β =
      if β.exp = α.exp + Pi.single i 1 then ((α.exp i + 1 : ℕ) : K) else 0 := rfl

/-- The coefficient identity behind a variable column, one direction at a time. -/
theorem coeff_inr (a b : Fin h → ℕ) (i j : Fin h) :
    (if b + Pi.single j 1 = a + Pi.single i 1 then (a i : K) + 1 else 0) =
      (if a = b then (Pi.single i (1 : K) : Fin h → K) j else 0) +
        (if 0 < a j then
          (if b = a - Pi.single j 1 + Pi.single i 1 then
            (((a - Pi.single j (1 : ℕ) : Fin h → ℕ) i : ℕ) : K) + 1
            else 0) else 0) := by
  by_cases hij : i = j
  · subst hij
    have hc : b + Pi.single i 1 = a + Pi.single i 1 ↔ b = a := add_left_inj _
    simp only [hc, Pi.single_eq_same]
    by_cases ha : 0 < a i
    · have hs : a - Pi.single i 1 + Pi.single i 1 = a :=
        ((eq_add_single_iff a _ i).2 ⟨ha, rfl⟩).symm
      obtain ⟨k, hk⟩ : ∃ k, a i = k + 1 := ⟨a i - 1, by omega⟩
      simp only [hs, Pi.sub_apply, Pi.single_eq_same, hk, Nat.add_sub_cancel]
      by_cases hb : b = a
      · subst hb; simp; ring
      · simp [hb, Ne.symm hb]
    · have ha0 : a i = 0 := by omega
      by_cases hb : b = a
      · subst hb; simp [ha0]
      · simp [hb, Ne.symm hb, ha]
  · have hij' : @Pi.single (Fin h) (fun _ => K) _ _ i 1 j = 0 := by
      simp [Ne.symm hij]
    have hai : (a - Pi.single j (1 : ℕ) : Fin h → ℕ) i = a i := by simp [Pi.single_eq_of_ne hij]
    have hc : b + Pi.single j 1 = a + Pi.single i 1 ↔
        0 < a j ∧ b = a - Pi.single j 1 + Pi.single i 1 := by
      constructor
      · intro H
        have Hj := congrFun H j
        simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hij)] at Hj
        refine ⟨by omega, funext fun k => ?_⟩
        have Hk := congrFun H k
        by_cases hki : k = i
        · subst hki
          simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij] at Hk ⊢
          omega
        · by_cases hkj : k = j
          · subst hkj
            simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same,
              Pi.single_eq_of_ne hki] at Hk ⊢
            omega
          · simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_of_ne hki,
              Pi.single_eq_of_ne hkj] at Hk ⊢
            omega
      · rintro ⟨hj, rfl⟩
        funext k
        by_cases hki : k = i
        · subst hki
          simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij]
          omega
        · by_cases hkj : k = j
          · subst hkj
            simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne hki]
            omega
          · simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_of_ne hki,
              Pi.single_eq_of_ne hkj]
            omega
    rw [hij', hai]
    by_cases hj : 0 < a j
    · simp only [hc, hj, true_and, ite_true, ite_self, zero_add]
    · simp only [hc, hj, false_and, ite_false, ite_self, add_zero]

/-- The product rule for differentiation in the single direction `i`. -/
theorem productMatrix_leibniz_single (m : ℕ) (i : Fin h) :
    (diffMat (Request.exp (h := h) (d := m+1)) i : Matrix _ _ K) *
        (productMatrix h m).map (algebraMap ℚ K) =
      (productMatrix h m).map (algebraMap ℚ K) *
        ((diffMat (Request.exp (h := h) (d := m)) i : Matrix _ _ K) ⊗ₖ
            (1 : Matrix (Unit ⊕ Fin h) (Unit ⊕ Fin h) K) -
          (1 : Matrix (Request h m) (Request h m) K) ⊗ₖ
            boundaryConnection (Pi.single i (1 : K))) := by
  ext ν ⟨μ, c⟩
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  rcases c with ⟨⟨⟩⟩ | j
  · simp only [Matrix.sub_apply, Matrix.kronecker_apply, Fintype.sum_sum_type, Finset.univ_unique,
      Finset.sum_singleton, Matrix.one_apply, diffMat_apply, productMatrix_map_inl,
      productMatrix_map_inr, mul_ite, ite_mul,
      neg_mul, mul_one, one_mul, mul_zero, zero_mul]
    simp [boundaryConnection]
    rw [sum_ite_exp_eq_of _ (μ.bound.trans (Nat.le_succ m))]
    simp only [@eq_comm _ ν.exp]
    rw [sum_ite_exp_eq]
    by_cases hν : ∑ j, ν.exp j ≤ m
    · simp only [hν, ↓reduceDIte]
      split_ifs <;> ring
    · simp only [hν, ↓reduceDIte]
      split_ifs with he
      · have := sum_add_single ν.exp i
        rw [← he] at this
        have := μ.bound
        omega
      · rfl
  · simp only [Matrix.sub_apply, Matrix.kronecker_apply, Fintype.sum_sum_type, Finset.univ_unique,
      Finset.sum_singleton, Matrix.one_apply, diffMat_apply, productMatrix_map_inl,
      productMatrix_map_inr, mul_ite, ite_mul,
      neg_mul, mul_one, one_mul, mul_zero, zero_mul]
    simp [boundaryConnection]
    rw [sum_ite_exp_eq_of _ (by rw [sum_add_single]; exact Nat.succ_le_succ μ.bound),
      Finset.sum_add_distrib]
    have h1 : (∑ x : Request h m, if ν.exp = x.exp then
        (if x = μ then (Pi.single i (1 : K) : Fin h → K) j else 0) else 0) =
        if ν.exp = μ.exp then (Pi.single i (1 : K) : Fin h → K) j else 0 := by
      rw [Finset.sum_eq_single μ]
      · simp
      · intro b _ hb
        simp [hb]
      · simp
    have h2 : (∑ x : Request h m, ∑ k, if ν.exp = x.exp + Pi.single k 1 then
        (if k = j then (if μ.exp = x.exp + Pi.single i 1 then ((x.exp i : ℕ) : K) + 1 else 0)
          else 0) else 0) =
        ∑ x : Request h m, if ν.exp = x.exp + Pi.single j 1 then
          (if μ.exp = x.exp + Pi.single i 1 then ((x.exp i : ℕ) : K) + 1 else 0) else 0 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hb
        simp [hb]
      · simp
    rw [h1, h2, sum_ite_exp_add_single _ ν.bound]
    simp only [dite_eq_ite]
    exact coeff_inr ν.exp μ.exp i j

omit [CharZero K] in
/-- `boundaryConnection` is linear in the direction. -/
theorem boundaryConnection_eq_sum (v : Fin h → K) :
    boundaryConnection v = ∑ i, v i • boundaryConnection (Pi.single i (1 : K)) := by
  ext a b
  rcases a with _ | _ <;> rcases b with _ | k <;>
    simp [boundaryConnection, Matrix.sum_apply, Pi.single_apply]

end ProductLeibniz

/-- Signed multiplication intertwines the connection on the tensor
product with the derivation on the next polynomial space. -/
theorem productMatrix_leibniz {K : Type} [Field K] [CharZero K] {h : ℕ}
    (m : ℕ) (v : Fin h → K) :
    let D := fun r : ℕ => -∑ i, v i • (diffMat (Request.exp (h := h) (d := r)) i :
      Matrix (Request h r) (Request h r) K)
    let M := (productMatrix h m).map (algebraMap ℚ K)
    D (m+1) * M = M * (D m ⊗ₖ (1 : Matrix (Unit ⊕ Fin h) (Unit ⊕ Fin h) K) +
      (1 : Matrix (Request h m) (Request h m) K) ⊗ₖ boundaryConnection v) := by
  intro D M
  have hR : D m ⊗ₖ (1 : Matrix (Unit ⊕ Fin h) (Unit ⊕ Fin h) K) +
      (1 : Matrix (Request h m) (Request h m) K) ⊗ₖ boundaryConnection v =
      -∑ i, v i • ((diffMat (Request.exp (h := h) (d := m)) i : Matrix _ _ K) ⊗ₖ
          (1 : Matrix (Unit ⊕ Fin h) (Unit ⊕ Fin h) K) -
        (1 : Matrix (Request h m) (Request h m) K) ⊗ₖ
          boundaryConnection (Pi.single i (1 : K))) := by
    rw [ProductLeibniz.boundaryConnection_eq_sum v]
    ext p q
    simp only [D, Matrix.add_apply, Matrix.neg_apply, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.sub_apply, Matrix.kroneckerMap_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum,
      mul_sub, Finset.sum_sub_distrib, neg_sub, neg_mul]
    simp only [mul_comm, mul_left_comm]
    ring
  calc D (m+1) * M
      = -∑ i, v i • ((diffMat (Request.exp (h := h) (d := m+1)) i : Matrix _ _ K) * M) := by
        simp only [D, Matrix.neg_mul, Matrix.sum_mul, Matrix.smul_mul]
    _ = -∑ i, v i • (M * ((diffMat (Request.exp (h := h) (d := m)) i : Matrix _ _ K) ⊗ₖ
          (1 : Matrix (Unit ⊕ Fin h) (Unit ⊕ Fin h) K) -
        (1 : Matrix (Request h m) (Request h m) K) ⊗ₖ
          boundaryConnection (Pi.single i (1 : K)))) := by
        simp only [M, ProductLeibniz.productMatrix_leibniz_single]
    _ = _ := by
        rw [hR, Matrix.mul_neg, Matrix.mul_sum]
        simp only [Matrix.mul_smul]

end
end SectionConjecture.LogBound.PeriodFlags
