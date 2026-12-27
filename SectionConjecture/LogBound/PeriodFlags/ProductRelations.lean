import SectionConjecture.LogBound.PeriodFlags.JetOrdinary
import SectionConjecture.LogBound.PeriodFlags.ProductLeibniz
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Polarizations.HodgeOperators
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.SystemMaps

/-!
# Relations in signed symmetric multiplication

For the polynomial lattice in `trperiod.tex`, lines 1059–1073 and 1139–1157
(Lemma 14.2 and addendum, Proposition 30), the boundary factor has sign −1 and
does not change the affine exponent. Each other factor adds a unit exponent.

Choosing a preimage of every target monomial reduces a kernel vector to signed
differences of columns over the same target. If the last factors are distinct,
remove both from the target. The two orders of multiplying them back give the
two columns of the desired difference. This calculation includes the boundary
factor and leaves no relations at the first multiplication.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PeriodFlags
noncomputable section
open OAI.NumberTheory.Transcendence MatrixApprox
open Matrix Function
open scoped Kronecker

namespace ProductRelations

section

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

private def signedSection (g : J → I) (e : I → ℚ) : (J → ℚ) →ₗ[ℚ] (I → ℚ) :=
  (Pi.basisFun ℚ J).constr ℚ fun j => e (g j) • Pi.single (g j) 1

omit [Fintype I] in
private theorem signedSection_single (g : J → I) (e : I → ℚ) (j : J) :
    signedSection g e (Pi.single j 1) = e (g j) • Pi.single (g j) 1 := by
  rw [← Pi.basisFun_apply, signedSection, Module.Basis.constr_basis]

variable (M : Matrix J I ℚ) (f : I → J) (e : I → ℚ)
  (hf : Function.Surjective f) (he : ∀ i, e i * e i = 1)
  (hm : ∀ i, M *ᵥ Pi.single i 1 = e i • Pi.single (f i) 1)

include hf he hm

/-- A signed coordinate matrix is onto when every target coordinate occurs.
This gives the surjectivity of monomial multiplication in `trperiod.tex`, lines 1139–1157. -/
theorem signed_surjective : Function.Surjective M.mulVec := by
  let g := surjInv hf
  let L := signedSection g e
  have hL : M.mulVecLin.comp L = LinearMap.id := by
    apply (Pi.basisFun ℚ J).ext
    intro j
    simp only [Pi.basisFun_apply, LinearMap.comp_apply, LinearMap.id_apply, L,
      signedSection_single, map_smul, Matrix.mulVecLin_apply, hm, smul_smul, he, one_smul]
    rw [rightInverse_surjInv hf j]
  intro y
  exact ⟨L y, DFunLike.congr_fun hL y⟩

/-- Signed differences within one target fiber generate every kernel relation.
This gives the last symmetric multiplication in `trperiod.tex`, lines 1139–1157. -/
theorem signed_ker_le (S : Submodule ℚ (I → ℚ))
    (h : ∀ i j, f i = f j →
      e i • (Pi.single i (1 : ℚ) : I → ℚ) - e j • Pi.single j 1 ∈ S) :
    M.mulVecLin.ker ≤ S := by
  let g := surjInv hf
  let N := LinearMap.id - (signedSection g e).comp M.mulVecLin
  have hspan : (⊤ : Submodule ℚ (I → ℚ)) ≤ S.comap N := by
    rw [← (Pi.basisFun ℚ I).span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change N (Pi.basisFun ℚ I i) ∈ S
    simp only [Pi.basisFun_apply, N, LinearMap.sub_apply,
      LinearMap.id_apply, LinearMap.comp_apply, Matrix.mulVecLin_apply,
      hm, map_smul, signedSection_single]
    have hi := S.smul_mem (e i) (h i (g (f i)) (rightInverse_surjInv hf (f i)).symm)
    simpa only [smul_sub, smul_smul, he, one_smul] using hi
  intro x hx
  have hxS : N x ∈ S := hspan Submodule.mem_top
  simpa only [N, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
    LinearMap.mem_ker.mp hx, map_zero, sub_zero] using hxS

end

/-- The exponent of a product with one new homogeneous factor. The boundary factor
preserves the affine exponent on the slice of `trperiod.tex`, lines 1059–1073. -/
def step {h m : ℕ} (p : Request h m × (Unit ⊕ Fin h)) : Request h (m + 1) :=
  match p.2 with
  | .inl _ => ⟨p.1.exp, p.1.bound.trans (Nat.le_succ m)⟩
  | .inr i => ⟨p.1.exp + Pi.single i 1, by
      rw [ProductLeibniz.sum_add_single]
      exact Nat.add_le_add_right p.1.bound 1⟩

variable {h m : ℕ}

/-- The boundary factor contributes no affine exponent. -/
@[simp] theorem step_inl_exp (p : Request h m) : (step (p, .inl ())).exp = p.exp := rfl

/-- An affine coordinate factor adds one to its exponent. -/
@[simp] theorem step_inr_exp (p : Request h m) (i : Fin h) :
    (step (p, .inr i)).exp = p.exp + Pi.single i 1 := rfl

/-- Each monomial in the next symmetric power has a linear factor. A spare degree
allows the boundary factor, and full affine degree allows removal of a positive exponent. -/
theorem step_surjective (h m : ℕ) : Function.Surjective (step (h := h) (m := m)) := by
  intro q
  by_cases hq : q.degree ≤ m
  · exact ⟨(⟨q.exp, hq⟩, .inl ()), Request.ext fun _ => rfl⟩
  have hpos : 0 < ∑ j, q.exp j := (Nat.zero_le m).trans_lt (lt_of_not_ge hq)
  obtain ⟨i, _, hi⟩ := (Finset.sum_pos_iff_of_nonneg fun j _ => Nat.zero_le (q.exp j)).mp hpos
  refine ⟨(⟨q.exp - Pi.single i 1, ProductLeibniz.sub_single_bound q.exp q.bound i hi⟩,
    .inr i), Request.ext ?_⟩
  exact congrFun ((ProductLeibniz.eq_add_single_iff q.exp _ i).mpr ⟨hi, rfl⟩).symm

/-- In degree zero the previous monomial is fixed and its linear factor is uniquely determined
by the resulting exponent in the polynomial lattice of `trperiod.tex`, lines 1059–1073. -/
theorem step_zero_injective (h : ℕ) : Function.Injective (step (h := h) (m := 0)) := by
  rintro ⟨p, u⟩ ⟨q, v⟩ he
  have exp_zero (r : Request h 0) : r.exp = 0 :=
    funext fun j => Nat.eq_zero_of_le_zero (r.exp_le j)
  have hpq : p = q := Request.ext fun j => by rw [exp_zero p, exp_zero q]
  subst q
  have he' := congrArg Request.exp he
  cases u with
  | inl a =>
    cases a
    cases v with
    | inl b => cases b; rfl
    | inr j =>
      have h := congrFun he' j
      simp [exp_zero p] at h
  | inr i =>
    cases v with
    | inl a =>
      cases a
      have h := congrFun he' i
      simp [exp_zero p] at h
    | inr j =>
      have hij : i = j := by
        by_contra hn
        have h := congrFun he' i
        simp [exp_zero p, hn] at h
      subst j
      rfl

private def exponentIncrement {h : ℕ} : Unit ⊕ Fin h → Fin h → ℕ
  | .inl _ => 0
  | .inr i => Pi.single i 1

private theorem step_exp (p : Request h m) (i : Unit ⊕ Fin h) :
    (step (p, i)).exp = p.exp + exponentIncrement i := by
  rcases i with u | i
  · cases u
    simp [exponentIncrement]
  · exact step_inr_exp p i

/-- The order of the last two homogeneous factors does not affect the request
on the affine slice of `trperiod.tex`, lines 1059–1073. -/
theorem step_comm {h m : ℕ} (p : Request h m) (i j : Unit ⊕ Fin h) :
    step (step (p, i), j) = step (step (p, j), i) := by
  apply Request.ext
  intro k
  simp only [step_exp, Pi.add_apply]
  ac_rfl

/-- Two distinct final factors for the same monomial can both be removed.
The resulting request gives the two orders of multiplication in the
symmetric-power relation on the slice of `trperiod.tex`, lines 1059–1073. -/
theorem step_diamond {h m : ℕ} {p q : Request h (m+1)} {i j : Unit ⊕ Fin h}
    (he : step (p, i) = step (q, j)) :
    (p, i) = (q, j) ∨ ∃ r : Request h m, step (r,j) = p ∧ step (r,i) = q := by
  have hexp : p.exp + exponentIncrement i = q.exp + exponentIncrement j := by
    simpa only [step_exp] using congrArg Request.exp he
  by_cases hij : i = j
  · subst j
    exact Or.inl (Prod.ext (Request.ext (congrFun (add_right_cancel hexp))) rfl)
  right
  have hneeded (k : Fin h) : exponentIncrement j k ≤ p.exp k := by
    cases j with
    | inl u => exact Nat.zero_le _
    | inr l =>
      by_cases hk : k = l
      · subst k
        have hi : exponentIncrement i l = 0 := by
          cases i with
          | inl u => rfl
          | inr i =>
            have hli : l ≠ i := fun h => hij (by rw [h])
            simp [exponentIncrement, hli]
        have hl := congrFun hexp l
        change p.exp l + exponentIncrement i l =
          q.exp l + (Pi.single l 1 : Fin h → ℕ) l at hl
        rw [hi, add_zero, Pi.single_eq_same] at hl
        simp [exponentIncrement, hl]
      · simp [exponentIncrement, hk]
  let e := p.exp - exponentIncrement j
  have hp : e + exponentIncrement j = p.exp := by
    funext k
    exact Nat.sub_add_cancel (hneeded k)
  have hq : e + exponentIncrement i = q.exp := by
    apply add_right_cancel (b := exponentIncrement j)
    calc
      _ = (e + exponentIncrement j) + exponentIncrement i := by ac_rfl
      _ = _ := by rw [hp]; exact hexp
  have bound_of_inr {s : Request h (m+1)} (k : Fin h) (hs : e + Pi.single k 1 = s.exp) :
      (∑ l, e l) ≤ m := by
    have hb := s.bound
    rw [← hs, ProductLeibniz.sum_add_single] at hb
    exact Nat.le_of_add_le_add_right hb
  have hbound : (∑ k, e k) ≤ m := by
    cases j with
    | inr j => exact bound_of_inr j hp
    | inl t =>
      cases i with
      | inr i => exact bound_of_inr i hq
      | inl s =>
        cases s
        cases t
        exact (hij rfl).elim
  let r : Request h m := ⟨e, hbound⟩
  refine ⟨r, Request.ext ?_, Request.ext ?_⟩
  · intro k
    rw [step_exp]
    exact congrFun hp k
  · intro k
    rw [step_exp]
    exact congrFun hq k

private def factor : Unit ⊕ Fin h → ℚ
  | .inl _ => -1
  | .inr _ => 1

private lemma factor_sq (i : Unit ⊕ Fin h) : factor i * factor i = 1 := by
  cases i <;> simp [factor]

private lemma column (p : Request h m × (Unit ⊕ Fin h)) (ν : Request h (m+1)) :
    productMatrix h m ν p = if ν = step p then factor p.2 else 0 := by
  have eq : ν = step p ↔ ν.exp = (step p).exp :=
    ⟨fun h => congrArg Request.exp h, fun h => Request.ext (congrFun h)⟩
  rw [if_congr eq rfl rfl]
  rcases p with ⟨μ, u | i⟩
  · cases u
    by_cases he : ν.exp = μ.exp <;> simp [productMatrix, factor, he]
  · by_cases he : ν.exp = μ.exp + Pi.single i 1 <;> simp [productMatrix, factor, he]

private lemma product_single (p : Request h m × (Unit ⊕ Fin h)) :
    productMatrix h m *ᵥ Pi.single p 1 = factor p.2 • Pi.single (step p) 1 := by
  rw [mulVec_single_one]
  ext ν
  simp [column, Pi.single_apply, mul_ite]

private def swapLast (h m : ℕ) :
    ((Request h m × (Unit ⊕ Fin h)) × (Unit ⊕ Fin h)) ≃
      ((Request h m × (Unit ⊕ Fin h)) × (Unit ⊕ Fin h)) :=
  (Equiv.prodAssoc _ _ _).trans
    ((Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _)).trans (Equiv.prodAssoc _ _ _).symm)

private def rel (h m : ℕ) :=
  (productMatrix h m ⊗ₖ (1 : Matrix (Unit ⊕ Fin h) (Unit ⊕ Fin h) ℚ)) *
    (1 - basisMap ℚ (swapLast h m))

private lemma tensor_column (p : Request h m) (i j : Unit ⊕ Fin h) :
    (productMatrix h m ⊗ₖ (1 : Matrix (Unit ⊕ Fin h) (Unit ⊕ Fin h) ℚ)).col ((p,i),j) =
      factor i • Pi.single (step (p,i),j) 1 := by
  ext ⟨ν,k⟩
  rw [Matrix.col_apply, kronecker_apply, column, Matrix.one_apply, Pi.smul_apply, Pi.single_apply]
  by_cases hv : ν = step (p,i) <;> by_cases hk : k = j <;> simp [Prod.ext_iff, hv, hk]

private lemma rel_column (p : Request h m) (i j : Unit ⊕ Fin h) :
    (rel h m).col ((p,i),j) = factor i • Pi.single (step (p,i),j) 1 -
      factor j • Pi.single (step (p,j),i) 1 := by
  rw [rel, Matrix.mul_sub, Matrix.mul_one, mul_basisMap,
    ← tensor_column, ← tensor_column]
  rfl

private lemma rel_le_ker (h m : ℕ) :
    (rel h m).mulVecLin.range ≤ (productMatrix h (m+1)).mulVecLin.ker := by
  rw [Matrix.range_mulVecLin, Submodule.span_le, Set.range_subset_iff]
  rintro ⟨⟨p, i⟩, j⟩
  rw [rel_column, SetLike.mem_coe, LinearMap.mem_ker, mulVecLin_apply, mulVec_sub,
    mulVec_smul, mulVec_smul, product_single, product_single, step_comm p i j,
    smul_smul, smul_smul]
  exact sub_eq_zero.mpr (by rw [mul_comm])

private lemma ker_le_rel (h m : ℕ) :
    (productMatrix h (m+1)).mulVecLin.ker ≤ (rel h m).mulVecLin.range := by
  apply signed_ker_le _ step (fun p => factor p.2) (step_surjective h (m+1))
    (fun p => factor_sq p.2) product_single
  rintro ⟨p, i⟩ ⟨q, j⟩ he
  rcases step_diamond he with e | ⟨r, hr, hr'⟩
  · rw [e, sub_self]
    exact Submodule.zero_mem _
  · subst p
    subst q
    have hc : (rel h m).col ((r,j),i) ∈ (rel h m).mulVecLin.range :=
      ⟨Pi.single ((r,j),i) 1, mulVec_single_one _ _⟩
    have hmul := (rel h m).mulVecLin.range.smul_mem (factor i * factor j) hc
    rw [rel_column, smul_sub, smul_smul, smul_smul,
      mul_assoc, factor_sq, mul_one, mul_comm (factor i), mul_assoc, factor_sq, mul_one] at hmul
    exact hmul

end ProductRelations

open ProductRelations

/-- The only relations in the last multiplication come from interchanging
the two last linear factors before the preceding multiplication. -/
theorem productMatrix_relations (h : ℕ) :
    (∀ m, Surjective (productMatrix h m).mulVec) ∧
    (productMatrix h 0).mulVecLin.ker = ⊥ ∧
    ∀ m : ℕ,
      let τ : ((Request h m × (Unit ⊕ Fin h)) × (Unit ⊕ Fin h)) ≃
          ((Request h m × (Unit ⊕ Fin h)) × (Unit ⊕ Fin h)) :=
        (Equiv.prodAssoc _ _ _).trans
          ((Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _)).trans
            (Equiv.prodAssoc _ _ _).symm)
      (productMatrix h (m+1)).mulVecLin.ker =
        ((productMatrix h m ⊗ₖ (1 : Matrix (Unit ⊕ Fin h) (Unit ⊕ Fin h) ℚ)) *
          (1 - basisMap ℚ τ)).mulVecLin.range := by
  refine ⟨fun m => signed_surjective _ step (fun p => factor p.2) (step_surjective h m)
    (fun p => factor_sq p.2) product_single, ?_, ?_⟩
  · apply bot_unique
    apply signed_ker_le _ step (fun p => factor p.2) (step_surjective h 0)
      (fun p => factor_sq p.2) product_single
    intro i j e
    rw [step_zero_injective h e, sub_self]
    exact Submodule.zero_mem _
  · intro m
    exact le_antisymm (ker_le_rel h m) (rel_le_ker h m)

end
end SectionConjecture.LogBound.PeriodFlags
