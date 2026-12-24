import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Norm.Basic

namespace SectionConjecture.Standard

open MvPolynomial

/-- The determinant of a square matrix of homogeneous linear forms is homogeneous of
degree the number of rows. -/
private theorem isHomogeneous_det_of_linear {E ι κ : Type} [Field E] [Fintype κ]
    [DecidableEq κ] (M : Matrix κ κ (MvPolynomial ι E))
    (hM : ∀ i j, (M i j).IsHomogeneous 1) : M.det.IsHomogeneous (Fintype.card κ) := by
  classical
  rw [Matrix.det_apply']
  apply IsHomogeneous.sum
  intro σ _
  rw [← map_intCast (C : E →+* MvPolynomial ι E)]
  apply IsHomogeneous.C_mul
  simpa using
    (IsHomogeneous.prod Finset.univ (fun j ↦ M (σ j) j) (fun _ ↦ 1)
      (fun j _ ↦ hM (σ j) j))

/-- The norm of a finite extension of a field satisfying the (C_1) property is
surjective. Apply (C_1) to the norm form homogenized with one extra variable. -/
theorem norm_surjective_of_C1 {E L : Type} [Field E] [Field L] [Algebra E L]
    [FiniteDimensional E L]
    (hc : ∀ {ι : Type} [Fintype ι] {n : ℕ}, 0 < n → n < Fintype.card ι →
      ∀ f : MvPolynomial ι E, f.IsHomogeneous n →
        ∃ x : ι → E, x ≠ 0 ∧ MvPolynomial.eval x f = 0) :
    Function.Surjective (Algebra.norm E : L → E) := by
  classical
  let n := Module.finrank E L
  let b := Module.finBasis E L
  let M : Matrix (Fin n) (Fin n) (MvPolynomial (Option (Fin n)) E) :=
    fun r c ↦ ∑ i : Fin n, C (Algebra.leftMulMatrix b (b i) r c) * X (some i)
  have hM : M.det.IsHomogeneous n := by
    simpa only [Fintype.card_fin] using
      isHomogeneous_det_of_linear M (fun r c ↦
        IsHomogeneous.sum _ _ _ (fun i _ ↦ isHomogeneous_C_mul_X _ _))
  intro a
  let f := M.det - C a * X none ^ n
  have hf : f.IsHomogeneous n := hM.sub (isHomogeneous_C_mul_X_pow a none n)
  have hn : 0 < n := Module.finrank_pos
  obtain ⟨x, hx, hfx⟩ := hc hn (by simp) f hf
  let y : L := ∑ i : Fin n, x (some i) • b i
  have hevalM : (eval x).mapMatrix M = Algebra.leftMulMatrix b y := by
    ext r c
    change eval x (M r c) = Algebra.leftMulMatrix b y r c
    simp [M, y, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_comm, map_smul]
  have hy : Algebra.norm E y = a * x none ^ n := by
    simpa only [f, map_sub, map_mul, map_pow, eval_C, eval_X, RingHom.map_det, hevalM,
      ← Algebra.norm_eq_matrix_det b, sub_eq_zero] using hfx
  have ht : x none ≠ 0 := by
    intro ht
    have hy' : y = 0 := (Algebra.norm_eq_zero_iff (R := E)).mp (by
      rw [hy, ht, zero_pow hn.ne', mul_zero])
    have hv : (fun i : Fin n ↦ x (some i)) = 0 := by
      apply b.equivFun.symm.injective
      rw [b.equivFun_symm_apply, map_zero]
      exact hy'
    apply hx
    funext i
    cases i with
    | none => exact ht
    | some i => exact congrFun hv i
  refine ⟨y * algebraMap E L (x none)⁻¹, ?_⟩
  rw [map_mul, Algebra.norm_algebraMap, hy]
  change a * x none ^ n * (x none)⁻¹ ^ n = a
  rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ ht, one_pow, mul_one]

end SectionConjecture.Standard
