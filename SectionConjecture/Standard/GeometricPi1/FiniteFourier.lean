import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Trace
import Mathlib.RepresentationTheory.Maschke
import Mathlib.RingTheory.SimpleModule.IsAlgClosed

/-!
# Matrix coefficients of a finite group

The group algebra `ℂ[G]` of a finite group is a product of matrix algebras `M_{d_i}(ℂ)`. We put
the blocks into one block diagonal matrix representation `R` of `G`, indexed by the pairs
`(i, a)` with `a < d_i`, and record the two facts used for counting homomorphisms to `G`: the
character of the regular representation, and Schur's orthogonality relations
(`exists_matrixCoefficients`).
-/

noncomputable section

open Matrix

namespace SectionConjecture.Standard.GeometricPi1

/-- The trace of left multiplication by a group element on the group algebra. -/
theorem trace_mulLeft_single {G : Type} [Group G] [Fintype G] [DecidableEq G] (g : G) :
    LinearMap.trace ℂ (MonoidAlgebra ℂ G)
      (LinearMap.mulLeft ℂ (MonoidAlgebra.single g (1 : ℂ))) =
      if g = 1 then (Fintype.card G : ℂ) else 0 := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (MonoidAlgebra.basis G ℂ), Matrix.trace]
  have h (x : G) : (LinearMap.toMatrix (MonoidAlgebra.basis G ℂ) (MonoidAlgebra.basis G ℂ)
      (LinearMap.mulLeft ℂ (MonoidAlgebra.single g (1 : ℂ)))).diag x = if g = 1 then 1 else 0 := by
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
    rw [LinearMap.mulLeft_apply, MonoidAlgebra.basis_apply, MonoidAlgebra.single_mul_single,
      mul_one]
    change (MonoidAlgebra.single (g * x) (1 : ℂ)).coeff x = _
    rw [MonoidAlgebra.coeff_single, Finsupp.single_apply]
    simp
  simp only [h, Finset.sum_ite_irrel, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    smul_zero]

/-- The trace of left multiplication on a product of matrix algebras. -/
theorem trace_mulLeft_pi {I : Type} [Fintype I] [DecidableEq I] (d : I → ℕ)
    (X : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ) :
    LinearMap.trace ℂ (∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ) (LinearMap.mulLeft ℂ X) =
      ∑ i, (d i : ℂ) * (X i).trace := by
  rw [LinearMap.trace_eq_matrix_trace ℂ
    (Pi.basis fun i ↦ Matrix.stdBasis ℂ (Fin (d i)) (Fin (d i))), Matrix.trace,
    Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h (x : Fin (d i) × Fin (d i)) : (LinearMap.toMatrix
      (Pi.basis fun i ↦ Matrix.stdBasis ℂ (Fin (d i)) (Fin (d i)))
      (Pi.basis fun i ↦ Matrix.stdBasis ℂ (Fin (d i)) (Fin (d i)))
      (LinearMap.mulLeft ℂ X)).diag ⟨i, x⟩ = X i x.1 x.1 := by
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basis_repr, Pi.basis_apply]
    change (X * (Pi.single i (Matrix.stdBasis ℂ (Fin (d i)) (Fin (d i)) x) :
      ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ)) i x.1 x.2 = _
    rw [Pi.mul_apply, Pi.single_eq_same, show x = (x.1, x.2) from rfl, Matrix.stdBasis_eq_single]
    simp
  simp only [h, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  rw [← Finset.mul_sum]
  rfl

/-- **Matrix coefficients of a finite group.** There is a block diagonal matrix representation `R`
of `G`, with blocks of sizes `d i`, such that `∑ i, d i • tr (R g)_i` is the character of the
regular representation and the matrix coefficients satisfy Schur's orthogonality relations. -/
theorem exists_matrixCoefficients (G : Type) [Group G] [Fintype G] [DecidableEq G] :
    ∃ (n : ℕ) (d : Fin n → ℕ) (R : G →* Matrix (Σ i, Fin (d i)) (Σ i, Fin (d i)) ℂ),
      (∀ i, d i ≠ 0) ∧
      (∀ g, ∑ s, (d s.1 : ℂ) * R g s s = if g = 1 then (Fintype.card G : ℂ) else 0) ∧
      (∀ g s t, s.1 ≠ t.1 → R g s t = 0) ∧
      ∀ s t t' s', ∑ g, R g s t * R g⁻¹ t' s' =
        if s = s' ∧ t = t' ∧ s.1 = t.1 then (Fintype.card G : ℂ) / d s.1 else 0 := by
  obtain ⟨n, d, hd, ⟨Φ⟩⟩ :=
    IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed ℂ (MonoidAlgebra ℂ G)
  let ρ (g : G) : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ := Φ (MonoidAlgebra.single g 1)
  have hρ1 : ρ 1 = 1 := map_one Φ
  have hρm (g h : G) : ρ (g * h) = ρ g * ρ h := by
    simp only [ρ]
    rw [← map_mul, MonoidAlgebra.single_mul_single, mul_one]
  let τ (y : MonoidAlgebra ℂ G) : ℂ := ∑ i, (d i : ℂ) * (Φ y i).trace
  have hτ (g : G) : τ (MonoidAlgebra.single g 1) = if g = 1 then (Fintype.card G : ℂ) else 0 := by
    rw [← trace_mulLeft_single g, ← LinearMap.trace_conj' _ Φ.toLinearEquiv]
    simp only [τ]
    rw [← trace_mulLeft_pi]
    congr 1
    refine LinearMap.ext fun X ↦ ?_
    simp [LinearEquiv.conj_apply]
  have hinv (x : MonoidAlgebra ℂ G) : ∑ g, τ (x * MonoidAlgebra.single g⁻¹ 1) •
      MonoidAlgebra.single g (1 : ℂ) = (Fintype.card G : ℂ) • x := by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp [τ]
    | add x y hx hy =>
      rw [smul_add, ← hx, ← hy, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      rw [← add_smul]
      congr 1
      simp [τ, add_mul, mul_add, Finset.sum_add_distrib]
    | single h c =>
      have h1 (g : G) : τ (MonoidAlgebra.single h c * MonoidAlgebra.single g⁻¹ 1) =
          c * if h = g then (Fintype.card G : ℂ) else 0 := by
        rw [MonoidAlgebra.single_mul_single, mul_one, show MonoidAlgebra.single (h * g⁻¹) c =
          c • MonoidAlgebra.single (h * g⁻¹) (1 : ℂ) by simp]
        have h2 : τ (c • MonoidAlgebra.single (h * g⁻¹) (1 : ℂ)) =
            c * τ (MonoidAlgebra.single (h * g⁻¹) (1 : ℂ)) := by
          simp only [τ, map_smul, Pi.smul_apply, Matrix.trace_smul, smul_eq_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
        rw [h2, hτ]
        simp [mul_inv_eq_one]
      simp only [h1, mul_ite, mul_zero, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ,
        ite_true]
      simp [mul_comm]
  have horth (i j : Fin n) (a b : Fin (d i)) (c e : Fin (d j)) :
      ∑ g, (d j : ℂ) * (ρ g i a b * ρ g⁻¹ j e c) =
        (Fintype.card G : ℂ) * (Pi.single j (Matrix.single c e (1 : ℂ)) :
          ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ) i a b := by
    have h1 := congrArg (fun y ↦ Φ y i a b)
      (hinv (Φ.symm (Pi.single j (Matrix.single c e (1 : ℂ)))))
    simp only [map_sum, map_smul, AlgEquiv.apply_symm_apply, Pi.smul_apply, Finset.sum_apply,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    have h2 : τ (Φ.symm (Pi.single j (Matrix.single c e (1 : ℂ))) *
        MonoidAlgebra.single g⁻¹ 1) = d j * ρ g⁻¹ j e c := by
      simp only [τ, map_mul, AlgEquiv.apply_symm_apply, Pi.mul_apply]
      rw [Finset.sum_eq_single j (fun i _ hi ↦ by simp [Pi.single_eq_of_ne hi]) (by simp),
        Pi.single_eq_same, Matrix.trace_single_mul]
      simp [ρ]
    rw [h2]
    ring
  let R : G →* Matrix (Σ i, Fin (d i)) (Σ i, Fin (d i)) ℂ :=
    { toFun g := Matrix.blockDiagonal' (ρ g)
      map_one' := by rw [hρ1, Matrix.blockDiagonal'_one]
      map_mul' g h := by rw [hρm, ← Matrix.blockDiagonal'_mul]; rfl }
  have hR (g : G) : R g = Matrix.blockDiagonal' (ρ g) := rfl
  refine ⟨n, d, R, fun i ↦ (hd i).ne, fun g ↦ ?_, fun g s t hst ↦ ?_, ?_⟩
  · rw [← hτ g, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Matrix.trace, Finset.mul_sum, ρ, hR]
  · rw [hR]
    exact Matrix.blockDiagonal'_apply_ne _ _ _ hst
  · rintro ⟨i, a⟩ ⟨i', b⟩ ⟨j', e⟩ ⟨j, c⟩
    have hdj : (d j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hd j).ne
    by_cases h1 : i = i'
    swap
    · rw [Finset.sum_eq_zero, ite_eq_right (by simp [h1])]
      intro g _
      rw [hR, Matrix.blockDiagonal'_apply_ne _ _ _ h1, zero_mul]
    by_cases h2 : j' = j
    swap
    · rw [Finset.sum_eq_zero, ite_eq_right]
      · rintro ⟨h3, h4, -⟩
        exact h2 ((congrArg Sigma.fst h4).symm.trans (h1.symm.trans (congrArg Sigma.fst h3)))
      · intro g _
        rw [hR, hR, Matrix.blockDiagonal'_apply_ne _ _ _ h2,
          mul_zero]
    subst h1 h2
    simp only [hR, Matrix.blockDiagonal'_apply_eq]
    rw [← mul_right_inj' hdj, Finset.mul_sum, horth]
    by_cases h3 : i = j'
    · subst h3
      rw [Pi.single_eq_same, Matrix.single_apply]
      by_cases h4 : c = a ∧ e = b
      · obtain ⟨rfl, rfl⟩ := h4
        simp [mul_div_cancel₀ _ hdj]
      · rw [ite_eq_right h4, ite_eq_right, mul_zero, mul_zero]
        rintro ⟨h5, h6, -⟩
        simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at h5 h6
        exact h4 ⟨h5.symm, h6.symm⟩
    · rw [Pi.single_eq_of_ne h3, ite_eq_right]
      · simp
      · rintro ⟨h5, -⟩
        exact h3 (congrArg Sigma.fst h5)

end SectionConjecture.Standard.GeometricPi1
