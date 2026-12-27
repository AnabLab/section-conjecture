import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import StacksFrontier.RingTheory.MvPowerSeries.InverseFunction

/-!
# Formal coordinates from independent gradients

The formal inverse function theorem for `n` polynomials in `n` variables with independent
gradients at a point `v`. There is a tuple of power series with constant term `v` on which the
polynomials become the variables, up to their values at `v` (`exists_formal_inverse`). It gives
the factorwise formal parameters of §8 of *The Abelian Zilber–Pink Conjecture* (24 September 2026,
`08-cut.tex`, lines 88–93).
-/

open Stacks.MvPowerSeries.RegularParameters

namespace SectionConjecture.Phase2.FiniteProjection

variable {k σ : Type} [Field k]

/-- The Taylor expansion of a polynomial at a point, as a power series. -/
noncomputable def expand {n : ℕ} (e : Fin n ≃ σ) (v : σ → k) :
    MvPolynomial σ k →ₐ[k] MvPowerSeries (Fin n) k :=
  MvPolynomial.aeval fun j => MvPowerSeries.C (v j) + MvPowerSeries.X (e.symm j)

/-- The structure map of a ring of power series over a field is the constant series. -/
theorem algebraMap_eq_C {τ : Type} (a : k) :
    algebraMap k (MvPowerSeries τ k) a = MvPowerSeries.C a := by
  rw [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self_apply]

/-- The expansion of a constant. -/
theorem expand_C {n : ℕ} (e : Fin n ≃ σ) (v : σ → k) (a : k) :
    expand e v (MvPolynomial.C a) = MvPowerSeries.C a := by
  rw [expand, MvPolynomial.algHom_C, algebraMap_eq_C]

/-- The expansion of a variable. -/
theorem expand_X {n : ℕ} (e : Fin n ≃ σ) (v : σ → k) (j : σ) :
    expand e v (MvPolynomial.X j) = MvPowerSeries.C (v j) + MvPowerSeries.X (e.symm j) :=
  MvPolynomial.aeval_X _ _

/-- The constant coefficient of the expansion is the value at the centre. -/
theorem constantCoeff_expand {n : ℕ} (e : Fin n ≃ σ) (v : σ → k) (P : MvPolynomial σ k) :
    MvPowerSeries.constantCoeff (expand e v P) = MvPolynomial.eval v P := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [expand_C, MvPowerSeries.constantCoeff_C, MvPolynomial.eval_C]
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P i hP => simp [hP, expand_X]

/-- The linear coefficients of the expansion are the partial derivatives. -/
theorem coeff_single_expand [DecidableEq σ] {n : ℕ} (e : Fin n ≃ σ) (v : σ → k) (i : Fin n)
    (P : MvPolynomial σ k) :
    MvPowerSeries.coeff (Finsupp.single i 1) (expand e v P) =
      MvPolynomial.eval v (MvPolynomial.pderiv (e i) P) := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [expand_C, MvPowerSeries.coeff_C]; simp
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P j hP =>
    rw [map_mul, coeff_single_one_mul, hP, constantCoeff_expand]
    have h2 : MvPowerSeries.coeff (Finsupp.single i 1)
        (MvPowerSeries.X (e.symm j) : MvPowerSeries (Fin n) k) = if j = e i then 1 else 0 := by
      rw [MvPowerSeries.coeff_X]
      simp only [Finsupp.single_left_inj one_ne_zero, Equiv.eq_symm_apply]
      simp only [eq_comm]
    rw [expand_X, map_add, h2]
    by_cases hj : j = e i <;>
      simp [hj, MvPowerSeries.coeff_C, Derivation.leibniz, MvPolynomial.pderiv_X, mul_comm,
        add_comm]

/-- **Formal inverse function theorem** for polynomials whose gradients at `v` span the
covectors. -/
theorem exists_formal_inverse {n : ℕ} (e : Fin n ≃ σ) (v : σ → k)
    (g : Fin n → MvPolynomial σ k)
    (hg : ⊤ ≤ Submodule.span k (Set.range fun i j =>
      MvPolynomial.eval v (MvPolynomial.pderiv j (g i)))) :
    ∃ ρ : σ → MvPowerSeries (Fin n) k, (∀ j, MvPowerSeries.constantCoeff (ρ j) = v j) ∧
      ∀ i, MvPolynomial.aeval ρ (g i) =
        MvPowerSeries.C (MvPolynomial.eval v (g i)) + MvPowerSeries.X i := by
  classical
  have : Fintype σ := Fintype.ofEquiv _ e
  let y (i : Fin n) : MvPowerSeries (Fin n) k :=
    expand e v (g i) - MvPowerSeries.C (MvPolynomial.eval v (g i))
  have hy0 (i : Fin n) : MvPowerSeries.constantCoeff (y i) = 0 := by
    simp [y, constantCoeff_expand]
  have hym (i : Fin n) : y i ∈ IsLocalRing.maximalIdeal (MvPowerSeries (Fin n) k) := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff,
      hy0]
    exact not_isUnit_zero
  let y' (i : Fin n) : IsLocalRing.maximalIdeal (MvPowerSeries (Fin n) k) := ⟨y i, hym i⟩
  have hdet : IsUnit (jacobian y').det := by
    rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.linearIndependent_rows_iff_isUnit]
    have h1 := linearIndependent_of_top_le_span_of_card_eq_finrank hg (by
      simp [Fintype.card_congr e])
    have h2 := h1.map' (LinearEquiv.funCongrLeft k k e).toLinearMap (LinearEquiv.ker _)
    convert h2 using 1
    ext i j
    simp [jacobian, y', y, coeff_single_expand, MvPowerSeries.coeff_C, LinearEquiv.funCongrLeft]
  obtain ⟨b, hb0, hb⟩ := exists_right_inverse_of_jacobian_isUnit y' hy0 hdet
  have hinj := injective_subst_of_right_inverse y' hy0 b hb0 hb
  have hys : MvPowerSeries.HasSubst y := MvPowerSeries.hasSubst_of_constantCoeff_zero hy0
  have hbs : MvPowerSeries.HasSubst b := MvPowerSeries.hasSubst_of_constantCoeff_zero hb0
  have hby (i : Fin n) : MvPowerSeries.subst b (y i) = MvPowerSeries.X i := by
    refine hinj ?_
    change MvPowerSeries.subst y (MvPowerSeries.subst b (y i)) = MvPowerSeries.subst y _
    rw [MvPowerSeries.subst_comp_subst_apply hbs hys, MvPowerSeries.subst_X hys]
    have : (fun s => MvPowerSeries.subst y (b s)) = MvPowerSeries.X := funext hb
    rw [this, MvPowerSeries.subst_self, id]
  refine ⟨fun j => MvPowerSeries.C (v j) + b (e.symm j), fun j => by simp [hb0], fun i => ?_⟩
  have hcomp : (MvPolynomial.aeval fun j => MvPowerSeries.C (v j) + b (e.symm j) :
      MvPolynomial σ k →ₐ[k] MvPowerSeries (Fin n) k) =
      (MvPowerSeries.substAlgHom hbs).comp (expand e v) := by
    ext1 j
    rw [MvPolynomial.aeval_X, AlgHom.comp_apply, expand_X, map_add, MvPowerSeries.substAlgHom_X,
      ← algebraMap_eq_C, AlgHom.commutes]
  have h1 : expand e v (g i) = MvPowerSeries.C (MvPolynomial.eval v (g i)) + y i := by simp [y]
  rw [hcomp, AlgHom.comp_apply, h1, map_add, MvPowerSeries.substAlgHom_apply hbs (y i), hby,
    ← algebraMap_eq_C, AlgHom.commutes]

end SectionConjecture.Phase2.FiniteProjection
