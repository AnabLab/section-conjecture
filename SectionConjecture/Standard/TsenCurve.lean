import Mathlib.Algebra.MvPolynomial.Monad
import SectionConjecture.Standard.TsenSpaces
import SectionConjecture.Standard.NormForm
import SectionConjecture.Standard.HomogeneousSystem

/-!
# Homogeneous equations with bounded poles

For a form with coefficients in a function field, expand each variable in a
finite-dimensional space of functions. Applying linear functionals to the
coefficients produces a system of homogeneous equations over the constant field.
-/

namespace SectionConjecture.Standard

noncomputable section

open MvPolynomial Module

variable {k E ι τ : Type} [Field k] [Field E] [Algebra k E]

private def projectCoeffs (u : E →ₗ[k] k) (f : MvPolynomial τ E) : MvPolynomial τ k :=
  ∑ d ∈ f.support, monomial d (u (f.coeff d))

private theorem isHomogeneous_projectCoeffs (u : E →ₗ[k] k)
    {f : MvPolynomial τ E} {n : ℕ} (hf : f.IsHomogeneous n) :
    (projectCoeffs u f).IsHomogeneous n := by
  refine IsHomogeneous.sum _ _ _ fun d hd ↦ isHomogeneous_monomial _ ?_
  exact (hf.degree_eq_sum_deg_support hd).symm

private theorem eval_projectCoeffs (u : E →ₗ[k] k) (f : MvPolynomial τ E) (x : τ → k) :
    eval x (projectCoeffs u f) = u (eval (algebraMap k E ∘ x) f) := by
  unfold projectCoeffs
  conv_rhs => rw [f.as_sum]
  rw [map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [eval_monomial, eval_monomial, mul_comm, mul_comm (f.coeff d)]
  have he : d.prod (fun i e ↦ (algebraMap k E ∘ x) i ^ e) =
      algebraMap k E (d.prod fun i e ↦ x i ^ e) := by
    simp [Finsupp.prod, map_prod]
  rw [he, ← Algebra.smul_def, map_smul, smul_eq_mul]

private def universalVector {U : Submodule k E} [Fintype τ] (b : Basis τ k U) (i : ι) :
    MvPolynomial (ι × τ) E :=
  ∑ j, X (i, j) * C (b j : E)

private theorem homogeneous_universalVector {U : Submodule k E} [Fintype τ] (b : Basis τ k U)
    (i : ι) : (universalVector b i).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun _ _ ↦
    (isHomogeneous_X _ _).mul (isHomogeneous_C _ _)

private theorem eval_universalVector {U : Submodule k E} [Fintype τ] (b : Basis τ k U)
    (x : ι × τ → k) (i : ι) :
    eval (algebraMap k E ∘ x) (universalVector b i) =
      (b.equivFun.symm (fun j ↦ x (i, j)) : E) := by
  rw [b.equivFun_symm_apply]
  simp [universalVector, Algebra.smul_def]

private theorem eval_substitution {U : Submodule k E} [Fintype τ] (b : Basis τ k U)
    (f : MvPolynomial ι E) (x : ι × τ → k) :
    eval (algebraMap k E ∘ x) (bind₁ (universalVector b) f) =
      eval (fun i ↦ (b.equivFun.symm (fun j ↦ x (i, j)) : E)) f := by
  change eval₂Hom (RingHom.id _) _ _ = _
  rw [eval₂Hom_bind₁]
  change eval (fun i ↦ eval (algebraMap k E ∘ x) (universalVector b i)) f = _
  simp_rw [eval_universalVector]

/-- A homogeneous form has a nonzero zero if the vector space of possible
values on a finite subspace has dimension smaller than the number of scalar
variables on that subspace. -/
theorem exists_zero_of_finrank_lt [IsAlgClosed k] [Fintype ι]
    {n : ℕ} (hn : 0 < n) (f : MvPolynomial ι E) (hf : f.IsHomogeneous n)
    (U V : Submodule k E) [FiniteDimensional k U] [FiniteDimensional k V]
    (hd : finrank k V < Fintype.card ι * finrank k U)
    (hv : ∀ x : ι → E, (∀ i, x i ∈ U) → eval x f ∈ V) :
    ∃ x : ι → E, x ≠ 0 ∧ eval x f = 0 := by
  let b := Module.finBasis k U
  let c := Module.finBasis k V
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective V.subtype
    (LinearMap.ker_eq_bot.mpr V.subtype_injective)
  let g := bind₁ (universalVector (ι := ι) b) f
  have hg : g.IsHomogeneous n := by
    have hh := hf.eval₂ C (universalVector b) (isHomogeneous_C _) (homogeneous_universalVector b)
    rw [one_mul] at hh
    exact hh
  let F (i : Fin (finrank k V)) := projectCoeffs ((c.coord i).comp r) g
  obtain ⟨y, hy, h⟩ := exists_ne_zero_of_isHomogeneous hn F
    (fun i ↦ isHomogeneous_projectCoeffs _ hg) (by simpa only [Fintype.card_fin,
      Fintype.card_prod] using hd)
  let z (i : ι) := b.equivFun.symm (fun j ↦ y (i, j))
  let x (i : ι) : E := z i
  refine ⟨x, ?_, ?_⟩
  · intro hx
    apply hy
    funext ⟨i, j⟩
    have hz : z i = 0 := Subtype.ext (congrFun hx i)
    have he := congrArg b.equivFun hz
    dsimp only [z] at he
    rw [b.equivFun.apply_symm_apply, map_zero] at he
    exact congrFun he j
  · let t : V := ⟨eval x f, hv x fun i ↦ (z i).property⟩
    have ht : r (eval x f) = t := DFunLike.congr_fun hr t
    have hz : t = 0 := by
      apply c.equivFun.injective
      rw [map_zero]
      funext i
      have hi := h i
      dsimp only [F, g] at hi
      rw [eval_projectCoeffs, eval_substitution, LinearMap.comp_apply] at hi
      change c.coord i (r (eval x f)) = 0 at hi
      rw [ht] at hi
      exact hi
    exact congrArg Subtype.val hz

/-- Tsen's theorem. The function field of a curve over an algebraically closed
field is C₁. See the Stacks Project, Theorem 59.67.10 (Tag 03RD). -/
theorem exists_ne_zero_of_isHomogeneous_of_curve [IsAlgClosed k]
    (hE : IsCurveFunctionField k E) {ι : Type} [Fintype ι] {n : ℕ}
    (hn : 0 < n) (hnι : n < Fintype.card ι)
    (f : MvPolynomial ι E) (hf : f.IsHomogeneous n) :
    ∃ x : ι → E, x ≠ 0 ∧ eval x f = 0 := by
  obtain ⟨U, V, hU, hV, hd, hv⟩ := exists_tsen_spaces hE f hf hnι
  exact exists_zero_of_finrank_lt hn f hf U V hd hv

/-- Finite extensions of geometric function fields have surjective norm. -/
theorem norm_surjective_of_curve [IsAlgClosed k] {L : Type} [Field L] [Algebra E L]
    [FiniteDimensional E L] (hE : IsCurveFunctionField k E) :
    Function.Surjective (Algebra.norm E : L → E) :=
  norm_surjective_of_C1 fun hn hi f hf ↦ exists_ne_zero_of_isHomogeneous_of_curve hE hn hi f hf

end

end SectionConjecture.Standard
