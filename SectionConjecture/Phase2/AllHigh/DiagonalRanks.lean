import SectionConjecture.Phase2.AllHigh.FlagDegeneration
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Real.Cardinality
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Simultaneous rank maximization on a diagonal path

For the product obstruction in §3 of *The Abelian Zilber–Pink Conjecture*
(24 September 2026), the only diagonal matrices used in the degeneration are
`diag(t ^ j)`. A nonzero minor witnesses each maximum rank, so each subspace
rules out only finitely many real parameters.
-/

namespace SectionConjecture.Phase2.AllHigh

open Module Polynomial

/-- Along the one-parameter diagonal scaling of `lem:ax-product` (§3 of
*The Abelian Zilber–Pink Conjecture*, 24 September 2026, `03-tangent.tex`,
lines 200–212 and 264–298), the rank can fall below its value at a fixed
parameter only at the roots of a nonzero polynomial. -/
theorem finite_rank_drop {V E : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup E] [Module ℂ E] {s : ℕ} (g : (Fin s → V) →ₗ[ℂ] E)
    (S : Submodule ℂ (Fin s → V)) (t₀ : ℝ) :
    {t : ℝ | finrank ℂ ((S.map (factorScale (fun j => (t : ℂ) ^ j.val))).map g) <
      finrank ℂ ((S.map (factorScale (fun j => (t₀ : ℂ) ^ j.val))).map g)}.Finite := by
  classical
  let w (t : ℝ) : (Fin s → V) →ₗ[ℂ] (Fin s → V) := factorScale (fun j => (t : ℂ) ^ j.val)
  let T (t : ℝ) : Submodule ℂ E := (S.map (w t)).map g
  let n := finrank ℂ (T t₀)
  let B : Basis (Fin n) ℂ (T t₀) := Module.finBasis ℂ (T t₀)
  obtain ⟨p, hp⟩ := B.equivFun.toLinearMap.exists_extend
  have hpre (j : Fin n) : ∃ v ∈ S, g (w t₀ v) = ((B j : T t₀) : E) := by
    obtain ⟨y, hy, hy'⟩ := Submodule.mem_map.mp (B j).property
    obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hy
    exact ⟨v, hv, hy'⟩
  choose v hv he using hpre
  have hsum (t : ℝ) (x : Fin s → V) : w t x = ∑ a, (t : ℂ) ^ a.val • Pi.single a (x a) := by
    calc
      w t x = ∑ a, Pi.single a (w t x a) := (Finset.univ_sum_single _).symm
      _ = _ := Finset.sum_congr rfl fun a _ => Pi.single_smul' a ((t : ℂ) ^ a.val) (x a)
  let M : Matrix (Fin n) (Fin n) ℂ[X] := Matrix.of fun i j =>
    ∑ a : Fin s, C (p (g (Pi.single a (v j a))) i) * X ^ a.val
  have hM (t : ℝ) (i j : Fin n) : (M.map (Polynomial.eval (t : ℂ))) i j = p (g (w t (v j))) i := by
    change evalRingHom (t : ℂ) (∑ a : Fin s, C (p (g (Pi.single a (v j a))) i) * X ^ a.val) = _
    rw [map_sum, hsum]
    simp only [coe_evalRingHom, eval_mul, eval_C, eval_pow, eval_X, map_sum, map_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  have hM₀ : M.map (Polynomial.eval (t₀ : ℂ)) = 1 := by
    ext i j
    have h := DFunLike.congr_fun hp (B j)
    change p ((B j : T t₀) : E) = B.equivFun (B j) at h
    rw [hM, he, h, Basis.equivFun_self, Matrix.one_apply]
    simp only [eq_comm]
  have hdet (t : ℝ) : M.det.eval (t : ℂ) = (M.map (Polynomial.eval (t : ℂ))).det :=
    (evalRingHom (t : ℂ)).map_det M
  have hP : M.det ≠ 0 := by
    intro h
    have h₀ := hdet t₀
    rw [h, eval_zero, hM₀, Matrix.det_one] at h₀
    exact zero_ne_one h₀
  refine ((finite_setOfPred_isRoot hP).preimage Complex.ofReal_injective.injOn).subset ?_
  intro t ht
  change M.det.eval (t : ℂ) = 0
  by_contra h
  have hMt : (M.map (Polynomial.eval (t : ℂ))).det ≠ 0 := by rwa [← hdet]
  let y (i : Fin n) : T t :=
    ⟨g (w t (v i)), Submodule.mem_map_of_mem (Submodule.mem_map_of_mem (hv i))⟩
  have hcols : LinearIndependent ℂ (fun j => (p.comp (T t).subtype) (y j)) := by
    convert Matrix.linearIndependent_cols_of_det_ne_zero hMt using 1
    funext j i
    exact (hM t i j).symm
  have hy : LinearIndependent ℂ y := LinearIndependent.of_comp _ hcols
  have hr : n ≤ finrank ℂ (T t) := by simpa only [Fintype.card_fin] using hy.fintype_card_le_finrank
  exact (not_le_of_gt ht) hr

/-- A single nonzero real parameter maximizes the ranks on every member of a countable
family along the diagonal scaling path. This is the choice needed for the rank
comparison in §3 of *The Abelian Zilber–Pink Conjecture* (24 September 2026),
`lem:ax-product`, lines 200–212 and 264–298. The ranks along the one-parameter
path suffice for that comparison. -/
theorem exists_simultaneous_scale {V E : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [AddCommGroup E] [Module ℂ E] {s : ℕ}
    (g : (Fin s → V) →ₗ[ℂ] E) (𝒮 : Set (Submodule ℂ (Fin s → V))) (h𝒮 : 𝒮.Countable) :
    ∃ t₀ : ℝ, t₀ ≠ 0 ∧ ∀ S ∈ 𝒮, ∀ t : ℝ,
      finrank ℂ ((S.map (factorScale (fun j ↦ (t : ℂ) ^ j.val))).map g) ≤
        finrank ℂ ((S.map (factorScale (fun j ↦ (t₀ : ℂ) ^ j.val))).map g) := by
  let rankAt (S : Submodule ℂ (Fin s → V)) (t : ℝ) : ℕ :=
    finrank ℂ ((S.map (factorScale (fun j ↦ (t : ℂ) ^ j.val))).map g)
  have hmax (S : Submodule ℂ (Fin s → V)) : ∃ t₀ : ℝ, ∀ t : ℝ, rankAt S t ≤ rankAt S t₀ := by
    have hfin : (Set.range (rankAt S)).Finite := by
      refine (Set.finite_le_nat (finrank ℂ S)).subset ?_
      rintro _ ⟨t, rfl⟩
      exact (Submodule.finrank_map_le g _).trans (Submodule.finrank_map_le _ S)
    obtain ⟨_, ⟨t₀, rfl⟩, htop⟩ := hfin.exists_maximal (Set.range_nonempty _)
    exact ⟨t₀, fun t ↦ le_of_not_gt fun h ↦ h.not_ge (htop (Set.mem_range_self t) h.le)⟩
  choose peak hpeak using hmax
  let bad : Set ℝ := {0} ∪ ⋃ S ∈ 𝒮, {t : ℝ | rankAt S t < rankAt S (peak S)}
  have hbad : bad.Countable :=
    (Set.countable_singleton 0).union
      (h𝒮.biUnion fun S _ ↦ (finite_rank_drop g S (peak S)).countable)
  have hex : ∃ t : ℝ, t ∉ bad := by
    by_contra! h
    exact Set.not_countable_univ (hbad.mono fun t _ ↦ h t)
  obtain ⟨t₀, ht₀⟩ := hex
  refine ⟨t₀, fun h ↦ ht₀ (Or.inl (Set.mem_singleton_iff.mpr h)), fun S hS t ↦ ?_⟩
  apply (hpeak S t).trans
  exact le_of_not_gt fun h ↦ ht₀ (Or.inr (Set.mem_iUnion₂.mpr ⟨S, hS, h⟩))

end SectionConjecture.Phase2.AllHigh
