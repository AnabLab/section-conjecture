import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.PowerBasis
import Mathlib.RingTheory.Smooth.Flat

/-!
# Finite étale algebras over a local ring with separably closed residue field

Let `A` be a local ring whose residue field `k` is separably closed, and `B` a finite étale
`A`-algebra of rank `m`. Then `B ⊗_A k ≅ k^m`, and an element `θ` of `B` whose images in the `m`
factors are distinct generates `B`: `1, θ, …, θ^{m−1}` is a basis of `B` over `A`, and the
characteristic polynomial of `θ` is monic of degree `m`, with reduction `∏ (X − θ̄_i)` split with
distinct roots (`exists_powerBasis_splits_of_etale`).

Step D4.2 of Lemma 4.1 (`exists_etaleGenerator_splits_of_etale`, #2328) applies this to the
stalk of a finite étale cover of a good model at a closed point of the special fibre, where
`k = 𝔽̄_p`.
-/

namespace SectionConjecture.Standard

open IsLocalRing Polynomial TensorProduct

/-- **A split generator of a finite étale algebra over a local ring.** Let `A` be a local ring with
separably closed residue field `k`, and `B` a finite étale `A`-algebra. Then `B` has a power basis
`1, θ, …, θ^{m−1}` over `A`, and `θ` is a root of a monic `P ∈ A[X]` of degree `m` (its
characteristic polynomial) whose reduction `P̄ ∈ k[X]` splits with distinct roots.

Proof. `B` is finite and flat over the local ring `A`, hence free, of rank `m`. `B ⊗_A k` is
finite étale over the separably closed `k`, so it is `k^n` for `n` its number of primes
(`Algebra.FormallyEtale.equivPiOfIsSepClosed`), and `n = m`. As `k` is infinite, there is `θ ∈ B`
whose image in `k^m` has distinct coordinates `θ̄_1, …, θ̄_m`. Then `1, θ̄, …, θ̄^{m−1}` is a basis
of `k^m` (Vandermonde), so by Nakayama `1, θ, …, θ^{m−1}` span `B`, and they are linearly
independent as `B` is flat (`IsLocalRing.span_eq_top_of_tmul_eq_basis`,
`Module.IsLocalRing.linearIndependent_of_flat`). The polynomial `P` of this power basis is monic
of degree `m` with `P(θ) = 0`, and `P̄` vanishes at the `m` distinct `θ̄_i`, so it is
`∏ (X − θ̄_i)`. -/
theorem exists_powerBasis_splits_of_etale {A B : Type*} [CommRing A] [IsLocalRing A]
    [IsSepClosed (ResidueField A)] [CommRing B] [Algebra A B] [Module.Finite A B]
    [Algebra.Etale A B] :
    ∃ (pb : PowerBasis A B) (P : A[X]), P.Monic ∧ P.natDegree = pb.dim ∧ aeval pb.gen P = 0 ∧
      (P.map (residue A)).Separable ∧ (P.map (residue A)).Splits := by
  classical
  -- `k` is infinite: otherwise it would be perfect, hence algebraically closed
  have : Infinite (ResidueField A) := by
    by_contra h
    rw [not_infinite_iff_finite] at h
    exact not_finite (ResidueField A)
  -- `B` is free of rank `m`, and `B ⊗ k ≅ k^{Spec (B ⊗ k)}` with `m` factors
  have : Module.Free A B := Module.free_of_flat_of_isLocalRing
  set m := Module.finrank A B
  let B' := ResidueField A ⊗[A] B
  let e := Algebra.FormallyEtale.equivPiOfIsSepClosed (ResidueField A) B'
  have : IsArtinianRing B' := isArtinian_of_tower (ResidueField A) inferInstance
  let : Fintype (PrimeSpectrum B') := Fintype.ofFinite _
  have hcard : Fintype.card (PrimeSpectrum B') = m := by
    rw [← Module.finrank_fintype_fun_eq_card (ResidueField A), ← e.toLinearEquiv.finrank_eq,
      Module.finrank_baseChange]
  -- `θ ∈ B` whose image in `k^m` has distinct coordinates `f q`
  let f : PrimeSpectrum B' ↪ ResidueField A :=
    (Fintype.equivFin _).toEmbedding.trans (Fin.valEmbedding.trans (Infinite.natEmbedding _))
  obtain ⟨θ, hθ⟩ := TensorProduct.mk_surjective A B (ResidueField A) residue_surjective
    (e.symm f)
  have hθ' : ∀ q, e (1 ⊗ₜ θ) q = f q := fun q ↦ by
    change e (TensorProduct.mk A (ResidueField A) B 1 θ) q = f q
    rw [hθ, AlgEquiv.apply_symm_apply]
  have hpow : ∀ (j : ℕ) q, e (1 ⊗ₜ (θ ^ j)) q = f q ^ j := fun j q ↦ by
    rw [← one_pow j, ← Algebra.TensorProduct.tmul_pow, map_pow, Pi.pow_apply, hθ']
  -- `1, θ̄, …, θ̄^{m−1}` are linearly independent over `k` (Vandermonde)
  have hli : LinearIndependent (ResidueField A)
      (TensorProduct.mk A (ResidueField A) B 1 ∘ fun i : Fin m ↦ θ ^ (i : ℕ)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hm0 : 0 < m := i.pos
    let Q : (ResidueField A)[X] := ∑ j : Fin m, C (c j) * X ^ (j : ℕ)
    have hQ : Q = 0 := by
      refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero Q f.injective (fun q ↦ ?_) ?_
      · have h1 := congrArg (fun z ↦ e z q) hc
        simp only [map_sum, map_smul, map_zero, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply,
          Function.comp_apply, TensorProduct.mk_apply, hpow, smul_eq_mul] at h1
        simpa [Q, eval_finsetSum] using h1
      · rw [hcard]
        refine (natDegree_sum_le_of_forall_le _ _ fun j _ ↦ ?_).trans_lt (Nat.sub_lt hm0 one_pos)
        exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_sub_one_of_lt j.2)
    have := congrArg (coeff · i) hQ
    simpa [Q, coeff_C_mul_X_pow, Finset.sum_ite_eq', Fin.val_inj] using this
  -- so they form a basis of `B ⊗ k`, and by Nakayama `1, θ, …, θ^{m−1}` is a basis of `B`
  let b' : Module.Basis (Fin m) (ResidueField A) B' :=
    basisOfLinearIndependentOfCardEqFinrank' _ hli (by simp [B', m])
  have hspan : Submodule.span A (Set.range fun i : Fin m ↦ θ ^ (i : ℕ)) = ⊤ :=
    IsLocalRing.span_eq_top_of_tmul_eq_basis _ b' fun i ↦ by simp [b']
  let pb : PowerBasis A B :=
    ⟨θ, m, .mk (Module.IsLocalRing.linearIndependent_of_flat _ hli) hspan.ge, fun i ↦ by simp⟩
  refine ⟨pb, pb.minpolyGen, pb.minpolyGen_monic, pb.natDegree_minpolyGen, pb.aeval_minpolyGen, ?_⟩
  -- the reduction `P̄` of `P` vanishes at the `m` distinct `f q`, so it splits with simple roots
  set P := pb.minpolyGen
  have hroot : ∀ q, (P.map (residue A)).eval (f q) = 0 := fun q ↦ by
    have h0 : aeval (1 ⊗ₜ θ : B') (P.map (algebraMap A (ResidueField A))) = 0 := by
      rw [aeval_map_algebraMap, show (1 ⊗ₜ θ : B') = Algebra.TensorProduct.includeRight θ from rfl,
        aeval_algHom_apply, pb.aeval_minpolyGen, map_zero]
    have h1 := congrArg
      (fun z ↦ Pi.evalAlgHom (ResidueField A) (fun _ : PrimeSpectrum B' ↦ ResidueField A) q
        (e.toAlgHom z)) h0
    simp only [← aeval_algHom_apply, map_zero] at h1
    rw [← ResidueField.algebraMap_eq]
    simpa [hθ'] using h1
  have hmon : (P.map (residue A)).Monic := pb.minpolyGen_monic.map _
  have hdeg : (P.map (residue A)).natDegree = m := by
    rw [pb.minpolyGen_monic.natDegree_map, pb.natDegree_minpolyGen]
  have hne : P.map (residue A) ≠ 0 := hmon.ne_zero
  set s : Multiset (ResidueField A) := (Finset.univ.map f).val
  have hs : s ≤ (P.map (residue A)).roots := by
    rw [Multiset.le_iff_subset (Finset.univ.map f).nodup]
    intro z hz
    obtain ⟨q, -, rfl⟩ := Finset.mem_map.mp hz
    exact (mem_roots hne).mpr (hroot q)
  have hscard : Multiset.card s = m := by simp [s, hcard]
  have hle : Multiset.card (P.map (residue A)).roots ≤ Multiset.card s := by
    rw [hscard, ← hdeg]
    exact card_roots' _
  have hspl : (P.map (residue A)).Splits := by
    rw [splits_iff_card_roots]
    exact le_antisymm (card_roots' _) (hdeg ▸ hscard ▸ Multiset.card_le_card hs)
  refine ⟨(nodup_roots_iff_of_splits hne hspl).mp ?_, hspl⟩
  rw [← Multiset.eq_of_le_of_card_le hs hle]
  exact (Finset.univ.map f).nodup

end SectionConjecture.Standard
