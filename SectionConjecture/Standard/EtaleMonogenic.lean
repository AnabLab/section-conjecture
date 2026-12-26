import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.GroupTheory.CosetCover
import SectionConjecture.Standard.EtaleSplitGenerator

/-!
# Finite étale algebras over a local ring with infinite residue field are monogenic

Let `A` be a local ring with infinite residue field `k`, and `B` a finite étale `A`-algebra of
rank `m`. Then `B` has a power basis `1, θ, …, θ^{m−1}`, and `θ` is a root of a monic polynomial of
degree `m` with separable reduction (`exists_powerBasis_of_etale`). This is
`exists_powerBasis_splits_of_etale` (`EtaleSplitGenerator.lean`) for a residue field which is only
infinite: `P̄` is still separable, but need not split. Compare EGA IV, Prop. 18.4.5 and the Stacks
Project, Tag 00UE (étale algebras are locally standard étale).
-/

namespace SectionConjecture.Standard

open IsLocalRing Polynomial TensorProduct

/-- For a finite étale algebra `S` over a field `k` of rank `m`, there are `m` distinct maps of
`k`-algebras from `S` to an algebraic closure of `k`. -/
theorem exists_embedding_algHom_of_etale (k S : Type*) [Field k] [CommRing S] [Algebra k S]
    [Module.Finite k S] [Algebra.Etale k S] :
    Nonempty (Fin (Module.finrank k S) ↪ (S →ₐ[k] AlgebraicClosure k)) := by
  let Ω := AlgebraicClosure k
  let S' := Ω ⊗[k] S
  let e := Algebra.FormallyEtale.equivPiOfIsSepClosed Ω S'
  have : IsArtinianRing S' := isArtinian_of_tower Ω inferInstance
  let : Fintype (PrimeSpectrum S') := Fintype.ofFinite _
  have hcard : Fintype.card (PrimeSpectrum S') = Module.finrank k S := by
    rw [← Module.finrank_fintype_fun_eq_card Ω, ← e.toLinearEquiv.finrank_eq,
      Module.finrank_baseChange]
  let g (q : PrimeSpectrum S') : S' →ₐ[Ω] Ω :=
    (Pi.evalAlgHom Ω (fun _ : PrimeSpectrum S' ↦ Ω) q).comp e.toAlgHom
  let f (q : PrimeSpectrum S') : S →ₐ[k] Ω :=
    ((g q).restrictScalars k).comp Algebra.TensorProduct.includeRight
  have hf : Function.Injective f := fun q q' h ↦ by
    classical
    have hg : g q = g q' := Algebra.TensorProduct.ext (by ext) h
    by_contra hne
    have h1 := DFunLike.congr_fun hg (e.symm (Pi.single q 1))
    simp [g, Pi.single_eq_of_ne (Ne.symm hne)] at h1
  exact ⟨(Fintype.equivFinOfCardEq hcard).symm.toEmbedding.trans ⟨f, hf⟩⟩

/-- Finitely many distinct maps of `k`-algebras `S → Ω`, for `k` an infinite field, take distinct
values at some element of `S`. -/
theorem exists_injective_apply {k S Ω ι : Type*} [Field k] [Infinite k] [CommRing S] [Algebra k S]
    [CommRing Ω] [Algebra k Ω] [Finite ι] (f : ι ↪ (S →ₐ[k] Ω)) :
    ∃ θ : S, Function.Injective fun i ↦ f i θ := by
  classical
  have := Fintype.ofFinite ι
  let s : Finset (Subspace k S) := (Finset.univ.filter fun x : ι × ι ↦ x.1 ≠ x.2).image
    fun x ↦ LinearMap.ker ((f x.1).toLinearMap - (f x.2).toLinearMap)
  have htop : ⊤ ∉ s := fun h ↦ by
    obtain ⟨x, hx, hx'⟩ := Finset.mem_image.mp h
    refine (Finset.mem_filter.mp hx).2 (f.injective (AlgHom.ext fun a ↦ ?_))
    have : a ∈ LinearMap.ker ((f x.1).toLinearMap - (f x.2).toLinearMap) := hx' ▸ trivial
    exact sub_eq_zero.mp this
  have hne := Subspace.biUnion_ne_univ_of_top_notMem htop
  obtain ⟨θ, hθ⟩ := (Set.ne_univ_iff_exists_notMem _).mp hne
  refine ⟨θ, fun i j hij ↦ ?_⟩
  by_contra h
  refine hθ (Set.mem_biUnion (Finset.mem_coe.mpr (Finset.mem_image.mpr
    ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩)) ?_)
  exact sub_eq_zero.mpr hij

/-- **A generator of a finite étale algebra over a local ring with infinite residue field.** Let
`A` be a local ring with infinite residue field `k`, and `B` a finite étale `A`-algebra. Then `B`
has a power basis `1, θ, …, θ^{m−1}` over `A`, and `θ` is a root of a monic `P ∈ A[X]` of degree
`m` with separable reduction `P̄ ∈ k[X]`.

Proof. `B ⊗_A k` is finite étale over `k`, of rank `m`, so it has `m` distinct maps to `k̄`. As
`k` is infinite, they take distinct values at some `θ̄`, the image of a `θ ∈ B`. Then
`1, θ̄, …, θ̄^{m−1}` is a basis of `B ⊗_A k`, since a relation is a polynomial of degree `< m` with
`m` roots. By Nakayama `1, θ, …, θ^{m−1}` is a basis of `B`. The polynomial `P` of this power
basis is monic of degree `m`, and `P̄` has `m` distinct roots in `k̄`. -/
theorem exists_powerBasis_of_etale {A B : Type*} [CommRing A] [IsLocalRing A]
    [Infinite (ResidueField A)] [CommRing B] [Algebra A B] [Module.Finite A B]
    [Algebra.Etale A B] :
    ∃ (pb : PowerBasis A B) (P : A[X]), P.Monic ∧ P.natDegree = pb.dim ∧ aeval pb.gen P = 0 ∧
      (P.map (residue A)).Separable := by
  classical
  have : Module.Free A B := Module.free_of_flat_of_isLocalRing
  let k := ResidueField A
  let Ω := AlgebraicClosure k
  let B' := k ⊗[A] B
  have hm : Module.finrank k B' = Module.finrank A B := Module.finrank_baseChange
  set m := Module.finrank A B
  obtain ⟨f₀⟩ := exists_embedding_algHom_of_etale k B'
  rw [hm] at f₀
  obtain ⟨θ', hθ'⟩ := exists_injective_apply f₀
  obtain ⟨θ, hθ⟩ := TensorProduct.mk_surjective A B k residue_surjective θ'
  have hθ : (1 ⊗ₜ θ : B') = θ' := hθ
  have hpow (j : ℕ) : (1 ⊗ₜ (θ ^ j) : B') = θ' ^ j := by
    rw [← hθ, Algebra.TensorProduct.tmul_pow, one_pow]
  -- `1, θ̄, …, θ̄^{m−1}` are linearly independent over `k`
  have hli : LinearIndependent k (TensorProduct.mk A k B 1 ∘ fun i : Fin m ↦ θ ^ (i : ℕ)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hm0 : 0 < m := i.pos
    let Q : k[X] := ∑ j : Fin m, C (c j) * X ^ (j : ℕ)
    have hQθ : aeval θ' Q = 0 := by
      rw [← hc]
      simp only [Q, map_sum, map_mul, aeval_C, aeval_X_pow, Function.comp_apply,
        TensorProduct.mk_apply, Algebra.smul_def, hpow]
      rfl
    have hQ : Q.map (algebraMap k Ω) = 0 := by
      refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hθ' (fun q ↦ ?_) ?_
      · rw [eval_map_algebraMap, aeval_algHom_apply, hQθ, map_zero]
      · rw [Fintype.card_fin, natDegree_map]
        refine (natDegree_sum_le_of_forall_le _ _ fun j _ ↦ ?_).trans_lt (Nat.sub_lt hm0 one_pos)
        exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_sub_one_of_lt j.2)
    have hQ0 : Q = 0 := (Polynomial.map_eq_zero _).mp hQ
    have := congrArg (coeff · i) hQ0
    simpa [Q, coeff_C_mul_X_pow, Finset.sum_ite_eq', Fin.val_inj] using this
  -- so they form a basis of `B ⊗ k`, and by Nakayama `1, θ, …, θ^{m−1}` is a basis of `B`
  let b' : Module.Basis (Fin m) k B' :=
    basisOfLinearIndependentOfCardEqFinrank' _ hli (by simp [hm])
  have hspan : Submodule.span A (Set.range fun i : Fin m ↦ θ ^ (i : ℕ)) = ⊤ :=
    IsLocalRing.span_eq_top_of_tmul_eq_basis _ b' fun i ↦ by simp [b']
  let pb : PowerBasis A B :=
    ⟨θ, m, .mk (Module.IsLocalRing.linearIndependent_of_flat _ hli) hspan.ge, fun i ↦ by simp⟩
  refine ⟨pb, pb.minpolyGen, pb.minpolyGen_monic, pb.natDegree_minpolyGen, pb.aeval_minpolyGen, ?_⟩
  -- the reduction `P̄` of `P` has `m` distinct roots in `k̄`
  set P := pb.minpolyGen
  have h0 : aeval θ' (P.map (residue A)) = 0 := by
    rw [← ResidueField.algebraMap_eq, aeval_map_algebraMap, ← hθ,
      show (1 ⊗ₜ θ : B') = Algebra.TensorProduct.includeRight θ from rfl, aeval_algHom_apply,
      show θ = pb.gen from rfl, pb.aeval_minpolyGen, map_zero]
  have hmon : (P.map (residue A)).Monic := pb.minpolyGen_monic.map _
  have hdeg : (P.map (residue A)).natDegree = m := by
    rw [pb.minpolyGen_monic.natDegree_map, pb.natDegree_minpolyGen]
  rw [← separable_map (algebraMap k Ω)]
  set R := (P.map (residue A)).map (algebraMap k Ω)
  have hR : R ≠ 0 := (hmon.map _).ne_zero
  have hRdeg : R.natDegree = m := by rw [natDegree_map, hdeg]
  set s : Multiset Ω := (Finset.univ.map ⟨_, hθ'⟩).val
  have hs : s ≤ R.roots := by
    rw [Multiset.le_iff_subset (Finset.nodup _)]
    intro z hz
    obtain ⟨q, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_val.mp hz)
    refine (mem_roots hR).mpr ?_
    change eval (f₀ q θ') R = 0
    rw [eval_map_algebraMap, aeval_algHom_apply, h0, map_zero]
  have hle : Multiset.card R.roots ≤ Multiset.card s := by
    refine (card_roots' _).trans ?_
    simp [s, hRdeg]
  refine (nodup_roots_iff_of_splits hR (IsAlgClosed.splits R)).mp ?_
  rw [← Multiset.eq_of_le_of_card_le hs hle]
  exact Finset.nodup _

end SectionConjecture.Standard
