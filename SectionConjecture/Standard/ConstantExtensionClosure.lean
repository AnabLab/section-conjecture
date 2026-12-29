import SectionConjecture.PartI.GeometricRestriction
import SectionConjecture.PartI.FreeEtale
import TauCeti.FieldTheory.Minpoly.IsIntegrallyClosedIn

/-!
# Algebraic functions and new constants are linearly disjoint

Let `M / K` be the function field of a curve over an algebraically closed field of characteristic
zero, let `C ⊇ K` be algebraically closed, and let `M'` be the function field over `C` generated
by `M`. Inside an algebraic closure `T` of `M'`, the elements algebraic over `M` form a field that
is linearly disjoint from `C` over `K`. So `M` is algebraically closed in `M'`, and each field that
is algebraic over `M` is linearly disjoint from `M'` over `M`.
-/

namespace SectionConjecture.Standard

section Span

variable {K C T : Type} [Field K] [Field C] [Field T] [Algebra K C] [Algebra K T] [Algebra C T]
  [IsScalarTower K C T]

/-- An element of the `C`-span of a `K`-subspace has coordinates in the subspace, for each basis
of `C` over `K`. -/
theorem exists_coordinates_of_mem_span {ι : Type} (b : Module.Basis ι K C)
    (U : Submodule K T) {f : T} (hf : f ∈ Submodule.span C (U : Set T)) :
    ∃ (s : Finset ι) (u : ι → T), (∀ i, u i ∈ U) ∧ (∀ i ∉ s, u i = 0) ∧
      f = ∑ i ∈ s, b i • u i := by
  classical
  obtain ⟨n, c, g, rfl⟩ := Submodule.mem_span_set'.mp hf
  refine ⟨Finset.univ.biUnion fun j ↦ (b.repr (c j)).support, fun i ↦ ∑ j, b.repr (c j) i • g j,
    fun i ↦ U.sum_mem fun j _ ↦ U.smul_mem _ (g j).2, fun i hi ↦ ?_, ?_⟩
  · refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [Finsupp.notMem_support_iff.mp fun h ↦ hi (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, h⟩),
      zero_smul]
  simp only [Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h : c j = ∑ i ∈ Finset.univ.biUnion fun j ↦ (b.repr (c j)).support,
      b.repr (c j) i • b i := by
    conv_lhs => rw [← b.linearCombination_repr (c j), Finsupp.linearCombination_apply]
    exact Finsupp.sum_of_support_subset _ (Finset.subset_biUnion_of_mem
      (fun j ↦ (b.repr (c j)).support) (Finset.mem_univ j)) _ (by simp)
  conv_lhs => rw [h, Finset.sum_smul]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_assoc, smul_comm]

/-- Elements linearly disjoint from the constants and outside a subspace stay outside its span. -/
theorem notMem_span_of_linearDisjoint {A : IntermediateField K T} (hA : A.LinearDisjoint C)
    {U : Submodule K T} (hU : (U : Set T) ⊆ A) (h1 : (1 : T) ∉ U) :
    (1 : T) ∉ Submodule.span C (U : Set T) := by
  classical
  intro h
  let b := Module.Basis.ofVectorSpace K C
  obtain ⟨s, u, hu, hu0, hs⟩ := exists_coordinates_of_mem_span b U h
  have hb := hA.linearIndependent_right' b.linearIndependent
  let t := s ∪ (b.repr 1).support
  have e1 : (1 : T) = ∑ i ∈ t, b i • algebraMap K T (b.repr 1 i) := by
    have e : (1 : C) = ∑ i ∈ t, b.repr 1 i • b i := by
      conv_lhs => rw [← b.linearCombination_repr 1, Finsupp.linearCombination_apply]
      exact Finsupp.sum_of_support_subset _ Finset.subset_union_right _ (by simp)
    conv_lhs => rw [← map_one (algebraMap C T), e, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply, mul_comm]
  have e2 : (1 : T) = ∑ i ∈ t, b i • u i := hs.trans <|
    Finset.sum_subset Finset.subset_union_left fun i _ hi ↦ by rw [hu0 i hi, smul_zero]
  let d (i) : A := ⟨u i, hU (hu i)⟩ - algebraMap K A (b.repr 1 i)
  have h0 := linearIndependent_iff'.mp hb t d (by
    rw [← sub_eq_zero.mpr (e2.symm.trans e1), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← smul_sub, Algebra.smul_def (b i), mul_comm]
    rfl)
  have h2 (i) (hi : i ∈ t) : b.repr 1 i = 0 := by
    by_contra hne
    have h3 : u i = algebraMap K T (b.repr 1 i) :=
      congrArg Subtype.val (sub_eq_zero.mp (h0 i hi))
    refine h1 ?_
    have h4 := U.smul_mem (b.repr 1 i)⁻¹ (hu i)
    rwa [h3, Algebra.smul_def, ← map_mul, inv_mul_cancel₀ hne, map_one] at h4
  rw [Finset.sum_eq_zero fun i hi ↦ by rw [h2 i hi, map_zero, smul_zero]] at e1
  exact one_ne_zero e1

end Span

section Closed

variable {K C M M' T : Type} [Field K] [IsAlgClosed K] [Field C] [Algebra K C] [Field M]
  [Algebra K M] [Field M'] [Algebra C M'] [Algebra M M'] [Field T] [IsAlgClosed T] [Algebra M' T]
  [Algebra C T] [IsScalarTower C M' T] [Algebra M T] [IsScalarTower M M' T] [Algebra K T]
  [IsScalarTower K M T] [IsScalarTower K C T]

/-- The elements of `T` algebraic over `M` are linearly disjoint from the constants `C`. -/
theorem linearDisjoint_algebraicClosure_constants (hM : IsCurveFunctionField K M)
    (hM' : IsCurveFunctionField C M')
    (hgen : IntermediateField.adjoin C (Set.range (algebraMap M M')) = ⊤) :
    ((algebraicClosure M T).restrictScalars K).LinearDisjoint C := by
  let A := algebraicClosure M T
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed M
  have : IsScalarTower K M A := inferInstance
  let B : IntermediateField C M' := ⊤
  let e : B ≃ₐ[C] M' := IntermediateField.topEquiv
  have hB : IsCurveFunctionField C B := by
    refine ⟨?_, e.trdeg_eq.trans hM'.trdeg_eq_one, fun x hx ↦ ?_⟩
    · exact IntermediateField.fg_top_iff.mpr
        ((Algebra.EssFiniteType.iff_of_algEquiv e).mpr
          (IntermediateField.fg_top_iff.mp hM'.fg))
    · obtain ⟨c, hc⟩ := hM'.algClosed x hx.algebraMap
      exact ⟨c, Subtype.ext hc⟩
  obtain ⟨t, ht, z, hz⟩ := exists_parameter_of_adjoin B hgen.symm hB
  have hz : Transcendental C (algebraMap M M' z) :=
    hz ▸ (transcendental_algebraMap_iff (algebraMap B M').injective).mpr ht
  have htr : Algebra.trdeg K A = 1 := by
    have h := trdeg_add_eq K M (A := A)
    rw [hM.trdeg_eq_one, trdeg_eq_zero (R := M) (A := A), add_zero] at h
    exact h.symm
  have hz' : Transcendental C (algebraMap A T (algebraMap M A z)) := by
    rw [← IsScalarTower.algebraMap_apply M A T, IsScalarTower.algebraMap_apply M M' T]
    exact (transcendental_algebraMap_iff (algebraMap M' T).injective).mpr hz
  refine IntermediateField.LinearDisjoint.of_basis_left (Module.Basis.ofVectorSpace K A) ?_
  exact linearIndependent_after_baseChange_of_trdeg_one (κ := K) (κ' := C) (A := A) (M := T)
    (algebraMap K C) (algebraMap A T) (RingHom.ext fun x ↦ by
      change algebraMap C T (algebraMap K C x) = algebraMap A T (algebraMap K A x)
      rw [← IsScalarTower.algebraMap_apply K C T, IsScalarTower.algebraMap_apply K M A,
        ← IsScalarTower.algebraMap_apply M A T, ← IsScalarTower.algebraMap_apply K M T])
    htr hz' (Module.Basis.ofVectorSpace K A).linearIndependent

/-- A curve field `M` is algebraically closed in the field generated by `M` and new constants. -/
theorem isIntegrallyClosedIn_constantExtension [Algebra K M'] [IsScalarTower K C M']
    [IsScalarTower K M M'] (hM : IsCurveFunctionField K M)
    (hM' : IsCurveFunctionField C M')
    (hgen : IntermediateField.adjoin C (Set.range (algebraMap M M')) = ⊤) :
    IsIntegrallyClosedIn M M' := by
  classical
  refine isIntegrallyClosedIn_iff.mpr ⟨(algebraMap M M').injective, fun {x} hx ↦ ?_⟩
  let T := AlgebraicClosure M'
  have hA := linearDisjoint_algebraicClosure_constants (T := T) hM hM' hgen
  set A := (algebraicClosure M T).restrictScalars K
  let b := Module.Basis.ofVectorSpace K C
  have hb := hA.linearIndependent_right' b.linearIndependent
  let S : Subalgebra K T := (IsScalarTower.toAlgHom K M T).range
  have hadj (z : M') (hz : z ∈ Algebra.adjoin C (Set.range (algebraMap M M'))) :
      algebraMap M' T z ∈ Submodule.span C (S : Set T) := by
    have h := (Algebra.adjoin C (Set.range (algebraMap M M'))).mem_map.mpr
      ⟨z, hz, show IsScalarTower.toAlgHom C M' T z = algebraMap M' T z from rfl⟩
    rw [AlgHom.map_adjoin, ← Set.range_comp] at h
    exact (S.adjoin_eq_span_of_eq_span C (Submodule.span_eq S.toSubmodule).symm) ▸
      (show algebraMap M' T z ∈ (Algebra.adjoin C (S : Set T)).toSubmodule from h)
  obtain ⟨f, hf, g, hg, hfg⟩ := IntermediateField.mem_adjoin_iff_div.mp
    (hgen ▸ IntermediateField.mem_top : x ∈ IntermediateField.adjoin C _)
  by_cases hg0 : g = 0
  · exact ⟨0, by rw [hfg, hg0, div_zero, map_zero]⟩
  obtain ⟨s, u, hu, hu0, hs⟩ :=
    exists_coordinates_of_mem_span b (Subalgebra.toSubmodule S) (hadj f hf)
  obtain ⟨t, v, hv, hv0, ht⟩ :=
    exists_coordinates_of_mem_span b (Subalgebra.toSubmodule S) (hadj g hg)
  have hSA (z : T) (hz : z ∈ Subalgebra.toSubmodule S) : z ∈ A := by
    obtain ⟨m, rfl⟩ := hz
    exact (algebraicClosure M T).algebraMap_mem m
  have hxA : algebraMap M' T x ∈ A :=
    mem_algebraicClosure_iff.mpr ((hx.map (IsScalarTower.toAlgHom M M' T)).isAlgebraic)
  have hs' := hs.trans <| Finset.sum_subset (Finset.subset_union_left (s₂ := t)) fun i _ hi ↦ by
    rw [hu0 i hi, smul_zero]
  have ht' := ht.trans <| Finset.sum_subset (Finset.subset_union_right (s₁ := s)) fun i _ hi ↦ by
    rw [hv0 i hi, smul_zero]
  let d (i) : A := ⟨algebraMap M' T x, hxA⟩ * ⟨v i, hSA _ (hv i)⟩ - ⟨u i, hSA _ (hu i)⟩
  have h0 := linearIndependent_iff'.mp hb (s ∪ t) d (by
    have h1 : algebraMap M' T x * algebraMap M' T g - algebraMap M' T f = 0 := by
      rw [← map_mul, hfg, div_mul_cancel₀ _ hg0, sub_self]
    rw [hs', ht', Finset.mul_sum, ← Finset.sum_sub_distrib] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_smul_comm, ← smul_sub, Algebra.smul_def, Algebra.smul_def, mul_comm]
    rfl)
  obtain ⟨i, hi, hvi⟩ : ∃ i ∈ t, v i ≠ 0 := by
    by_contra! h
    rw [Finset.sum_eq_zero fun i hi ↦ by rw [h i hi, smul_zero], map_eq_zero] at ht
    exact hg0 ht
  have h2 : algebraMap M' T x * v i = u i :=
    congrArg Subtype.val (sub_eq_zero.mp (h0 i (Finset.mem_union_right s hi)))
  obtain ⟨m, hm⟩ := hu i
  obtain ⟨n, hn⟩ := hv i
  refine ⟨m / n, (algebraMap M' T).injective ?_⟩
  change algebraMap M T (m / n) = _
  rw [map_div₀, eq_div_of_mul_eq hvi h2]
  exact congrArg₂ _ hm hn

end Closed

end SectionConjecture.Standard
