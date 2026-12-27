import SectionConjecture.Curves.Pi1
import SectionConjecture.Standard.BrauerSpecialization
import SectionConjecture.Standard.SectionBrauerIndex
import TauCeti.Topology.Algebra.Group.Profinite.Sylow.Existence

/-!
# Passing to a Sylow subgroup of the image in `G_k`

Let `D` be a central division `k`-algebra of prime degree `ℓ` and `H` a closed subgroup of
`Gal(Ω/F)` such that `D ⊗_k E` is a domain, `E` the fixed field of `H`. Let `H'` be the preimage in
`H` of an `ℓ`-Sylow subgroup of the image of `H` in `G_k`. Its fixed field is a union of finite
extensions of `E` of degree prime to `ℓ`, so `D ⊗_k E'` is still a domain
(`exists_isProP_refinement`). This is used in the proof of Theorem 25 of F. Pop and J. Stix,
arXiv:1111.1354v1, §4.5, p. 17.
-/

open scoped TensorProduct

namespace SectionConjecture.Standard.SylowRefinement

open TauCeti IntermediateField

/-- A continuous homomorphism from a profinite group to a Hausdorff group whose kernel lies in an
open subgroup `V` maps it to a subgroup of the image of the same index; if `V` contains the preimage
of an `ℓ`-Sylow subgroup of the image, this index is prime to `ℓ`. -/
theorem not_dvd_index_of_comap_le {G Q : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    [CompactSpace Q] [T2Space Q] (f : G →* Q) (hf : Continuous f) (hfs : Function.Surjective f)
    {ℓ : ℕ} {P : Subgroup Q} (hP : IsProPSylow ℓ P) (V : Subgroup G) (hV : IsOpen (V : Set G))
    (h : P.comap f ≤ V) : ¬ ℓ ∣ V.index := by
  have : Finite (G ⧸ V) := V.quotient_finite_of_isOpen hV
  have hVfin : V.FiniteIndex := V.finiteIndex_of_finite_quotient
  have hcomap : (V.map f).comap f = V := by
    rw [Subgroup.comap_map_eq, sup_eq_left]
    exact fun x hx => h (by rw [Subgroup.mem_comap, MonoidHom.mem_ker.mp hx]; exact one_mem _)
  have hidx : (V.map f).index = V.index := by
    rw [← Subgroup.index_comap_of_surjective _ hfs, hcomap]
  have hclosed : IsClosed ((V.map f : Subgroup Q) : Set Q) := by
    rw [Subgroup.coe_map]
    exact ((V.isClosed_of_isOpen hV).isCompact.image hf).isClosed
  have : (V.map f).FiniteIndex := ⟨hidx ▸ hVfin.index_ne_zero⟩
  have hPV : P ≤ V.map f := by
    intro q hq
    obtain ⟨g, rfl⟩ := hfs q
    exact Subgroup.mem_map_of_mem f (h hq)
  rw [← hidx]
  exact hP.not_dvd_index_of_le ⟨V.map f, Subgroup.isOpen_of_isClosed_of_finiteIndex _ hclosed⟩ hPV

variable {k F : Type} [Field k] [Field F] [Algebra k F]

/-- The tensor product `D ⊗_k N` embeds into `N ⊗_M (M ⊗_k D)`. -/
theorem isDomain_tensor_of_baseChange (k M N D : Type*) [Field k] [Field M] [Field N] [Ring D]
    [Algebra k M] [Algebra M N] [Algebra k N] [IsScalarTower k M N] [Algebra k D]
    (h : IsDomain (N ⊗[M] (M ⊗[k] D))) : IsDomain (D ⊗[k] N) := by
  let φ : D ⊗[k] N →ₐ[k] N ⊗[M] (M ⊗[k] D) := Algebra.TensorProduct.lift
    (((Algebra.TensorProduct.includeRight (R := M) (A := N) (B := M ⊗[k] D)).restrictScalars k).comp
      Algebra.TensorProduct.includeRight)
    ((Algebra.TensorProduct.includeLeft (R := M) (S := M) (A := N)
      (B := M ⊗[k] D)).restrictScalars k)
    fun d n => by
      change (1 : N) ⊗ₜ[M] ((1 : M) ⊗ₜ[k] d) * n ⊗ₜ[M] (1 : M ⊗[k] D) =
        n ⊗ₜ[M] (1 : M ⊗[k] D) * (1 : N) ⊗ₜ[M] ((1 : M) ⊗ₜ[k] d)
      simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  let e : D ⊗[k] N ≃ₗ[k] N ⊗[M] (M ⊗[k] D) := (TensorProduct.comm k D N).trans
    ((TensorProduct.AlgebraTensorModule.cancelBaseChange k M M N D).symm.restrictScalars k)
  have he : φ.toLinearMap = e.toLinearMap := by
    refine TensorProduct.ext' fun d n => ?_
    change (1 : N) ⊗ₜ[M] ((1 : M) ⊗ₜ[k] d) * n ⊗ₜ[M] (1 : M ⊗[k] D) = n ⊗ₜ[M] ((1 : M) ⊗ₜ[k] d)
    simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  have hinj : Function.Injective φ := by
    change Function.Injective φ.toLinearMap
    rw [he]
    exact e.injective
  exact hinj.isDomain φ.toRingHom

/-- If `D ⊗_k M` is a domain and `N/M` is finite of degree prime to `ℓ`, then `D ⊗_k N` is a
domain. -/
theorem isDomain_tensor_restrictScalars {Ω : Type*} [Field Ω] [Algebra F Ω] [Algebra k Ω]
    [IsScalarTower k F Ω] {ℓ : ℕ} (hℓ : ℓ.Prime) (D : Type*) [DivisionRing D] [Algebra k D]
    [FiniteDimensional k D] (hD : Module.finrank k D = ℓ ^ 2) (M : IntermediateField F Ω)
    (hM : IsDomain (D ⊗[k] M)) (N : IntermediateField M Ω) [FiniteDimensional M N]
    (hN : ¬ ℓ ∣ Module.finrank M N) : IsDomain (D ⊗[k] (N.restrictScalars F)) := by
  let A := M ⊗[k] D
  let e₀ : A ≃+* D ⊗[k] M := (Algebra.TensorProduct.comm k M D).toRingEquiv
  have : IsDomain A := Function.Injective.isDomain e₀.toRingHom e₀.injective
  let : DivisionRing A := divisionRingOfFiniteDimensional M A
  have hA : Module.finrank M A = ℓ ^ 2 := by
    rw [← hD]
    exact Module.finrank_baseChange
  have h1 : IsDomain (N ⊗[M] A) :=
    BrauerSpecialization.isDomain_tensor_of_not_dvd_finrank A hℓ hA N hN
  let : Algebra k N := inferInstanceAs (Algebra k (N.restrictScalars F))
  have : IsScalarTower k M N := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact isDomain_tensor_of_baseChange k M N D h1

/-- Let `D ⊗_k E` be a domain for the fixed field `E` of the closed subgroup `H`. Then this also
holds for a closed subgroup `H' ≤ H` whose elements act on `k̄` with orbits of `ℓ`-power length. -/
theorem exists_isProP_refinement [CharZero F] {ℓ : ℕ} [Fact ℓ.Prime] (D : Type) [DivisionRing D]
    [Algebra k D] [FiniteDimensional k D] (hD : Module.finrank k D = ℓ ^ 2)
    (H : Subgroup Gal(Ω F / F)) (hH : IsClosed (H : Set Gal(Ω F / F)))
    (hE : IsDomain (D ⊗[k] fixedField H)) :
    ∃ H' ≤ H, IsClosed (H' : Set Gal(Ω F / F)) ∧ IsDomain (D ⊗[k] fixedField H') ∧
      ∀ σ ∈ H', ∀ c : Ω F, IsAlgebraic k c → ∃ r : ℕ, (σ ^ ℓ ^ r) c = c := by
  have hℓ : ℓ.Prime := Fact.out
  have : CharZero k := (algebraMap k F).charZero
  let f : H →* H.map (res k F) := (res k F).subgroupMap H
  have hfs : Function.Surjective f := (res k F).subgroupMap_surjective H
  have hf : Continuous f := ((continuous_res k F).comp continuous_subtype_val).subtype_mk _
  have : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
  have hQ : IsCompact ((H.map (res k F) : Subgroup (GK k F)) : Set (GK k F)) := by
    rw [Subgroup.coe_map]
    exact hH.isCompact.image (continuous_res k F)
  have : CompactSpace (H.map (res k F)) := isCompact_iff_compactSpace.mp hQ
  obtain ⟨P, hP⟩ := exists_isProPSylow (G := H.map (res k F)) ℓ
  let H' : Subgroup Gal(Ω F / F) := (P.comap f).map H.subtype
  have hH'cl : IsClosed (H' : Set Gal(Ω F / F)) := by
    rw [Subgroup.coe_map]
    exact ((hP.isClosed.preimage hf).isCompact.image continuous_subtype_val).isClosed
  refine ⟨H', Subgroup.map_subtype_le _, hH'cl, ?_, ?_⟩
  · set M := fixedField H with hM
    have hMfix : M.fixingSubgroup = H := InfiniteGalois.fixingSubgroup_fixedField ⟨H, hH⟩
    refine SectionBrauerIndex.isDomain_tensor_of_forall_finite D _ fun E hE' _ => ?_
    obtain ⟨S, hS⟩ : E.FG := essFiniteType_iff.mp inferInstance
    let N : IntermediateField M (Ω F) := adjoin M (S : Set (Ω F))
    have : FiniteDimensional M N :=
      finiteDimensional_adjoin fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
    have hEN : E ≤ N.restrictScalars F := by
      rw [← hS]
      exact adjoin_le_iff.mpr (subset_adjoin M (S : Set (Ω F)))
    refine ⟨N.restrictScalars F, hEN, isDomain_tensor_restrictScalars hℓ D hD M hE N ?_⟩
    let e : H →* (Ω F ≃ₐ[M] Ω F) :=
      M.fixingSubgroupEquiv.toMonoidHom.comp (Subgroup.inclusion hMfix.ge)
    have he : Function.Surjective e := fun σ => by
      obtain ⟨⟨τ, hτ⟩, rfl⟩ := M.fixingSubgroupEquiv.surjective σ
      exact ⟨⟨τ, hMfix.le hτ⟩, rfl⟩
    let V : Subgroup H := N.fixingSubgroup.comap e
    have hVidx : V.index = Module.finrank M N := by
      rw [IntermediateField.finrank_eq_fixingSubgroup_index]
      exact Subgroup.index_comap_of_surjective _ he
    have hVmem (σ : H) : σ ∈ V ↔ (σ : Gal(Ω F / F)) ∈ (N.restrictScalars F).fixingSubgroup := by
      rw [IntermediateField.mem_fixingSubgroup_iff]
      exact IntermediateField.mem_fixingSubgroup_iff N (e σ)
    have hVcl : IsClosed (V : Set H) := by
      have : (V : Set H) = Subtype.val ⁻¹' ((N.restrictScalars F).fixingSubgroup : Set _) :=
        Set.ext hVmem
      rw [this]
      exact (InfiniteGalois.fixingSubgroup_isClosed _).preimage continuous_subtype_val
    have : V.FiniteIndex := ⟨hVidx ▸ Module.finrank_pos.ne'⟩
    rw [← hVidx]
    refine not_dvd_index_of_comap_le f hf hfs hP V (V.isOpen_of_isClosed_of_finiteIndex hVcl) ?_
    intro σ hσ
    rw [hVmem, IntermediateField.mem_fixingSubgroup_iff]
    have hle : N ≤ fixedField ((P.comap f).map e) := by
      refine adjoin_le_iff.mpr fun x hx => (mem_fixedField_iff _ _).mpr ?_
      rintro _ ⟨τ, hτ, rfl⟩
      have hxE : x ∈ E := hS ▸ subset_adjoin F _ hx
      exact (mem_fixedField_iff _ _).mp (hE' hxE) τ ⟨τ, hτ, rfl⟩
    exact fun x hx => (mem_fixedField_iff _ _).mp (hle hx) _ ⟨σ, hσ, rfl⟩
  · rintro _ ⟨σ, hσ, rfl⟩ c hc
    let c' : Kbar k F := ⟨c, mem_algebraicClosure_iff.mpr hc⟩
    have hopen : IsOpen (MulAction.stabilizer (GK k F) c' : Set (GK k F)) :=
      stabilizer_isOpen_of_isIntegral c'
    have : CompactSpace (GK k F) := inferInstanceAs (CompactSpace Gal(Kbar k F / k))
    obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hopen (one_mem _)
    let j : P →* GK k F := (H.map (res k F)).subtype.comp P.subtype
    have hj : Continuous j := continuous_subtype_val.comp continuous_subtype_val
    let U' : OpenNormalSubgroup P :=
      { toOpenSubgroup := U.toOpenSubgroup.comap j hj
        isNormal' := inferInstanceAs (U.toSubgroup.comap j).Normal }
    obtain ⟨r, hr⟩ := hP.isProP U' (QuotientGroup.mk ⟨f σ, hσ⟩)
    refine ⟨r, ?_⟩
    have : U'.toSubgroup.Normal := U'.isNormal'
    have h1 : (res k F σ) ^ ℓ ^ r ∈ U.toSubgroup :=
      (QuotientGroup.eq_one_iff (N := U'.toSubgroup) ((⟨f σ, hσ⟩ : P) ^ ℓ ^ r)).mp hr
    have h2 : ((res k F σ) ^ ℓ ^ r) c' = c' := hU h1
    rw [← map_pow] at h2
    have h3 := congrArg Subtype.val h2
    rwa [res_apply_coe] at h3

end SectionConjecture.Standard.SylowRefinement
