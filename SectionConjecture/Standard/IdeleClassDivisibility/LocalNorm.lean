import SectionConjecture.Ported.TauCeti.FieldTheory.AbsoluteGaloisGroupMap
import SectionConjecture.Ported.TauCeti.ClassFieldTheory.Brauer.RootsOfUnity

/-!
# Sums of conjugates as local norms

Let `τ : Kˢ → Fˢ` be an embedding of separable closures over a field extension `F/K`, and let
`L = K(ε)` be a finite Galois extension of `K` inside `Kˢ`. If all elements of `Gal(L/K)` are
restrictions of elements `g_σ` of `Gal(Fˢ/F)`, then the sum of the conjugates `g_σ t` of a unit `t`
fixed by the elements that fix `L` is a norm from `F(τ ε)` (`exists_mem_normGroup_sum_smul`).
-/

noncomputable section

namespace SectionConjecture.Standard

open IntermediateField TauCeti

variable {K F : Type} [Field K] [CharZero K] [Field F] [CharZero F] [Algebra K F]
  (τ : SeparableClosure K →ₐ[K] SeparableClosure F) (ε : SeparableClosure K)

omit [CharZero K] [CharZero F] in
/-- An element of `Gal(Fˢ/F)` fixes `τ ε` exactly when its image in `Gal(Kˢ/K)` fixes `K(ε)`. -/
theorem mem_fixingSubgroup_adjoin_iff (g : AbsoluteGaloisGroup F) :
    g ∈ F⟮τ ε⟯.fixingSubgroup ↔ absoluteGaloisGroupMap τ g ∈ K⟮ε⟯.fixingSubgroup := by
  have h1 (E Ω : Type) [Field E] [Field Ω] [Algebra E Ω] (x : Ω) (h : Gal(Ω/E)) :
      h ∈ E⟮x⟯.fixingSubgroup ↔ h x = x := by
    refine ⟨fun hh ↦ (IntermediateField.mem_fixingSubgroup_iff _ _).1 hh x
      (mem_adjoin_simple_self E x), fun hh ↦ ?_⟩
    have hle : E⟮x⟯ ≤ fixedField (Subgroup.zpowers h) := by
      rw [adjoin_simple_le_iff, IntermediateField.mem_fixedField_iff]
      intro k hk
      have : Subgroup.zpowers h ≤ MulAction.stabilizer Gal(Ω/E) x := by
        rw [Subgroup.zpowers_le]
        exact hh
      exact this hk
    exact (IntermediateField.le_iff_le _ _).1 hle (Subgroup.mem_zpowers h)
  rw [h1, h1, ← absoluteGaloisGroupMap_commutes]
  exact τ.injective.eq_iff

/-- The sum of the conjugates `g_σ t` of a unit `t` fixed by the elements of `Gal(Fˢ/F)` that fix
`K(ε)` is a norm from `F(τ ε)`. -/
theorem exists_mem_normGroup_sum_smul [FiniteDimensional K K⟮ε⟯] [IsGalois K K⟮ε⟯]
    [FiniteDimensional F F⟮τ ε⟯]
    (g : Gal(K⟮ε⟯/K) → AbsoluteGaloisGroup F)
    (hg : ∀ σ (x : K⟮ε⟯), absoluteGaloisGroupMap τ (g σ) x = σ x) (t : UnitsCoeff F)
    (ht : ∀ h : AbsoluteGaloisGroup F,
      absoluteGaloisGroupMap τ h ∈ K⟮ε⟯.fixingSubgroup → h • t = t) :
    ∃ y ∈ normGroup F F⟮τ ε⟯,
      ∑ σ, g σ • t = .ofMul (Units.map (algebraMap F (SeparableClosure F)).toMonoidHom y) := by
  let M : IntermediateField F (SeparableClosure F) := F⟮τ ε⟯
  have hM : M.fixingSubgroup =
      K⟮ε⟯.fixingSubgroup.comap (absoluteGaloisGroupMap τ).toMonoidHom :=
    Subgroup.ext fun h ↦ mem_fixingSubgroup_adjoin_iff τ ε h
  have hn : M.fixingSubgroup.Normal := by
    have : K⟮ε⟯.fixingSubgroup.Normal := (InfiniteGalois.normal_iff_isGalois _).2 inferInstance
    rw [hM]
    infer_instance
  have hG : IsGalois F M := (InfiniteGalois.normal_iff_isGalois _).1 hn
  have htM : ((t.toMul : (SeparableClosure F)ˣ) : SeparableClosure F) ∈ M := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup M, IntermediateField.mem_fixedField_iff]
    exact fun h hh ↦ congrArg (fun β : UnitsCoeff F ↦
      ((β.toMul : (SeparableClosure F)ˣ) : SeparableClosure F))
        (ht h ((mem_fixingSubgroup_adjoin_iff τ ε h).1 hh))
  let u : Mˣ := Units.mk0 ⟨_, htM⟩ fun h0 ↦ t.toMul.ne_zero (congrArg Subtype.val h0)
  let r (σ : Gal(K⟮ε⟯/K)) : Gal(M/F) := (g σ).restrictNormal M
  have hr (σ : Gal(K⟮ε⟯/K)) (x : M) : ((r σ x : M) : SeparableClosure F) = g σ x :=
    (g σ).restrictNormal_commutes M x
  have hbij : Function.Bijective r := by
    have key (σ : Gal(K⟮ε⟯/K)) : g σ (τ ε) = τ (σ ⟨ε, mem_adjoin_simple_self K ε⟩) := by
      rw [← absoluteGaloisGroupMap_commutes]
      exact congrArg τ (hg σ ⟨ε, mem_adjoin_simple_self K ε⟩)
    have hext (σ σ' : Gal(K⟮ε⟯/K)) (h : σ ⟨ε, mem_adjoin_simple_self K ε⟩ =
        σ' ⟨ε, mem_adjoin_simple_self K ε⟩) : σ = σ' := by
      have : (σ : K⟮ε⟯ →ₐ[K] K⟮ε⟯) = σ' := by
        apply (adjoin.powerBasis (Algebra.IsIntegral.isIntegral (R := K) ε)).algHom_ext
        rw [adjoin.powerBasis_gen]
        exact h
      exact AlgEquiv.ext fun x ↦ DFunLike.congr_fun this x
    constructor
    · intro σ σ' h
      apply hext
      have h1 := congrArg (fun q : Gal(M/F) ↦
        ((q ⟨τ ε, mem_adjoin_simple_self F (τ ε)⟩ : M) : SeparableClosure F)) h
      simp only [hr] at h1
      rw [key, key] at h1
      exact Subtype.ext (τ.injective h1)
    · intro q
      obtain ⟨h, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (K₁ := M) (SeparableClosure F) q
      let σ : Gal(K⟮ε⟯/K) := (absoluteGaloisGroupMap τ h).restrictNormal K⟮ε⟯
      refine ⟨σ, ?_⟩
      have h1 : (g σ) (τ ε) = h (τ ε) := by
        rw [key, ← absoluteGaloisGroupMap_commutes]
        exact congrArg τ ((absoluteGaloisGroupMap τ h).restrictNormal_commutes K⟮ε⟯ _)
      have : (r σ : M →ₐ[F] M) = (AlgEquiv.restrictNormalHom M h : Gal(M/F)) := by
        apply (adjoin.powerBasis (Algebra.IsIntegral.isIntegral (R := F) (τ ε))).algHom_ext
        rw [adjoin.powerBasis_gen]
        exact Subtype.ext ((hr σ _).trans (h1.trans
          (h.restrictNormal_commutes M (AdjoinSimple.gen F (τ ε))).symm))
      exact AlgEquiv.ext fun x ↦ DFunLike.congr_fun this x
  refine ⟨Units.map (Algebra.norm F) u, ⟨u, rfl⟩, ?_⟩
  apply Additive.toMul.injective
  apply Units.ext
  change _ = algebraMap F (SeparableClosure F) (Algebra.norm F (u : M))
  rw [IsScalarTower.algebraMap_apply F M (SeparableClosure F), Algebra.norm_eq_prod_automorphisms,
    map_prod, toMul_sum, Units.coe_prod]
  exact Fintype.prod_bijective r hbij _ _ fun σ ↦ (hr σ u).symm

end SectionConjecture.Standard
