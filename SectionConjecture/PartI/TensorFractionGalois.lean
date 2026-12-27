import SectionConjecture.PartI.AbelPushforward

/-!
# Galois groups acting on `Frac(k ⊗_K E)`

A step of `CoverTower.exists_isFractionRing_zQuotient_centre` (`LevelCoverZQuotient.lean`; draft
§5, splitglobal.tex l.174–183). For a field `k` over `K` and a field `E` over `K`, `Aut(E/K)` acts
on the fraction field `M` of `k ⊗_K E` through the second factor (`tensorFractionAut`). For a
finite Galois extension `E / B` over `K`, the fraction field of `k ⊗_K B` is the field of
invariants of `Gal(E/B)` in `M` (Artin's theorem), so any field `L` with an embedding `L → M` onto
these invariants is a fraction field of `k ⊗_K B` (`exists_isFractionRing_of_range_eq`).
-/

noncomputable section

namespace SectionConjecture

open scoped TensorProduct

variable {K k E M : Type} [Field K] [Field k] [Algebra K k] [Field E] [Algebra K E]
  [Field M] [Algebra k M] [Algebra (k ⊗[K] E) M] [IsScalarTower k (k ⊗[K] E) M]
  [IsFractionRing (k ⊗[K] E) M]

variable (k M) in
/-- **The action of `Aut(E/K)` on the fraction field `M` of `k ⊗_K E`**, through the second
factor. -/
def tensorFractionAut (δ : E ≃ₐ[K] E) : M ≃ₐ[k] M :=
  IsFractionRing.algEquivOfAlgEquiv (Algebra.TensorProduct.congr (AlgEquiv.refl : k ≃ₐ[k] k) δ)

/-- On `k ⊗_K E ⊆ M`, `tensorFractionAut δ` is `id ⊗ δ`. -/
theorem tensorFractionAut_algebraMap (δ : E ≃ₐ[K] E) (z : k ⊗[K] E) :
    tensorFractionAut k M δ (algebraMap (k ⊗[K] E) M z) =
      algebraMap (k ⊗[K] E) M (Algebra.TensorProduct.congr (AlgEquiv.refl : k ≃ₐ[k] k) δ z) :=
  IsFractionRing.algEquivOfAlgEquiv_algebraMap _ z

/-- `tensorFractionAut δ` extends `δ` on `E ⊆ M`. -/
theorem tensorFractionAut_inc (δ : E ≃ₐ[K] E) (x : E) :
    tensorFractionAut k M δ (ConstantExtension.inc (K := K) k M x) =
      ConstantExtension.inc (K := K) k M (δ x) :=
  (tensorFractionAut_algebraMap δ _).trans rfl

open AlgebraicGeometry CategoryTheory in
/-- **`tensorFractionAut` moves the generic point of `X_k` by the base change**: if
`δ ∈ Aut(E/K)` moves the generic point `η : Spec E → X` by `g` (`η ∘ Spec δ = g ∘ η`), then
`tensorFractionAut δ` moves the generic point of `X_k` (`ConstantExtension.tensorGenericPoint`) by
`g_k`. Both sides are compared in `X` (`ConstantExtension.tensorGenericPoint_left_fst`), where
`tensorFractionAut δ` extends `δ`, and over `Spec k`. -/
theorem specMap_tensorFractionAut_tensorGenericPoint {X : SmoothProjCurve K}
    (η : SAV.spec K E ⟶ X.toOver) (δ : E ≃ₐ[K] E) {g : X.toOver ⟶ X.toOver}
    (h : SAV.specMap δ.toAlgHom ≫ η = η ≫ g) :
    SAV.specMap (tensorFractionAut k M δ).toAlgHom ≫
        ConstantExtension.tensorGenericPoint (k := k) (L := M) η =
      ConstantExtension.tensorGenericPoint η ≫ (baseChangeOver K k).map g := by
  ext1
  apply bc_ext (L := k)
  · have h₁ := ConstantExtension.tensorGenericPoint_left_fst (k := k) (L := M) η
    have h₂ : Spec.map (CommRingCat.ofHom (ConstantExtension.inc (K := K) k M)) ≫
        (SAV.specMap δ.toAlgHom).left = (SAV.specMap (tensorFractionAut k M δ).toAlgHom).left ≫
          Spec.map (CommRingCat.ofHom (ConstantExtension.inc (K := K) k M)) := by
      have e₁ : (SAV.specMap δ.toAlgHom).left =
          Spec.map (CommRingCat.ofHom δ.toAlgHom.toRingHom) := rfl
      have e₂ : (SAV.specMap (tensorFractionAut k M δ).toAlgHom).left =
          Spec.map (CommRingCat.ofHom (tensorFractionAut k M δ).toAlgHom.toRingHom) := rfl
      rw [e₁, e₂, ← Spec.map_comp, ← Spec.map_comp]
      congr 1
      ext x
      exact (tensorFractionAut_inc δ x).symm
    change (SAV.specMap (tensorFractionAut k M δ).toAlgHom).left ≫
        (ConstantExtension.tensorGenericPoint (k := k) (L := M) η).left ≫ bcFst k X.toOver =
      (ConstantExtension.tensorGenericPoint (k := k) (L := M) η).left ≫
        ((baseChangeOver K k).map g).left ≫ bcFst k X.toOver
    rw [bcFst_map]
    change _ ≫ (ConstantExtension.tensorGenericPoint (k := k) (L := M) η).left ≫
        Limits.pullback.fst X.toOver.hom (SAV.spec K k).hom =
      (ConstantExtension.tensorGenericPoint (k := k) (L := M) η).left ≫
        Limits.pullback.fst X.toOver.hom (SAV.spec K k).hom ≫ g.left
    rw [reassoc_of% h₁, h₁, ← Over.comp_left _ _ _ η g, ← h, Over.comp_left,
      reassoc_of% h₂]
  · exact (Over.w _).trans (Over.w _).symm

variable {B : Type} [Field B] [Algebra K B] [Algebra B E] [IsScalarTower K B E]

/-- **A field embedded in `Frac(k ⊗_K E)` onto the invariants of `Gal(E/B)` is a fraction field of
`k ⊗_K B`.** Let `E / B` be finite Galois, over `K`, and `β : L → M` an embedding over `k` into the
fraction field `M` of `k ⊗_K E` whose image is the field of invariants of `Gal(E/B)` acting on the
second factor. Then `L` is a fraction field of `k ⊗_K B`, compatibly with `β` and
`k ⊗_K B → k ⊗_K E`.

The fraction field `W` of `k ⊗_K B` embeds in `M` (`fractionAlgebra`) with
`[M : W] = [E : B]` (`finrank_fractionAlgebra`), and `Gal(E/B)` acts on `M` over `W`, faithfully
since `E → k ⊗_K E` is injective. So `M / W` is Galois with group `Gal(E/B)`, as
`#Gal(E/B) = [E : B]`, and `W` is the field of invariants (E. Artin; S. Lang, *Algebra*,
Graduate Texts in Mathematics 211, Springer, 2002, Ch. VI, Theorem 1.8); that is, `W` and `L` have
the same image in `M`. -/
theorem exists_isFractionRing_of_range_eq [FiniteDimensional B E] [IsGalois B E] {L : Type}
    [Field L] [Algebra k L] (β : L →ₐ[k] M)
    (hβ : ∀ x, x ∈ Set.range β ↔
      ∀ δ : E ≃ₐ[B] E, tensorFractionAut k M (δ.restrictScalars K) x = x) :
    ∃ (_ : Algebra (k ⊗[K] B) L), IsScalarTower k (k ⊗[K] B) L ∧
      IsFractionRing (k ⊗[K] B) L ∧
      ∀ z, β (algebraMap (k ⊗[K] B) L z) =
        algebraMap (k ⊗[K] E) M (tensorInclusion K k B E z) := by
  classical
  -- `k ⊗_K B` is a domain, with fraction field `W ⊆ M`.
  have hinc : Function.Injective
      ((algebraMap (k ⊗[K] E) M).comp (tensorInclusion K k B E).toRingHom) :=
    (IsFractionRing.injective (k ⊗[K] E) M).comp tensorInclusion_injective
  have : IsDomain (k ⊗[K] B) := Function.Injective.isDomain _ hinc
  let W := FractionRing (k ⊗[K] B)
  let _ : Algebra W M := fractionAlgebra K k B E W M
  have hWM (z : k ⊗[K] B) : algebraMap W M (algebraMap (k ⊗[K] B) W z) =
      algebraMap (k ⊗[K] E) M (tensorInclusion K k B E z) :=
    fractionAlgebra_algebraMap z
  have : IsScalarTower k W M := fractionAlgebra_isScalarTower
  have hrank : Module.finrank W M = Module.finrank B E := finrank_fractionAlgebra
  have : FiniteDimensional W M :=
    Module.finite_of_finrank_pos (by rw [hrank]; exact Module.finrank_pos)
  -- `Gal(E/B)` acts on `M` over `W`.
  have hδ (δ : E ≃ₐ[B] E) :
      ((Algebra.TensorProduct.congr (AlgEquiv.refl : k ≃ₐ[k] k) (δ.restrictScalars K)).toAlgHom.comp
        (tensorInclusion K k B E)) = tensorInclusion K k B E := by
    apply Algebra.TensorProduct.ext'
    intro a b
    change Algebra.TensorProduct.congr (AlgEquiv.refl : k ≃ₐ[k] k) (δ.restrictScalars K)
      (a ⊗ₜ algebraMap B E b) = a ⊗ₜ algebraMap B E b
    rw [Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul]
    exact congrArg (a ⊗ₜ ·) (δ.commutes b)
  have hfixW (δ : E ≃ₐ[B] E) (w : W) :
      tensorFractionAut k M (δ.restrictScalars K) (algebraMap W M w) = algebraMap W M w := by
    have h : ((tensorFractionAut k M (δ.restrictScalars K)).toRingHom.comp (algebraMap W M)) =
        algebraMap W M := by
      refine IsLocalization.ringHom_ext (nonZeroDivisors (k ⊗[K] B)) (RingHom.ext fun z ↦ ?_)
      change tensorFractionAut k M (δ.restrictScalars K)
          (algebraMap W M (algebraMap (k ⊗[K] B) W z)) =
        algebraMap W M (algebraMap (k ⊗[K] B) W z)
      rw [hWM, tensorFractionAut_algebraMap]
      exact congrArg (algebraMap (k ⊗[K] E) M) (DFunLike.congr_fun (hδ δ) z)
    exact DFunLike.congr_fun h w
  let ρ (δ : E ≃ₐ[B] E) : M ≃ₐ[W] M :=
    { tensorFractionAut k M (δ.restrictScalars K) with commutes' := hfixW δ }
  have hρ : Function.Injective ρ := by
    intro δ δ' h
    ext e
    have h' := AlgEquiv.congr_fun h (algebraMap (k ⊗[K] E) M (1 ⊗ₜ e))
    change tensorFractionAut k M (δ.restrictScalars K) (algebraMap (k ⊗[K] E) M (1 ⊗ₜ e)) =
      tensorFractionAut k M (δ'.restrictScalars K) (algebraMap (k ⊗[K] E) M (1 ⊗ₜ e)) at h'
    rw [tensorFractionAut_algebraMap, tensorFractionAut_algebraMap,
      Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.congr_apply,
      Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul] at h'
    exact Algebra.TensorProduct.includeRight_injective (A := k) (algebraMap K k).injective
      (IsFractionRing.injective (k ⊗[K] E) M h')
  -- `M / W` is Galois with group `Gal(E/B)`.
  have hcard : Nat.card (M ≃ₐ[W] M) = Module.finrank W M := by
    refine le_antisymm (by rw [Nat.card_eq_fintype_card]; exact AlgEquiv.card_le) ?_
    rw [hrank, ← IsGalois.card_aut_eq_finrank]
    exact Nat.card_le_card_of_injective ρ hρ
  have : IsGalois W M := IsGalois.of_card_aut_eq_finrank W M hcard
  have hρs : Function.Surjective ρ := by
    have : Finite (E ≃ₐ[B] E) := inferInstance
    refine (hρ.bijective_of_nat_card_le ?_).2
    rw [hcard, hrank, IsGalois.card_aut_eq_finrank]
  have hsets : Set.range β = Set.range (algebraMap W M) := by
    ext x
    rw [hβ, IsGalois.mem_range_algebraMap_iff_fixed]
    refine ⟨fun hx σ ↦ ?_, fun hx δ ↦ hx (ρ δ)⟩
    obtain ⟨δ, rfl⟩ := hρs σ
    exact hx δ
  -- The identification of `W` with `L`.
  have hsub : (algebraMap W M).fieldRange = β.toRingHom.fieldRange :=
    SetLike.coe_injective (by
      change Set.range (algebraMap W M) = Set.range β
      exact hsets.symm)
  let e : W ≃+* L := (algebraMap W M).rangeRestrictFieldEquiv.trans
    ((RingEquiv.subfieldCongr hsub).trans β.toRingHom.rangeRestrictFieldEquiv.symm)
  have he (w : W) : β (e w) = algebraMap W M w := by
    change β.toRingHom (β.toRingHom.rangeRestrictFieldEquiv.symm _) = _
    rw [RingHom.rangeRestrictFieldEquiv_apply_symm_apply]
    rfl
  let _ : Algebra (k ⊗[K] B) L := (e.toRingHom.comp (algebraMap (k ⊗[K] B) W)).toAlgebra
  have hβL (z : k ⊗[K] B) : β (algebraMap (k ⊗[K] B) L z) =
      algebraMap (k ⊗[K] E) M (tensorInclusion K k B E z) := (he _).trans (hWM z)
  have : IsScalarTower k (k ⊗[K] B) L := IsScalarTower.of_algebraMap_eq fun c ↦ by
    apply β.toRingHom.injective
    change β (algebraMap k L c) = β (algebraMap (k ⊗[K] B) L (algebraMap k (k ⊗[K] B) c))
    rw [hβL, β.commutes, AlgHom.commutes, IsScalarTower.algebraMap_apply k (k ⊗[K] E) M]
  let e' : W ≃ₐ[k ⊗[K] B] L := { e with commutes' := fun _ ↦ rfl }
  exact ⟨_, this, IsLocalization.isLocalization_of_algEquiv (nonZeroDivisors (k ⊗[K] B)) e',
    hβL⟩

end SectionConjecture
