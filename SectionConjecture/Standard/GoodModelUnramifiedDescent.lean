import SectionConjecture.PartI.SplitSpecialFibre
import SectionConjecture.AbelianVarieties.GoodModelBaseChangeExtension
import SectionConjecture.AbelianVarieties.GoodReductionHom
import SectionConjecture.Standard.GoodReductionUnramified
import SectionConjecture.Foundations.FundamentalInequality

/-!
# Good models descend along unramified extensions, with their special fibres

The descent step of S1 (#1977, `Standard.exists_goodModel_specialFibre_splitting`, step 6 of
the route by normal models): S1 is first proved over the valuation ring of the strictly henselian
unramified extension `T = E^{ur}` of `E`, where the normal model of the curve has a section
through its smooth locus. This file states that the good model over `O_T` descends to the
henselian `O_E`, with the same geometric special fibre, compatibly with the extensions of
endomorphisms. The good model over `O_E` comes from `hasGoodReduction_of_unramified`, which
descends along `hasGoodReduction_of_baseChange_le_fixedField` without henselianity: the inertia
group fixes `T` (`fieldRange_le_fixedField_inertia_of_unramified`). What fails without
henselianity is the passage to the Galois closure of `T`, which can ramify: `ℚ(α)` with
`α³ = α + 1` is unramified over `ℤ_(23)` at the place where `α ≡ 3`, but its Galois closure
contains `√-23` (riccardobrasca, roed-math on #2175).
-/

noncomputable section

namespace SectionConjecture.Standard

open AlgebraicGeometry CategoryTheory Limits IsLocalRing TauCeti TauCeti.AlgebraicGeometry
open scoped MonObj CategoryTheory.Obj

/-- **Standard result.** (Descent step of the split of S1, #1977.) Let `O_E ⊆ E` be a henselian
discrete valuation ring, `T` an algebraic extension of `E` and `O_T ⊆ T` a discrete valuation ring
over `O_E` that is unramified: every value on `T^×` is a value on `E^×`, and the residue extension
is separable. Let `A` be an abelian variety over `E` such that `A_T` has a good model `𝒜_T` over
`O_T`, and `ρ : O_T → κ̄_E` a geometric point over the special point of `O_E`. Then `A` has a good
model `𝒜` over `O_E`, with an isomorphism `θ` of group schemes from its geometric special fibre `𝒜₀`
to the fibre of `𝒜_T` at `ρ`, and `θ` intertwines the extensions of every endomorphism `f` of `A` to
`𝒜` and of `f_T` to `𝒜_T`.

Proof in the literature.
* Good reduction descends. Embed `T` into an algebraic closure `Ω` of `E`, and let `W` be a
  valuation ring of `Ω` over `O_T`. The inertia group of `W` over `E` fixes `T`, as `T` is
  unramified over `E` with separable residue extension (J.-P. Serre, *Local Fields*, Springer
  GTM 67, 1979, I, §7, Propositions 21 a) and 22 a);
  `fieldRange_le_fixedField_inertia_of_unramified`). So
  `hasGoodReduction_of_baseChange_le_fixedField` applies (étale descent along a Galois
  extension: S. Bosch, W. Lütkebohmert, M. Raynaud, *Néron Models*, Springer, 1990, §6.1,
  Theorem 7, and §7.2, Theorem 1).
* `𝒜 ⊗ O_T` and `𝒜_T` are good models of `A_T`, so they are isomorphic, compatibly with the
  generic fibres, by the uniqueness of extensions (`GoodModel.existsUnique_isExtension`). `θ` is
  the fibre of this isomorphism at `ρ`, composed with the isomorphism of pullbacks along
  `Spec κ̄_E → Spec O_T → Spec O_E`.
* The extensions of `f` to `𝒜` and of `f_T` to `𝒜_T` agree on `𝒜 ⊗ O_T` by the same uniqueness.

Searched Mathlib, TauCeti and openai/math: openai/math has the uniqueness of extensions
(`neron_extension_of_abelian_hom`); none has the descent of abelian schemes.

Proof: from `hasGoodReduction_of_unramified`, `SAV.AbVar.GoodModel.exists_iso`,
`SAVGoodModel.isExtension_baseChange` and `SAVGoodModel.pullbackCompIso_naturality_of_heq`. -/
theorem exists_goodModel_specialFibreIso_of_unramified {E T : Type} [Field E] [Field T]
    [Algebra E T] [Algebra.IsAlgebraic E T] {OE : ValuationSubring E} {OT : ValuationSubring T}
    [IsDiscreteValuationRing OE] [HenselianLocalRing OE] [IsDiscreteValuationRing OT]
    (hT : OT.comap (algebraMap E T) = OE)
    (hun : ∀ t : T, t ≠ 0 → ∃ c : E, OT.valuation t = OT.valuation (algebraMap E T c))
    (hsep : letI := FundamentalInequality.residueAlgebra hT
      Algebra.IsSeparable (ResidueField OE) (ResidueField OT))
    {A : AbelianVariety E} (𝒜T : (ofTC (A.baseChange T)).GoodModel OT)
    (ρ : OT →+* AlgebraicClosure (ResidueField OE))
    (hρ : ρ.comp (integralMap hT) = specialGeometric OE) :
    ∃ (𝒜 : (ofTC A).GoodModel OE)
      (θ : 𝒜.specialFibre ≅ (Over.pullback (Spec.map (CommRingCat.ofHom ρ))).obj 𝒜T.sch),
      IsMonHom θ.hom ∧ ∀ (f : A ⟶ A) (F : 𝒜.sch ⟶ 𝒜.sch) (FT : 𝒜T.sch ⟶ 𝒜T.sch),
        𝒜.IsExtension 𝒜 f F → 𝒜T.IsExtension 𝒜T (AbelianVariety.Hom.baseChange f T) FT →
        (Over.pullback (specialPoint OE)).map F ≫ θ.hom =
          θ.hom ≫ (Over.pullback (Spec.map (CommRingCat.ofHom ρ))).map FT := by
  obtain ⟨𝒜⟩ := hasGoodReduction_of_unramified hT hun hsep ⟨𝒜T⟩
  -- `𝒜 ⊗ O_T` and `𝒜_T` are good models of `A_T`, so they are isomorphic.
  let 𝒜' := SAVGoodModel.baseChange 𝒜 (algebraMap E T) hT (ofTC (A.baseChange T))
    (SAVGoodModel.ofTCBaseChangeIso A T)
  obtain ⟨u, hu, hugen⟩ := 𝒜'.exists_iso 𝒜T
  have hux : 𝒜'.IsExtension 𝒜T (𝟙 (A.baseChange T)) u.hom := by
    refine ⟨hu, ?_⟩
    rw [hugen, Category.assoc, Iso.inv_hom_id, Category.comp_id, ofTCHom,
      AbelianVariety.Hom.toOverHom_id]
    exact (Category.comp_id _).symm
  -- `θ` is the fibre of `u` at `ρ`, after `Spec κ̄_E → Spec O_T → Spec O_E`.
  have hsp : specialPoint OE = Spec.map (CommRingCat.ofHom ρ) ≫
      Spec.map (CommRingCat.ofHom
        (SmoothProjCurve.GoodModel.comapRingHom (algebraMap E T) hT)) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun g => Spec.map (CommRingCat.ofHom g)) hρ.symm
  -- `θ` is kept opaque: the kernel is slow to check the square below with `θ` unfolded.
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = SAVGoodModel.pullbackCompIso hsp 𝒜.sch u := ⟨_, rfl⟩
  have hθm : IsMonHom θ.hom :=
    hθ ▸ @SAVGoodModel.isMonHom_pullbackCompIso _ _ _ _ _ _ hsp 𝒜.sch _ _ _ u hu
  refine ⟨𝒜, θ, hθm, fun f F FT hF hFT => ?_⟩
  -- The extensions of `f_T` to `𝒜 ⊗ O_T` and to `𝒜_T` correspond under `u`.
  have h₁ := (SAVGoodModel.isExtension_baseChange hF (algebraMap E T) hT
    (SAVGoodModel.ofTCBaseChangeIso A T) (SAVGoodModel.ofTCBaseChangeIso A T) _
    (SAVGoodModel.pullback_map_ofTCHom_comp_ofTCBaseChangeIso f T)).comp hux
  have h₂ := hux.comp hFT
  rw [Category.comp_id] at h₁
  rw [Category.id_comp] at h₂
  have key := SAVGoodModel.pullbackCompIso_naturality_of_heq hsp u u F FT (P₁ := 𝒜'.sch)
    (P₂ := 𝒜'.sch) rfl rfl _ HEq.rfl u HEq.rfl u HEq.rfl (h₁.unique h₂)
  rw [← hθ] at key
  exact key

end SectionConjecture.Standard
