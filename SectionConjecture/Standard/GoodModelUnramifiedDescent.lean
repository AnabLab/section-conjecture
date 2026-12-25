import SectionConjecture.PartI.SplitSpecialFibre
import SectionConjecture.AbelianVarieties.GoodReductionHom
import SectionConjecture.Foundations.FundamentalInequality

/-!
# Good models descend along unramified extensions, with their special fibres

The descent step of S1 (#1977, `Standard.exists_goodModel_specialFibre_splitting`, step 6 of
the route by normal models): S1 is first proved over the valuation ring of the strictly henselian
unramified extension `T = E^{ur}` of `E`, where the normal model of the curve has a section
through its smooth locus. This file states that the good model over `O_T` descends to the
henselian `O_E`, with the same geometric special fibre, compatibly with the extensions of
endomorphisms. It replaces the descent along `hasGoodReduction_of_baseChange_le_fixedField` for
non-Galois `L`, which fails without henselianity (riccardobrasca, roed-math on #2175).
-/

noncomputable section

namespace SectionConjecture.Standard

open AlgebraicGeometry CategoryTheory Limits IsLocalRing TauCeti TauCeti.AlgebraicGeometry
open scoped MonObj CategoryTheory.Obj

/-- **Standard result.** (Descent step of the split of S1, #1977.) Let `O_E ⊆ E` be a henselian
discrete valuation ring, `T` an algebraic extension of `E` and `O_T ⊆ T` a discrete valuation ring over
`O_E` that is unramified: every value on `T^×` is a value on `E^×`, and the residue extension is
separable. Let `A` be an abelian variety over `E` such that `A_T` has a good model `𝒜_T` over
`O_T`, and `ρ : O_T → κ̄_E` a geometric point over the special point of `O_E`. Then `A` has a good
model `𝒜` over `O_E`, with an isomorphism `θ` of group schemes from its geometric special fibre
`𝒜₀` to the fibre of `𝒜_T` at `ρ`, and `θ` intertwines the extensions of every endomorphism `f`
of `A` to `𝒜` and of `f_T` to `𝒜_T`.

Proof in the literature.
* Good reduction descends. Embed `T` into an algebraic closure `Ω` of `E`, and let `W` be a
  valuation ring of `Ω` over `O_T`. As `O_E` is henselian, `W` is the only extension of `O_E`,
  the inertia field of `W` is Galois over `E`, and it contains every subextension that is
  unramified with separable residue extension, such as `T` (J.-P. Serre, *Local Fields*,
  Springer GTM 67, 1979, I, §7, and III, §5). So
  `hasGoodReduction_of_baseChange_le_fixedField` applies (étale descent along a Galois
  extension: S. Bosch, W. Lütkebohmert, M. Raynaud, *Néron Models*, Springer, 1990, §6.1,
  Theorem 7, and §7.2, Theorem 1).
* `𝒜 ⊗ O_T` and `𝒜_T` are good models of `A_T`, so they are isomorphic, compatibly with the
  generic fibres, by the uniqueness of extensions (`GoodModel.existsUnique_isExtension`). `θ` is
  the fibre of this isomorphism at `ρ`, composed with the isomorphism of pullbacks along
  `Spec κ̄_E → Spec O_T → Spec O_E`.
* The extensions of `f` to `𝒜` and of `f_T` to `𝒜_T` agree on `𝒜 ⊗ O_T` by the same uniqueness.

Searched Mathlib, TauCeti and openai/math: openai/math has the uniqueness of extensions
(`neron_extension_of_abelian_hom`); none has the descent of abelian schemes. -/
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
  sorry

end SectionConjecture.Standard
