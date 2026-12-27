import SectionConjecture.Foundations.AbelJacobiBaseChange
import SectionConjecture.Foundations.CurveNormalModel
import SectionConjecture.Standard.CurveCoverEtale
import SectionConjecture.Standard.NormalModelReducedFibre
import SectionConjecture.Standard.NormalOverDVR

/-!
# Inputs for the base change of a normal model (N7 of the split of S1)

N7 (`SmoothProjCurve.NormalModel.isIntegral_stalkwiseNormal_baseChange`) says that the base change
`𝒳' = 𝒳 ⊗_O O'` of a normal model with reduced special fibre along an extension `O ⊆ O'` of
discrete valuation rings with separable residue extension is integral and normal. Its proof uses
the uniformizer `ϖ` of `O'` rather than that of `O`: whatever the ramification of `O'/O`, the
special fibre of `𝒳'` is `𝒳_s ⊗_κ κ'`, reduced since `𝒳_s` is and `κ'/κ` is separable, and the
generic fibre is the smooth curve `X_{K'}`. This file gives the inputs:

* `isIntegral_stalkwiseNormal_of_flat_of_isReduced`: a flat scheme over a discrete valuation ring
  with integral normal generic fibre and reduced special fibre is integral and normal;
* `NormalModel.isReduced_fibre_residueField`: the special fibre of a normal model all of whose
  components have ramification index `1` is reduced over `κ(O)` itself (the part of N1r that
  needs no perfectness);
* `geometricallyReduced_Spec_map_of_isSeparable`: a finite separable field extension is
  geometrically reduced;
* `stalkwiseNormal_of_isOpenImmersion`: normality passes to open subschemes and along isos.

Searched Mathlib, TauCeti and openai/math. Mathlib has geometric reducedness and its base change
(`GeometricallyReduced`), reducedness of the tensor product with a formally unramified algebra
over a field (`Algebra.FormallyUnramified.isReduced_of_field`), and no normality criterion over a
discrete valuation ring, Serre's criterion or depth; neither have TauCeti or openai/math (whose
`OAI.NumericalDimensionOne.StalkwiseNormal` is only the definition here).
-/

noncomputable section

namespace SectionConjecture

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing
open OAI.NumericalDimensionOne (StalkwiseNormal)
open scoped TensorProduct

/-- Stalkwise normality passes along open immersions, in particular along isomorphisms. -/
theorem stalkwiseNormal_of_isOpenImmersion {X Y : Scheme} (f : X ⟶ Y) [IsOpenImmersion f]
    [StalkwiseNormal Y] : StalkwiseNormal X :=
  ⟨fun x ↦ IsIntegrallyClosed.of_equiv (asIso (f.stalkMap x)).commRingCatIsoToRingEquiv⟩

/-- A finite separable field extension `k'/k` is geometrically reduced: `Ω ⊗_k k'` is reduced for
every field `Ω` over `k`, as it is formally unramified and finite over `Ω`. -/
theorem geometricallyReduced_Spec_map_of_isSeparable {k k' : Type} [Field k] [Field k']
    [Algebra k k'] [FiniteDimensional k k'] [Algebra.IsSeparable k k'] :
    GeometricallyReduced (Spec.map (CommRingCat.ofHom (algebraMap k k'))) := by
  constructor
  intro Ω _ y Z fst snd h
  obtain ⟨ψ, rfl⟩ : ∃ ψ, Spec.map ψ = y := ⟨_, Spec.map_preimage y⟩
  let : Algebra k Ω := ψ.hom.toAlgebra
  have : Algebra.FormallyUnramified k k' := Algebra.FormallyUnramified.of_isSeparable k k'
  have : _root_.IsReduced (Ω ⊗[k] k') := Algebra.FormallyUnramified.isReduced_of_field Ω _
  exact isReduced_of_isOpenImmersion (h.flip.isoPullback ≪≫ pullbackSpecIso k Ω k').hom

/-- (Piece of N7, `NormalModel.isIntegral_stalkwiseNormal_baseChange`.) Let `R` be a discrete
valuation ring with fraction field `L` and residue field `κ`, and `Y → Spec R` a flat morphism. If
the generic fibre `Y ×_R L` is integral and normal and the special fibre `Y ×_R κ` is reduced, then
`Y` is integral and normal.

Proof. Let `ϖ` be a uniformizer; it is a nonzerodivisor on every local ring
`A = 𝒪_{Y,y}` as `Y` is flat. The generic fibre is the open subscheme where `ϖ` is invertible, and
the spectrum of `A[1/ϖ]` is the set of generalizations of `y` in it.
* Integral: `A[1/ϖ] ≠ 0`, so every point generalizes into the irreducible generic fibre, and `Y`
  is its closure; `A ⊆ A[1/ϖ]`, whose localizations at primes are stalks of the generic fibre,
  so `A` is reduced.
* Normal at `y` over the closed point, where `A/ϖA` is the stalk of the special fibre: `A[1/ϖ]`
  is integrally closed, its localizations being stalks of the generic fibre. If `z` in the
  fraction field is integral over `A`, write `z = r/ϖⁿ` with `n` minimal. If `n ≥ 1`, then
  `r/ϖ = ϖⁿ⁻¹z` is integral over `A`, and an equation of integral dependence multiplied by a
  power of `ϖ` gives `rᵏ ∈ ϖA`, so `r ∈ ϖA` as `A/ϖA` is reduced, against minimality.
The Stacks Project, Lemma 37.26.6 (Tag 0C0D), proves the reducedness half for proper `Y` by the
same local argument. Search:
neither Mathlib nor TauCeti nor openai/math has a normality criterion over a discrete valuation
ring. -/
theorem isIntegral_stalkwiseNormal_of_flat_of_isReduced {R : Type} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] (L : Type) [Field L] [Algebra R L] [IsFractionRing R L]
    {Y : Scheme} (f : Y ⟶ Spec (.of R)) [Flat f]
    (hgen : IsIntegral (pullback f (Spec.map (CommRingCat.ofHom (algebraMap R L)))))
    (hnormal : StalkwiseNormal (pullback f (Spec.map (CommRingCat.ofHom (algebraMap R L)))))
    (hred : IsReduced (pullback f (Spec.map (CommRingCat.ofHom (residue R))))) :
    IsIntegral Y ∧ StalkwiseNormal Y := by
  obtain ⟨h₁, h₂⟩ := NormalOverDVR.isIntegral_and_isIntegrallyClosed_stalk L f hgen
    (@StalkwiseNormal.integrallyClosed_stalk _ hnormal) hred
  exact ⟨h₁, ⟨h₂⟩⟩

namespace SmoothProjCurve.NormalModel

variable {K : Type} [Field K] {O : ValuationSubring K} {X : SmoothProjCurve K}
  {F : Type} [Field F] [Algebra K F]

/-- (Piece of N7, `NormalModel.isIntegral_stalkwiseNormal_baseChange`; part of N1r of the split of
S1, #1977.) Let `O` be a discrete valuation ring, `X` a smooth projective curve over its fraction
field `K` with function field `F`, and `𝒳` a normal model of `X` over `O` such that every component
of the special fibre has a valuation `v` with ramification index `1` over `O`: every value of `v` on
`F^×` is a value on `K^×`. Then the special fibre `𝒳 ×_O κ(O)` is reduced.

Proof. At the generic point `ξ` of a component, `𝒪_{𝒳,ξ} = v` and a uniformizer
of `O` is a uniformizer of `v`, so the special fibre is reduced at `ξ` (`R₀`). `𝒳` is normal,
hence `S₂`, and the special fibre is a Cartier divisor in it, so it is `S₁` and has no embedded
points (the quotient of an `S₂` local ring by a nonzerodivisor is `S₁`). Reduced is `R₀` and
`S₁`: The Stacks Project, Lemma 10.157.3 (Tag 031R). Unlike `NormalModel.isReduced_specialFibre`,
this is the fibre over `κ(O)` itself, so no perfectness of `κ(O)` is needed.

Proof: from `NormalModel.isReduced_quotient_of_isOpenImmersion` on an affine cover, since
`S ⊗_O κ(O) = S/ϖ`. -/
theorem isReduced_fibre_residueField [IsDiscreteValuationRing O] (𝒳 : X.NormalModel O)
    (η : SAV.spec K F ⟶ X.toOver) (hη : Flat η.left ∧ Mono η.left)
    (he : ∀ ξ, 𝒳.IsComponentPoint ξ → ∃ v, 𝒳.IsComponentValuation η v ξ ∧
      ∀ x : F, x ≠ 0 → ∃ c : K, v.valuation x = v.valuation (algebraMap K F c)) :
    IsReduced (𝒳.fibre (algebraMap O (ResidueField O))).X := by
  change IsReduced
    (pullback 𝒳.sch.hom (Spec.map (CommRingCat.ofHom (algebraMap O (ResidueField O)))))
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  let 𝒰 := 𝒳.sch.left.affineOpenCover
  apply +allowSynthFailures @IsReduced.of_openCover (𝒰 := 𝒰.openCover.pullback₁ (pullback.fst _ _))
  intro i
  let S : CommRingCat := 𝒰.X i
  let j : Spec (.of S) ⟶ 𝒳.sch.left := 𝒰.f i
  have : IsOpenImmersion j := 𝒰.map_prop i
  let g : CommRingCat.of O ⟶ .of S := Spec.preimage (j ≫ 𝒳.sch.hom)
  let : Algebra O S := g.hom.toAlgebra
  have hj : j ≫ 𝒳.sch.hom = Spec.map (CommRingCat.ofHom (algebraMap O S)) :=
    (Spec.map_preimage _).symm
  have := 𝒳.isReduced_quotient_of_isOpenImmersion j hj η he hϖ
  have e₁ : (S ⊗[O] ResidueField O) ≃+* S ⧸ Ideal.span {algebraMap O S ϖ} :=
    (Algebra.TensorProduct.quotIdealMapEquivTensorQuot S (maximalIdeal O)).symm.toRingEquiv.trans
      (Ideal.quotEquivOfEq (by rw [hϖ.maximalIdeal_eq, Ideal.map_span, Set.image_singleton]))
  have : _root_.IsReduced (S ⊗[O] ResidueField O) := isReduced_of_injective e₁ e₁.injective
  have : IsReduced (Spec (.of (S ⊗[O] ResidueField O))) := inferInstance
  let e : pullback (pullback.fst 𝒳.sch.hom
      (Spec.map (CommRingCat.ofHom (algebraMap O (ResidueField O))))) j ≅
      Spec (.of (S ⊗[O] ResidueField O)) :=
    pullbackSymmetry _ _ ≪≫ pullbackRightPullbackFstIso _ _ _ ≪≫
      pullback.congrHom hj rfl ≪≫ pullbackSpecIso O S (ResidueField O)
  exact (isReduced_of_isOpenImmersion e.hom :)

end SmoothProjCurve.NormalModel

end SectionConjecture
