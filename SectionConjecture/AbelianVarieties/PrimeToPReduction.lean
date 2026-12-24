import SectionConjecture.AbelianVarieties.GoodReduction
import OAI.AlgebraicGeometry.AbelianScheme.TorsionQuotient.Etale
import Mathlib.AlgebraicGeometry.Stalk

/-!
# Reduction is injective on torsion of invertible order

Draft §2, `intnorms.tex` l.24–26 ("injectivity of specialization on prime-to-`p` torsion"). Let
`𝒜` be a good model of `A` over a valuation subring `O`, and `W` a valuation subring of a field
`Ω` lying over `O`. If `m` is a unit of `O`, a point of `A(Ω)` killed by `m` whose reduction is
`0` is `0` (`GoodModel.eq_zero_of_nsmul_eq_zero_of_reduction_eq_zero`).

Multiplication by `m` on `𝒜` is étale (openai/math's `TorsionEtale.power_etale`), so its
diagonal is an open immersion. Two `W`-points with the same image under `[m]` and the same
reduction then agree: the open set where they agree contains the closed point of `Spec W`
(`eq_of_comp_eq_of_residue_comp_eq`).
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped MonObj

namespace SectionConjecture.AV

universe u

/-- Two morphisms from the spectrum of a local ring `R` that agree on its residue field and
have the same composite with a formally unramified morphism locally of finite type are
equal. -/
theorem eq_of_comp_eq_of_residue_comp_eq {X Y : Scheme.{u}} (f : X ⟶ Y) [FormallyUnramified f]
    [LocallyOfFiniteType f] {R : Type u} [CommRing R] [IsLocalRing R] {s t : Spec (.of R) ⟶ X}
    (h : s ≫ f = t ≫ f)
    (hr : Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)) ≫ s =
      Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)) ≫ t) : s = t := by
  let P := pullback.lift s t h
  let r₀ := Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))
  have hr₀ : r₀ ≫ P = (r₀ ≫ s) ≫ pullback.diagonal f := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, pullback.lift_fst, pullback.diagonal_fst,
        Category.comp_id]
    · rw [Category.assoc, Category.assoc, pullback.lift_snd, pullback.diagonal_snd,
        Category.comp_id, hr]
  have : IsLocalHom (CommRingCat.ofHom (IsLocalRing.residue R)).hom :=
    inferInstanceAs (IsLocalHom (IsLocalRing.residue R))
  have hmem : P (IsLocalRing.closedPoint R) ∈ (pullback.diagonal f).opensRange := by
    have hc : r₀ (IsLocalRing.closedPoint (IsLocalRing.ResidueField R)) =
        IsLocalRing.closedPoint R := Spec_closedPoint
    rw [← hc]
    change (r₀ ≫ P) _ ∈ _
    rw [hr₀]
    exact ⟨_, rfl⟩
  have htop := Scheme.preimage_eq_top_of_closedPoint_mem P hmem
  have hrange : Set.range P ⊆ Set.range (pullback.diagonal f) := by
    rintro _ ⟨x, rfl⟩
    have hx : x ∈ P ⁻¹ᵁ (pullback.diagonal f).opensRange := htop ▸ trivial
    exact hx
  have h1 := IsOpenImmersion.lift_fac _ _ hrange
  calc s = P ≫ pullback.fst f f := (pullback.lift_fst _ _ _).symm
    _ = P ≫ pullback.snd f f := by
      rw [← h1, Category.assoc, Category.assoc, pullback.diagonal_fst, pullback.diagonal_snd]
    _ = t := pullback.lift_snd _ _ _

variable {k : Type} [Field k] {A : SAV.AbVar k} {O : ValuationSubring k} (𝒜 : A.GoodModel O)
  {Ω : Type} [Field Ω] [Algebra k Ω] {W : ValuationSubring Ω}

/-- `A(Ω) → 𝒜(Ω)`, through the generic fibre, is injective. -/
theorem genericPoint_injective : Function.Injective (𝒜.genericPoint (Ω := Ω)) := by
  let a := Spec.map (CommRingCat.ofHom (algebraMap O k))
  let i : specOver ((algebraMap k Ω).comp (algebraMap O k)) ≅
      (Over.map a).obj (SAV.spec k Ω) :=
    Over.isoMk (Iso.refl _) (Over.w (SAV.AbVar.GoodModel.specGeneric O Ω))
  let adj := (Over.mapPullbackAdj a).homEquiv (SAV.spec k Ω) 𝒜.sch
  exact (𝒜.generic.symm.homToEquiv.trans (adj.symm.trans i.homFromEquiv.symm)).injective

/-- **Reduction is injective on torsion of invertible order** (draft §2 l.24–26). If `m` is a
unit of `O`, a point of `A(Ω)` killed by `m` whose reduction over `W` is `0` is `0`. -/
theorem _root_.SAV.AbVar.GoodModel.eq_zero_of_nsmul_eq_zero_of_reduction_eq_zero
    (hW : W.comap (algebraMap k Ω) = O) {m : ℕ} (hm : IsUnit (m : O)) {x : A.Point Ω}
    (hx : m • x = 0) (hred : 𝒜.reduction hW x = 0) : x = 0 := by
  let e := (𝒜.integralPointEquiv hW).symm (𝒜.genericPoint x)
  have he : m • e = 0 := by
    simp only [e]
    rw [← map_nsmul, ← map_nsmul, hx, map_zero, map_zero]
  have hn : ∀ y : Spec (.of O), IsUnit ((m : ℕ) : (Spec (.of O)).presheaf.stalk y) := fun y => by
    simpa using hm.map ((Scheme.ΓSpecIso (.of O)).inv ≫
      (Spec (.of O)).presheaf.germ ⊤ y trivial).hom
  have := OAI.AlgebraicGeometry.AbelianScheme.TorsionQuotient.Etale.TorsionEtale.power_etale
    𝒜.sch m hn
  have hs : (Additive.toMul e).left = (1 : specOver (integralMap hW) ⟶ 𝒜.sch).left := by
    apply eq_of_comp_eq_of_residue_comp_eq ((𝟙 𝒜.sch) ^ m).left
    · rw [← Over.comp_left, ← Over.comp_left, MonObj.comp_pow, MonObj.comp_pow,
        Category.comp_id, Category.comp_id, one_pow]
      exact congrArg (fun z => (Additive.toMul z).left) he
    · have h0 : 𝒜.pointMap (IsLocalRing.residue W) rfl e =
          𝒜.pointMap (IsLocalRing.residue W) rfl 0 := hred.trans (map_zero _).symm
      exact congrArg (fun z => (Additive.toMul z).left) h0
  have he0 : e = 0 := Additive.toMul.injective (Over.OverMorphism.ext hs)
  apply genericPoint_injective 𝒜
  rw [map_zero]
  simpa [e] using he0

end SectionConjecture.AV
