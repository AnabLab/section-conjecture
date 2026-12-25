import Mathlib.AlgebraicGeometry.Limits
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import OAI.NumberTheory.Transcendence.Geo.Smooth.Reduced

/-!
# Descent of extensions along smooth covers
-/

noncomputable section

namespace SectionConjecture.WeilExtension

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

/-- A morphism defined on a dense open of a reduced scheme extends if it
extends after a smooth surjective base change and its target is separated
over the base. -/
theorem exists_extension_of_smooth_cover {S Z G D : Scheme.{u}} [IsReduced Z]
    (s : Z ⟶ S) (r : G ⟶ S) [IsSeparated r] (U : Z.Opens) (hU : Dense (U : Set Z))
    (g : U.toScheme ⟶ G) (_hg : g ≫ r = U.ι ≫ s) (p : D ⟶ Z) [Smooth p] [Surjective p]
    (h : D ⟶ G) (hh : h ≫ r = p ≫ s)
    (he : pullback.fst p U.ι ≫ h = pullback.snd p U.ι ≫ g) :
    ∃ f : Z ⟶ G, f ≫ r = s ∧ U.ι ≫ f = g := by
  have : IsReduced D := Smooth.isReduced p
  have : IsReduced (pullback p p) := Smooth.isReduced (pullback.fst p p)
  let a := pullback.fst p p
  let b := pullback.snd p p
  have ab : a ≫ p = b ≫ p := pullback.condition
  let q := a ≫ p
  let W := pullback q U.ι
  let t : W ⟶ pullback p p := pullback.fst q U.ι
  let j : W ⟶ U.toScheme := pullback.snd q U.ι
  have htj : t ≫ q = j ≫ U.ι := pullback.condition
  have : IsDominant t := by
    refine ⟨?_⟩
    change Dense (Set.range (pullback.fst q U.ι))
    rw [IsOpenImmersion.range_pullbackFst, Scheme.Opens.opensRange_ι]
    exact hU.preimage q.isOpenMap
  have restrict_h {k : W ⟶ D} (hk : k ≫ p = j ≫ U.ι) : k ≫ h = j ≫ g := by
    let l : W ⟶ pullback p U.ι := pullback.lift k j hk
    simpa only [l, pullback.lift_fst_assoc, pullback.lift_snd_assoc] using
      congrArg (fun v : pullback p U.ι ⟶ G => l ≫ v) he
  have hab : a ≫ h = b ≫ h := by
    refine ext_of_isDominant_of_isSeparated r ?_ t ?_
    · simpa only [Category.assoc, hh] using congrArg (fun k => k ≫ s) ab
    · have ha : (t ≫ a) ≫ h = j ≫ g := restrict_h
        (by simpa only [Category.assoc, q] using htj)
      have hb : (t ≫ b) ≫ h = j ≫ g := restrict_h
        (by simpa only [Category.assoc, q, ab] using htj)
      simpa only [Category.assoc] using ha.trans hb.symm
  obtain ⟨f, hf⟩ := IsRegularEpi.exists_of_isKernelPair p (IsKernelPair.of_hasPullback p) h hab
  refine ⟨f, ?_, ?_⟩
  · rw [← cancel_epi p, ← Category.assoc, hf, hh]
  · have : EffectiveEpi (pullback.snd p U.ι) := inferInstance
    rw [← cancel_epi (pullback.snd p U.ι), ← Category.assoc, ← pullback.condition,
      Category.assoc, hf]
    exact he

/-- Smooth local extensions above every point give a global extension over a
separated target. -/
theorem exists_extension_of_smooth_local {S Z G : Scheme.{u}} [IsReduced Z]
    (s : Z ⟶ S) (r : G ⟶ S) [IsSeparated r] (U : Z.Opens) (hU : Dense (U : Set Z))
    (g : U.toScheme ⟶ G) (hg : g ≫ r = U.ι ≫ s)
    (h : ∀ z : Z, ∃ (D : Scheme.{u}) (p : D ⟶ Z), Smooth p ∧ z ∈ Set.range p ∧
      ∃ q : D ⟶ G, q ≫ r = p ≫ s ∧
        pullback.fst p U.ι ≫ q = pullback.snd p U.ι ≫ g) :
    ∃ f : Z ⟶ G, f ≫ r = s ∧ U.ι ≫ f = g := by
  classical
  choose D p hsmooth hrange q hq hcompat using h
  let P : (∐ D) ⟶ Z := Sigma.desc p
  let Q : (∐ D) ⟶ G := Sigma.desc q
  have hpι (z : Z) : Sigma.ι D z ≫ P = p z := Sigma.ι_comp_desc _ _
  have hqι (z : Z) : Sigma.ι D z ≫ Q = q z := Sigma.ι_comp_desc _ _
  have : Smooth P := by
    have : IsZariskiLocalAtSource (@Smooth.{u}) :=
      HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.Smooth)
    exact IsZariskiLocalAtSource.sigmaDesc (P := @Smooth.{u}) hsmooth
  have : Surjective P := by
    apply Surjective.sigmaDesc_of_union_range_eq_univ
    exact Set.eq_univ_iff_forall.mpr fun z => Set.mem_iUnion.mpr ⟨z, hrange z⟩
  have hQ : Q ≫ r = P ≫ s := by
    apply Sigma.hom_ext
    intro z
    simpa only [← Category.assoc, hqι, hpι] using hq z
  let B := pullback P U.ι
  let b₁ : B ⟶ ∐ D := pullback.fst P U.ι
  let b₂ : B ⟶ U.toScheme := pullback.snd P U.ι
  have hb : b₁ ≫ P = b₂ ≫ U.ι := pullback.condition
  have he : b₁ ≫ Q = b₂ ≫ g := by
    refine Scheme.Cover.hom_ext ((sigmaOpenCover D).pullback₁ b₁) _ _ ?_
    intro z
    change ↥Z at z
    let C := pullback b₁ (Sigma.ι D z)
    let c₁ : C ⟶ B := pullback.fst b₁ (Sigma.ι D z)
    let c₂ : C ⟶ D z := pullback.snd b₁ (Sigma.ι D z)
    change c₁ ≫ b₁ ≫ Q = c₁ ≫ b₂ ≫ g
    have hc : c₁ ≫ b₁ = c₂ ≫ Sigma.ι D z := pullback.condition
    have hcU : c₂ ≫ p z = (c₁ ≫ b₂) ≫ U.ι := by
      calc
        c₂ ≫ p z = c₂ ≫ Sigma.ι D z ≫ P :=
          congrArg (fun k : D z ⟶ Z => c₂ ≫ k) (hpι z).symm
        _ = c₁ ≫ b₁ ≫ P := by
          simpa only [Category.assoc] using congrArg (fun k => k ≫ P) hc.symm
        _ = (c₁ ≫ b₂) ≫ U.ι := by rw [Category.assoc, hb]
    let l : C ⟶ pullback (p z) U.ι := pullback.lift c₂ (c₁ ≫ b₂) hcU
    have hl : c₂ ≫ q z = c₁ ≫ b₂ ≫ g := by
      simpa only [l, pullback.lift_fst_assoc, pullback.lift_snd_assoc, Category.assoc] using
        congrArg (fun v : pullback (p z) U.ι ⟶ G => l ≫ v) (hcompat z)
    calc
      c₁ ≫ b₁ ≫ Q = c₂ ≫ Sigma.ι D z ≫ Q := by
        simpa only [Category.assoc] using congrArg (fun k => k ≫ Q) hc
      _ = c₁ ≫ b₂ ≫ g :=
        (congrArg (fun k : D z ⟶ G => c₂ ≫ k) (hqι z)).trans hl
  exact exists_extension_of_smooth_cover s r U hU g hg P Q hQ he

end SectionConjecture.WeilExtension
