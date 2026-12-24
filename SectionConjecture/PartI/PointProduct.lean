import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
import SectionConjecture.Foundations.GaloisDescentEnd
import SectionConjecture.PartI.LocalCoverTranslation

/-! # Testing morphisms from a finite étale product on geometric points -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace SectionConjecture.LocalCover

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]

local notation "sΩ" => Spec.map (CommRingCat.ofHom (algebraMap k Ω))
local notation "B" => baseChangeOver k Ω

/-- The factor inclusion after extending scalars to the field of a point of the first factor. -/
def pointProductIncl {H C : Over (Spec (.of k))} (h : SAV.spec k Ω ⟶ H) :
    (B).obj C ⟶ (B).obj (H ⨯ C) :=
  let j := prod.lift (projSpecΩ Ω C ≫ h) (projΩ Ω C)
  Over.homMk (pullback.lift j.left (pullback.snd C.hom sΩ) (Over.w j))
    (pullback.lift_snd _ _ _)

/-- The inclusion over the original field combines the chosen point and the projection to the
second factor. -/
@[reassoc]
theorem pointProductIncl_projΩ {H C : Over (Spec (.of k))} (h : SAV.spec k Ω ⟶ H) :
    (Over.map sΩ).map (pointProductIncl (C := C) h) ≫ projΩ Ω (H ⨯ C) =
      prod.lift (projSpecΩ Ω C ≫ h) (projΩ Ω C) := by
  apply Over.OverMorphism.ext
  exact pullback.lift_fst _ _ _

/-- Projection to the second factor retracts the point inclusion. -/
@[reassoc (attr := simp)]
theorem pointProductIncl_snd {H C : Over (Spec (.of k))} (h : SAV.spec k Ω ⟶ H) :
    pointProductIncl h ≫ (B).map (prod.snd : H ⨯ C ⟶ C) = 𝟙 _ := by
  apply hom_ext_projΩ
  rw [Functor.map_comp, Category.assoc, map_baseChange_projΩ, pointProductIncl_projΩ_assoc,
    prod.lift_snd]
  simp

private def liftPoint {H : Over (Spec (.of k))} (h : SAV.spec k Ω ⟶ H) :
    Spec (.of Ω) ⟶ ((B).obj H).left :=
  pullback.lift h.left (𝟙 _) (by simp)

@[reassoc, simp]
private theorem liftPoint_comp {H : Over (Spec (.of k))} (h : SAV.spec k Ω ⟶ H) :
    liftPoint h ≫ ((B).obj H).hom = 𝟙 _ :=
  pullback.lift_snd _ _ _

private theorem pointProductIncl_fst {H C : Over (Spec (.of k))} (h : SAV.spec k Ω ⟶ H) :
    (pointProductIncl (C := C) h).left ≫ ((B).map (prod.fst : H ⨯ C ⟶ H)).left =
      ((B).obj C).hom ≫ liftPoint h := by
  apply pullback.hom_ext
  · rw [Category.assoc, pullback_map_left_fst, ← Category.assoc]
    have he := congrArg Over.Hom.left
      (pointProductIncl_projΩ_assoc (C := C) h (prod.fst : H ⨯ C ⟶ H))
    rw [prod.lift_fst] at he
    change (pointProductIncl h).left ≫ pullback.fst (H ⨯ C).hom sΩ ≫
      (prod.fst : H ⨯ C ⟶ H).left = ((B).obj C).hom ≫ h.left at he
    rw [Category.assoc, he, Category.assoc]
    congr 1
    exact (pullback.lift_fst h.left (𝟙 _) _).symm
  · rw [Category.assoc, pullback_map_left_snd, Category.assoc]
    exact (Over.w (pointProductIncl h)).trans
      ((congrArg (((B).obj C).hom ≫ ·) (liftPoint_comp h)).trans
        (Category.comp_id _)).symm

private theorem pointProductIncl_isPullback {H C : Over (Spec (.of k))}
    (h : SAV.spec k Ω ⟶ H) : IsPullback (pointProductIncl (C := C) h).left ((B).obj C).hom
      ((B).map (prod.fst : H ⨯ C ⟶ H)).left (liftPoint h) := by
  let fH := ((B).map (prod.fst : H ⨯ C ⟶ H)).left
  let fC := ((B).map (prod.snd : H ⨯ C ⟶ C)).left
  have hp : IsPullback fH fC ((B).obj H).hom ((B).obj C).hom :=
    Over.isPullback_of_binaryFan_isLimit _
      (mapIsLimitOfPreservesOfIsLimit B _ _ (prodIsProd H C))
  have hsnd : (pointProductIncl h).left ≫ fC = 𝟙 _ :=
    congrArg Over.Hom.left (pointProductIncl_snd (C := C) h)
  have hfst : (pointProductIncl h).left ≫ fH = ((B).obj C).hom ≫ liftPoint h :=
    pointProductIncl_fst h
  have hf (u : PullbackCone fH (liftPoint h)) : (u.fst ≫ fC) ≫ ((B).obj C).hom = u.snd := by
    rw [Category.assoc, ← hp.w, ← Category.assoc, u.condition, Category.assoc,
      liftPoint_comp, Category.comp_id]
  refine IsPullback.of_isLimit
    (PullbackCone.IsLimit.mk hfst (fun u ↦ u.fst ≫ fC) ?_ hf ?_)
  · intro u
    apply hp.hom_ext
    · rw [Category.assoc, hfst, ← Category.assoc, hf, u.condition]
    · rw [Category.assoc, hsnd, Category.comp_id]
  · intro u m hm _
    rw [← hm, Category.assoc, hsnd, Category.comp_id]

private theorem pointProductIncl_isOpenImmersion {H C : Over (Spec (.of k))}
    [Etale H.hom] (h : SAV.spec k Ω ⟶ H) : IsOpenImmersion (pointProductIncl (C := C) h).left := by
  have : Etale ((B).obj H).hom := inferInstanceAs (Etale (pullback.snd H.hom sΩ))
  let : IsSplitMono (liftPoint h) := ⟨⟨⟨((B).obj H).hom, liftPoint_comp h⟩⟩⟩
  have : Etale (liftPoint h ≫ ((B).obj H).hom) :=
    (liftPoint_comp h).symm ▸ inferInstanceAs (Etale (𝟙 _))
  have : Etale (liftPoint h) := Etale.of_comp (liftPoint h) ((B).obj H).hom
  have : IsOpenImmersion (liftPoint h) := IsOpenImmersion.of_flat_of_mono (liftPoint h)
  exact MorphismProperty.of_isPullback (pointProductIncl_isPullback (C := C) h).flip inferInstance

private theorem liftPoint_covers {H : Over (Spec (.of k))}
    [IsFinite H.hom] [IsAlgClosed Ω] (y : ((B).obj H).left) :
    ∃ h : SAV.spec k Ω ⟶ H, liftPoint h (IsLocalRing.closedPoint Ω) = y := by
  have : IsFinite ((B).obj H).hom := inferInstanceAs (IsFinite (pullback.snd H.hom sΩ))
  have : IsLocallyArtinian ((B).obj H).left :=
    IsLocallyArtinian.of_locallyQuasiFinite ((B).obj H).hom
  let a := pointOfClosedPoint ((B).obj H).hom y (isClosed_singleton (x := y))
  have ha : a ≫ ((B).obj H).hom = 𝟙 _ := pointOfClosedPoint_comp _ _ _
  let h : SAV.spec k Ω ⟶ H := Over.homMk (a ≫ pullback.fst H.hom sΩ) (by
    change (a ≫ pullback.fst H.hom sΩ) ≫ H.hom = sΩ
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    change (a ≫ ((B).obj H).hom) ≫ sΩ = sΩ
    rw [ha, Category.id_comp])
  have he : liftPoint h = a := by
    apply pullback.hom_ext
    · exact pullback.lift_fst _ _ _
    · exact (liftPoint_comp h).trans ha.symm
  refine ⟨h, ?_⟩
  rw [he]
  exact pointOfClosedPoint_apply _ _ _ _

/-- After extension to an algebraically closed field, the rational point inclusions of a
finite étale factor jointly detect equality of morphisms from the product. -/
theorem hom_ext_pointProductIncl {H C : Over (Spec (.of k))}
    [IsFinite H.hom] [Etale H.hom] [IsAlgClosed Ω] {V : Over (Spec (.of Ω))}
    {f g : (B).obj (H ⨯ C) ⟶ V}
    (hfg : ∀ h : SAV.spec k Ω ⟶ H, pointProductIncl h ≫ f = pointProductIncl h ≫ g) :
    f = g := by
  let fH := ((B).map (prod.fst : H ⨯ C ⟶ H)).left
  have hcover (x : ((B).obj (H ⨯ C)).left) :
      ∃ h : SAV.spec k Ω ⟶ H, x ∈ Set.range (pointProductIncl (C := C) h).left := by
    obtain ⟨h, hh⟩ := liftPoint_covers (fH x)
    have hx : x ∈ Set.range (pullback.fst fH (liftPoint h)) := by
      rw [Scheme.Pullback.range_fst]
      exact ⟨_, hh⟩
    obtain ⟨z, hz⟩ := hx
    refine ⟨h, (pointProductIncl_isPullback (C := C) h).isoPullback.inv z, ?_⟩
    rw [← Scheme.Hom.comp_apply, IsPullback.isoPullback_inv_fst]
    exact hz
  let 𝒰 : ((B).obj (H ⨯ C)).left.OpenCover :=
    Scheme.Cover.mkOfCovers (P := @IsOpenImmersion) (SAV.spec k Ω ⟶ H) (fun _ ↦ ((B).obj C).left)
      (fun h ↦ (pointProductIncl h).left) hcover pointProductIncl_isOpenImmersion
  apply Over.OverMorphism.ext
  apply 𝒰.hom_ext
  intro h
  exact congrArg Over.Hom.left (hfg h)

end SectionConjecture.LocalCover
