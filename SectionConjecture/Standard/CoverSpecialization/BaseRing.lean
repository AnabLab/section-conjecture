import SectionConjecture.Standard.CoverSpecialization.FieldExtension
import SectionConjecture.Standard.HenselianProperCovers

/-!
# Finite étale covers of a proper scheme under change of the strictly henselian base

Let `A → B` be a local homomorphism of strictly henselian local rings and `X` proper over `A`.
Every finite étale cover of `X_B` is the base change of a finite étale cover of `X`: both are
determined by the closed fibre (Stacks Project, Tag 0A48), and the closed fibres differ by an
extension of separably closed fields (Tag 0A49).
-/

namespace SectionConjecture.Standard.CoverSpecialization

-- Keep the original instance for `⟶` after the Stacks imports in HenselianProperCovers.
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.Transcendence (StrictHenselian)

/-- **Change of the strictly henselian base.** Finite étale covers of `X_B` come from `X`. -/
theorem extends_of_isLocalHom {A B : Type} [CommRing A] [StrictHenselian A] [CommRing B]
    [StrictHenselian B] [IsAlgClosed (IsLocalRing.ResidueField B)] (ψ : A →+* B) [IsLocalHom ψ]
    {X XB YB : Scheme.{0}} (f : X ⟶ Spec (.of A)) [IsProper f] {b : XB ⟶ X}
    {g : XB ⟶ Spec (.of B)} (h : IsPullback b g f (Spec.map (CommRingCat.ofHom ψ)))
    (qB : YB ⟶ XB) [IsFinite qB] [Etale qB] : Extends b qB := by
  let ρA := IsLocalRing.residue A
  let ρB := IsLocalRing.residue B
  have : IsProper g := MorphismProperty.of_isPullback (P := @IsProper) h inferInstance
  let := (IsLocalRing.ResidueField.map ψ).toAlgebra
  let XA₀ := pullback f (Spec.map (CommRingCat.ofHom ρA))
  let iB := pullback.fst g (Spec.map (CommRingCat.ofHom ρB))
  have hw : (pullback.snd g (Spec.map (CommRingCat.ofHom ρB)) ≫ Spec.map (CommRingCat.ofHom
      (algebraMap (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField B)))) ≫
      Spec.map (CommRingCat.ofHom ρA) = pullback.snd g (Spec.map (CommRingCat.ofHom ρB)) ≫
        Spec.map (CommRingCat.ofHom ρB) ≫ Spec.map (CommRingCat.ofHom ψ) := by
    rw [Category.assoc, ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      ← CommRingCat.ofHom_comp]
    rfl
  let c : pullback g (Spec.map (CommRingCat.ofHom ρB)) ⟶ XA₀ :=
    pullback.lift (iB ≫ b) (pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom (algebraMap _ _))) (by
      rw [hw, Category.assoc, h.w, pullback.condition_assoc])
  have hc : c ≫ pullback.fst _ _ = iB ≫ b := pullback.lift_fst ..
  have hcp : IsPullback c (pullback.snd _ _) (pullback.snd _ _ : XA₀ ⟶ _)
      (Spec.map (CommRingCat.ofHom (algebraMap _ (IsLocalRing.ResidueField B)))) := by
    refine IsPullback.of_right (h₁₂ := pullback.fst _ _)
      (h₂₂ := Spec.map (CommRingCat.ofHom ρA)) (v₁₃ := f) ?_ (pullback.lift_snd ..)
      (IsPullback.of_hasPullback _ _)
    have := (IsPullback.of_hasPullback g (Spec.map (CommRingCat.ofHom ρB))).paste_horiz h
    rw [hc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp] at this
    exact this
  -- descend the closed fibre of the cover, and lift it to `X`
  obtain ⟨Z, p, _, _, j, hj⟩ := extends_of_isSepClosed (pullback.snd _ _ : XA₀ ⟶ _) hcp
    (pullback.snd qB iB)
  obtain ⟨Y, q, h₁, h₂, l, hl⟩ := exists_finiteEtale_isPullback_of_closedFiber f _ _
    (IsPullback.of_hasPullback f (Spec.map (CommRingCat.ofHom ρA))) p
  have hY := hj.paste_horiz hl
  rw [hc] at hY
  obtain ⟨e, he, -⟩ :=
    (controlsCovers_closedFiber ρB g (IsPullback.of_hasPullback _ _)).exists_iso qB
    (pullback.snd q b) (IsPullback.of_hasPullback qB iB) (isPullback_lift hY) (Iso.refl _)
    (Category.id_comp _)
  refine ⟨Y, q, h₁, h₂, e.hom ≫ pullback.fst _ _, ?_⟩
  exact .of_iso (IsPullback.of_hasPullback q b) e.symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simp) (by simp [← he]) (by simp) (by simp)

end SectionConjecture.Standard.CoverSpecialization
