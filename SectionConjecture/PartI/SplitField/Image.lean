import SectionConjecture.Foundations.AbelJacobiBaseChange
import SectionConjecture.Foundations.AbelianImage

/-! # Images of endomorphisms after field extension (draft §4, equation `smallE`) -/

namespace SectionConjecture

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open MonObj MonoidalCategory

variable {K : Type} [Field K]

/-- **A homomorphism factors through a closed immersion containing its image**: if `j : D → B` is
a closed immersion whose ideal sheaf is contained in that of the scheme-theoretic image of
`i : C → B`, then `i = f ≫ j` for a homomorphism `f : C → D` (`IsClosedImmersion.lift`,
Stacks 01HP; `f` respects the group laws as `j` is a monomorphism). -/
theorem AbelianVariety.exists_comp_eq_of_ker_le {B C D : AbelianVariety K}
    (i : C ⟶ B) (j : D ⟶ B) [IsClosedImmersion (AbelianVariety.Hom.toSchemeHom j)]
    (h : (AbelianVariety.Hom.toSchemeHom j).ker ≤
      (AbelianVariety.Hom.toSchemeHom i).ker) :
    ∃ f : C ⟶ D, f ≫ j = i := by
  let g := IsClosedImmersion.lift (AbelianVariety.Hom.toSchemeHom j)
    (AbelianVariety.Hom.toSchemeHom i) h
  have hg : g ≫ AbelianVariety.Hom.toSchemeHom j =
      AbelianVariety.Hom.toSchemeHom i := IsClosedImmersion.lift_fac _ _ _
  let f : C.toOver ⟶ D.toOver := Over.homMk g (by
    rw [← AbelianVariety.Hom.toSchemeHom_comp_hom j, ← Category.assoc, hg,
      AbelianVariety.Hom.toSchemeHom_comp_hom])
  have hf : f ≫ AbelianVariety.Hom.toOverHom j = AbelianVariety.Hom.toOverHom i :=
    Over.OverMorphism.ext hg
  have : Mono (AbelianVariety.Hom.toOverHom j) := Over.mono_of_mono_left _
  have hone : η[C.toOver] ≫ f = η[D.toOver] := by
    apply (cancel_mono (AbelianVariety.Hom.toOverHom j)).mp
    rw [Category.assoc, hf, AbelianVariety.Hom.one_hom, AbelianVariety.Hom.one_hom]
  have hmul : μ[C.toOver] ≫ f = (f ⊗ₘ f) ≫ μ[D.toOver] := by
    apply (cancel_mono (AbelianVariety.Hom.toOverHom j)).mp
    simp only [Category.assoc, hf, AbelianVariety.Hom.mul_hom]
    rw [← Category.assoc, tensorHom_comp_tensorHom, hf]
  refine ⟨AbelianVariety.Hom.mk' f hone hmul, ?_⟩
  apply AbelianVariety.Hom.toOverHom_injective
  simpa only [AbelianVariety.Hom.toOverHom_comp, AbelianVariety.Hom.toOverHom_mk'] using hf

/-- Two surjective factorizations through closed abelian subvarieties
have isomorphic middle objects. This gives uniqueness for the image in
`splitlocal.tex`, equation `smallE`. -/
theorem AbelianVariety.image_factorization_iso {A B C D : AbelianVariety K}
    (a : A ⟶ C) (i : C ⟶ B) (b : A ⟶ D) (j : D ⟶ B)
    (h : a ≫ i = b ≫ j)
    (ha : Surjective (AbelianVariety.Hom.toSchemeHom a))
    (hb : Surjective (AbelianVariety.Hom.toSchemeHom b))
    (hi : IsClosedImmersion (AbelianVariety.Hom.toSchemeHom i))
    (hj : IsClosedImmersion (AbelianVariety.Hom.toSchemeHom j)) :
    Nonempty (C ≅ D) := by
  have ha' := IsSchemeTheoreticallyDominant.of_isDominant (AbelianVariety.Hom.toSchemeHom a)
  have hb' := IsSchemeTheoreticallyDominant.of_isDominant (AbelianVariety.Hom.toSchemeHom b)
  have hk : (AbelianVariety.Hom.toSchemeHom i).ker =
      (AbelianVariety.Hom.toSchemeHom j).ker := by
    have hs := congrArg AbelianVariety.Hom.toSchemeHom h
    simp only [AbelianVariety.Hom.toSchemeHom_comp] at hs
    have he := congrArg Scheme.Hom.ker hs
    simpa only [Scheme.Hom.ker_comp, ha'.ker_eq_bot, hb'.ker_eq_bot,
      Scheme.IdealSheafData.map_bot] using he
  obtain ⟨f, hf⟩ := AbelianVariety.exists_comp_eq_of_ker_le i j hk.ge
  obtain ⟨g, hg⟩ := AbelianVariety.exists_comp_eq_of_ker_le j i hk.le
  have : Mono i :=
    AbelianVariety.Hom.toOverFunctor.mono_of_mono_map
      (Over.mono_of_mono_left (AbelianVariety.Hom.toOverHom i))
  have : Mono j :=
    AbelianVariety.Hom.toOverFunctor.mono_of_mono_map
      (Over.mono_of_mono_left (AbelianVariety.Hom.toOverHom j))
  refine ⟨⟨f, g, (cancel_mono i).mp ?_, (cancel_mono j).mp ?_⟩⟩
  · rw [Category.assoc, hg, hf, Category.id_comp]
  · rw [Category.assoc, hf, hg, Category.id_comp]

end SectionConjecture

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.AbelianVariety

namespace SectionConjecture.SplitPieces
noncomputable section

variable {k K : Type} [Field k] [Field K] [Algebra k K]

/-- The base change of a homomorphism of abelian varieties is its pullback along the projections
`A_K → A` and `B_K → B`; so it is surjective, or a closed immersion, if the homomorphism is. -/
theorem baseChangeHom_isPullback {A B : AbelianVariety k} (f : A ⟶ B) :
    IsPullback (Hom.toOverHom (Hom.baseChange f K)).left
      (SmoothProjCurve.baseChangeFst A K) (SmoothProjCurve.baseChangeFst B K)
      (Hom.toOverHom f).left := by
  let i := Spec.map (CommRingCat.ofHom (algebraMap k K))
  refine IsPullback.of_right ?_ (toOverHom_baseChange_fst (L := K) f)
    (IsPullback.of_hasPullback B.toOver.hom i).flip
  rw [Over.w (Hom.toOverHom f)]
  have h : (Hom.toOverHom (Hom.baseChange f K)).left ≫ pullback.snd B.toOver.hom i =
      pullback.snd A.toOver.hom i := Over.w (Hom.toOverHom (Hom.baseChange f K))
  rw [h]
  exact (IsPullback.of_hasPullback A.toOver.hom i).flip

/-- Conjugate endomorphisms have isomorphic image factors after extending the
base field. This compares the two choices of the image in equation `smallE`. -/
theorem image_iso_of_baseChange {A B : AbelianVariety k} {A' B' : AbelianVariety K}
    (a : A ⟶ B) (i : B ⟶ A) (a' : A' ⟶ B') (i' : B' ⟶ A') (e : A' ≅ A.baseChange K)
    (h : (a' ≫ i') ≫ e.hom = e.hom ≫ Hom.baseChange (a ≫ i) K)
    (ha : Surjective (Hom.toSchemeHom a)) (hi : IsClosedImmersion (Hom.toSchemeHom i))
    (ha' : Surjective (Hom.toSchemeHom a')) (hi' : IsClosedImmersion (Hom.toSchemeHom i')) :
    Nonempty (B' ≅ B.baseChange K) := by
  have haK : Surjective (Hom.toSchemeHom (Hom.baseChange a K)) :=
    MorphismProperty.of_isPullback (baseChangeHom_isPullback (K := K) a).flip ha
  have hiK : IsClosedImmersion (Hom.toSchemeHom (Hom.baseChange i K)) :=
    MorphismProperty.of_isPullback (baseChangeHom_isPullback (K := K) i).flip hi
  have he : IsIso (Hom.toSchemeHom e.hom) := inferInstanceAs (IsIso (Hom.toSchemeFunctor.map e.hom))
  refine AbelianVariety.image_factorization_iso a' (i' ≫ e.hom)
    (e.hom ≫ Hom.baseChange a K) (Hom.baseChange i K) ?_ ha' ?_ ?_ hiK
  · rw [← Category.assoc, h, Hom.baseChange_comp, Category.assoc]
  · rw [Hom.toSchemeHom_comp]
    infer_instance
  · rw [Hom.toSchemeHom_comp]
    infer_instance


end
end SectionConjecture.SplitPieces
