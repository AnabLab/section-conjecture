import OAI.AlgebraicGeometry.IdealSheaf.Gluing
import OAI.NumberTheory.Transcendence.Geo.Ideal.Basic

/-!
# Gluing ideal sheaves along an open cover

Quasi-coherent ideal sheaves on the members of an open cover of a scheme that agree on the
overlaps come from a unique ideal sheaf (`PointHilbert.existsUnique_ideal`). openai/math glues
ideals of sections over affine opens (`IdealSheaf.exists_of_stalks_agree`); here the cover is given
by open immersions.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace SectionConjecture.PointHilbert

universe u

variable {X Y : Scheme.{u}}

/-- The stalk map of an open immersion is bijective. -/
lemma mapOs'_bijective (a : X ⟶ Y) [IsOpenImmersion a] (x : X) (y : Y) (h : a x = y) :
    Function.Bijective (a.mapOs' x y h) := by
  subst h
  exact ConcreteCategory.bijective_of_isIso (a.stalkMap x)

/-- The restriction of an ideal sheaf along open immersions is determined by the stalks. -/
lemma stalk_eq_comap (a : X ⟶ Y) [IsOpenImmersion a] (I : Y.IdealSheafData) (x : X) (y : Y)
    (h : a x = y) : I.stalk y = ((I.comap a).stalk x).comap (a.mapOs' x y h) := by
  rw [I.stalk_comap' a x y h, Ideal.comap_map_of_bijective _ (mapOs'_bijective a x y h)]

/-- Germs of an ideal of sections transported along an open immersion. -/
lemma map_germ_eq {V : Scheme.{u}} (a : V ⟶ Y) [IsOpenImmersion a] (W : V.affineOpens)
    (I : V.IdealSheafData) (K : Ideal Γ(Y, a ''ᵁ W.1))
    (hK : K.map (a.appIso W.1).hom.hom = I.ideal W) (x : V) (hx : x ∈ W.1) (hy : a x ∈ a ''ᵁ W.1) :
    K.map (Y.germOs _ _ hy) = (I.stalk x).comap (a.mapOs' x _ rfl) := by
  have hb := mapOs'_bijective a x _ rfl
  have hg : (a.mapOs' x _ rfl).comp (Y.germOs _ _ hy) =
      (V.germOs W.1 x hx).comp (a.appIso W.1).hom.hom := by
    ext s
    refine (a.mapOs_germOs _ x hy s).trans ?_
    rw [Scheme.Hom.appIso_hom]
    exact (V.germOs_res (homOfLE (a.preimage_image_eq W.1).ge) x hx _).symm
  rw [← Ideal.comap_map_of_bijective _ hb (I := Ideal.map _ _), Ideal.map_map, hg,
    ← Ideal.map_map, hK, Scheme.IdealSheafData.map_germOs_ideal]

/-- **Ideal sheaves glue.** -/
theorem existsUnique_ideal {ι : Type*} {V : ι → Scheme.{u}} (a : ∀ i, V i ⟶ Y)
    [∀ i, IsOpenImmersion (a i)] (cov : ∀ y : Y, ∃ i x, a i x = y) (I : ∀ i, (V i).IdealSheafData)
    (compat : ∀ i j (x : V i) (z : V j), a i x = a j z → ∃ (W : Scheme.{u}) (p : W ⟶ V i)
      (q : W ⟶ V j) (w : W), IsOpenImmersion p ∧ IsOpenImmersion q ∧ p ≫ a i = q ≫ a j ∧
        p w = x ∧ q w = z ∧ (I i).comap p = (I j).comap q) :
    ∃! J : Y.IdealSheafData, ∀ i, J.comap (a i) = I i := by
  -- the stalk of the ideal to be constructed
  let P (i : ι) (x : V i) (y : Y) (h : a i x = y) : Ideal (Y.Os y) :=
    ((I i).stalk x).comap ((a i).mapOs' x y h)
  have hP (i j : ι) (x : V i) (z : V j) (y : Y) (h : a i x = y) (h' : a j z = y) :
      P i x y h = P j z y h' := by
    obtain ⟨W, p, q, w, _, _, e, rfl, rfl, hI⟩ := compat i j x z (h.trans h'.symm)
    have h1 : (p ≫ a i) w = y := h
    have h2 : (q ≫ a j) w = y := h'
    have e1 : (p ≫ a i).mapOs' w y h1 = (q ≫ a j).mapOs' w y h2 := by
      subst h1
      congr 1
    change ((I i).stalk _).comap _ = ((I j).stalk _).comap _
    rw [stalk_eq_comap p (I i) w _ rfl, stalk_eq_comap q (I j) w _ rfl, Ideal.comap_comap,
      Ideal.comap_comap, hI, ← Scheme.Hom.comp_mapOs' p (a i) w (p w) y rfl h,
      ← Scheme.Hom.comp_mapOs' q (a j) w (q w) y rfl h']
    exact congrArg (fun φ ↦ ((I j).comap q).stalk w |>.comap φ) e1
  let U (k : Σ i, (V i).affineOpens) : Y.affineOpens :=
    ⟨a k.1 ''ᵁ k.2.1, k.2.2.image_of_isOpenImmersion (a k.1)⟩
  let K (k : Σ i, (V i).affineOpens) : Ideal Γ(Y, U k) :=
    ((I k.1).ideal k.2).comap ((a k.1).appIso k.2.1).hom.hom
  have hK (k : Σ i, (V i).affineOpens) :
      (K k).comap ((a k.1).appIso k.2.1).inv.hom = (I k.1).ideal k.2 := by
    rw [Ideal.comap_comap, ← CommRingCat.hom_comp, Iso.inv_hom_id]
    rfl
  have hstalk (k : Σ i, (V i).affineOpens) (y : Y) (hy : y ∈ (U k).1) (x : V k.1)
      (h : a k.1 x = y) : (K k).map (Y.presheaf.germ _ _ hy).hom = P k.1 x y h := by
    subst h
    obtain ⟨x', hx', e⟩ := hy
    obtain rfl : x' = x := (a k.1).isOpenEmbedding.injective e
    exact map_germ_eq (a k.1) k.2 (I k.1) (K k) (Ideal.map_comap_of_surjective _
      (ConcreteCategory.bijective_of_isIso ((a k.1).appIso k.2.1).hom).2 _) x' hx' _
  obtain ⟨J, hJ⟩ := OAI.AlgebraicGeometry.IdealSheaf.exists_of_stalks_agree U
    (fun y ↦ by
      obtain ⟨i, x, rfl⟩ := cov y
      obtain ⟨W, hW⟩ := Scheme.IdealSheafData.exists_mem_affine x
      exact ⟨⟨i, W⟩, x, hW, rfl⟩) K
    fun k l y hk hl ↦ by
      obtain ⟨x, -, hx⟩ := id hk
      obtain ⟨z, -, hz⟩ := id hl
      rw [hstalk k y hk x hx, hstalk l y hl z hz]
      exact hP _ _ _ _ _ _ _
  refine ⟨J, fun i ↦ Scheme.IdealSheafData.ext (funext fun W ↦ ?_), fun J' hJ' ↦ ?_⟩
  · rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion]
    exact (congrArg _ (hJ ⟨i, W⟩)).trans (hK ⟨i, W⟩)
  · have hJ0 (i : ι) : J.comap (a i) = I i := Scheme.IdealSheafData.ext (funext fun W ↦ by
      rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion]
      exact (congrArg _ (hJ ⟨i, W⟩)).trans (hK ⟨i, W⟩))
    refine Scheme.IdealSheafData.ext_stalk fun y ↦ ?_
    obtain ⟨i, x, h⟩ := cov y
    rw [stalk_eq_comap (a i) J' x y h, stalk_eq_comap (a i) J x y h, hJ' i, hJ0 i]

end SectionConjecture.PointHilbert
