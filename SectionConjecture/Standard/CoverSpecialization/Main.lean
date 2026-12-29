import SectionConjecture.Standard.CoverSpecialization.Assembly
import SectionConjecture.Standard.CoverSpecialization.NoetherianModel

/-!
# Extension of torsors over strictly henselian rings

A torsor over a geometric fibre of a smooth proper scheme over a strictly henselian ring `A`, under
a finite group of order invertible in `A`, extends to a finite étale cover. We define the scheme
over a Noetherian ring and use the extension over a valuation ring which dominates the image of `A`.
-/

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace

namespace SectionConjecture.Standard.CoverSpecialization

-- Keep the original instance for `⟶` after the Stacks imports in HenselianProperCovers.
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver

open OAI.NumberTheory.Transcendence

/-- Torsors and isomorphisms of the base. -/
theorem IsTorsorAction.comp_iso {P X X' : Scheme.{0}} {r : P ⟶ X} {G : Type} [Group G]
    {a : G → (P ⟶ P)} (h : IsTorsorAction r a) (e : X ≅ X') : IsTorsorAction (r ≫ e.hom) a where
  comp g := by rw [reassoc_of% h.comp g]
  map_one := h.map_one
  map_mul := h.map_mul
  exists_eq k _ p₁ p₂ hp := h.exists_eq k p₁ p₂ (by
    rwa [← Category.assoc, ← Category.assoc, cancel_mono] at hp)
  eq_one := h.eq_one

/-- The empty cover extends. -/
theorem Extends.of_isEmpty {X X' P : Scheme.{0}} [IsEmpty P] (b : X' ⟶ X) (r : P ⟶ X') :
    Extends b r := by
  have : IsEmpty ↥(pullback (r ≫ b) b) := Function.isEmpty (pullback.fst (r ≫ b) b)
  let e : P ≅ pullback (r ≫ b) b := isInitialOfIsEmpty.uniqueUpToIso isInitialOfIsEmpty
  exact ⟨P, r ≫ b, inferInstance, inferInstance, 𝟙 P, .of_iso_pullback ⟨by simp⟩ e
    (isInitialOfIsEmpty.hom_ext _ _) (isInitialOfIsEmpty.hom_ext _ _)⟩

/-- A nonempty finite étale cover of a connected scheme is surjective. -/
theorem surjective_of_connectedSpace {P X : Scheme.{0}} [ConnectedSpace X] [Nonempty P] (r : P ⟶ X)
    [IsFinite r] [Etale r] : Surjective r := by
  have h : IsClopen (Set.range r) := ⟨r.isClosedMap.isClosed_range, r.isOpenMap.isOpen_range⟩
  exact ⟨Set.range_eq_univ.mp (h.eq_univ (Set.range_nonempty _))⟩

/-- A Noetherian local domain dominated by a valuation ring, from a Noetherian ring. -/
theorem exists_noetherian_dominated {A₀ L : Type} [CommRing A₀] [IsNoetherianRing A₀] [Field L]
    (V : ValuationSubring L) (φ : A₀ →+* V) :
    ∃ (D : Type) (_ : CommRing D) (_ : IsDomain D) (_ : IsLocalRing D) (_ : IsNoetherianRing D)
      (δ : A₀ →+* D) (g : D →+* V), IsLocalHom g ∧ Function.Injective g ∧ g.comp δ = φ := by
  let A₁ := φ.range
  have : IsNoetherianRing A₁ := isNoetherianRing_range φ
  let 𝔫 : Ideal A₁ := (IsLocalRing.maximalIdeal V).comap A₁.subtype
  have hs (s : 𝔫.primeCompl) : IsUnit (A₁.subtype s) := by
    by_contra h
    exact s.2 h
  let D := Localization.AtPrime 𝔫
  let g : D →+* V := IsLocalization.lift (M := 𝔫.primeCompl) hs
  have : IsNoetherianRing D := IsLocalization.isNoetherianRing 𝔫.primeCompl D inferInstance
  have : IsDomain D := IsLocalization.isDomain_localization 𝔫.primeCompl_le_nonZeroDivisors
  refine ⟨D, inferInstance, this, inferInstance, ‹_›, (algebraMap A₁ D).comp φ.rangeRestrict, g,
    ⟨fun x hx ↦ ?_⟩, ?_, RingHom.ext fun x ↦ IsLocalization.lift_eq hs _⟩
  · obtain ⟨z, s, rfl⟩ := IsLocalization.exists_mk'_eq 𝔫.primeCompl x
    rw [IsLocalization.lift_mk'] at hx
    exact (IsLocalization.AtPrime.isUnit_mk'_iff D 𝔫 z s).mpr fun h ↦
      h (isUnit_of_mul_isUnit_left hx)
  · refine (injective_iff_map_eq_zero g).mpr fun x hx ↦ ?_
    obtain ⟨z, s, rfl⟩ := IsLocalization.exists_mk'_eq 𝔫.primeCompl x
    rw [IsLocalization.lift_mk', Units.mul_left_eq_zero] at hx
    rw [show z = 0 from Subtype.ext hx, IsLocalization.mk'_zero]

/-- **Specialization of torsors** of order invertible on the base. -/
theorem extends_of_isTorsorAction {A L : Type} [CommRing A] [HenselianLocalRing A]
    [IsSepClosed (IsLocalRing.ResidueField A)] [Field L] [IsAlgClosed L] (φ : A →+* L)
    {X T P : Scheme.{0}} (f : X ⟶ Spec (.of A)) [IsProper f] [Smooth f]
    [GeometricallyConnected f] (i : T ⟶ X) (π : T ⟶ Spec (.of L))
    (hT : IsPullback i π f (Spec.map (CommRingCat.ofHom φ)))
    {G : Type} [Group G] [Finite G] (hG : IsUnit (Nat.card G : A))
    (r : P ⟶ T) [IsFinite r] [Etale r] {a : G → (P ⟶ P)} (ha : IsTorsorAction r a) :
    Extends i r := by
  rcases isEmpty_or_nonempty P with _ | _
  · exact .of_isEmpty i r
  have : GeometricallyConnected π :=
    MorphismProperty.of_isPullback (P := @GeometricallyConnected) hT inferInstance
  have : ConnectedSpace T := GeometricallyConnected.connectedSpace_of_subsingleton π
  have : Surjective r := surjective_of_connectedSpace r
  have : StrictHenselian A := ⟨inferInstance⟩
  obtain ⟨V, hV, _⟩ := IsLocalRing.exists_factor_valuationRing φ
  let ψ : A →+* V := φ.codRestrict V.toSubring hV
  have : StrictHenselian V := Deep.strictHenselian_val V
  have : IsAlgClosed (IsLocalRing.ResidueField V) := (Deep.aic_val V).residueField
  obtain ⟨A₀, _, X₀, f₀, _, _, b₀, hb₀⟩ := exists_smooth_proper_model f
  obtain ⟨D, _, _, _, _, δ, g, _, hg, hgδ⟩ :=
    exists_noetherian_dominated V (ψ.comp A₀.subtype)
  let fD : pullback f₀ (Spec.map (CommRingCat.ofHom δ)) ⟶ Spec (.of D) := pullback.snd _ _
  have hGD : IsUnit (Nat.card G : D) := by
    refine isUnit_of_map_unit g _ ?_
    have := hG.map ψ
    rwa [map_natCast] at this ⊢
  -- the geometric fibre in terms of `D`
  have hD {B : Type} [CommRing B] (χ : D →+* B) :
      IsPullback (pullback.fst fD (Spec.map (CommRingCat.ofHom χ)) ≫ pullback.fst _ _)
        (pullback.snd _ _) f₀ (Spec.map (CommRingCat.ofHom (χ.comp δ))) := by
    rw [CommRingCat.ofHom_comp, Spec.map_comp]
    exact (IsPullback.of_hasPullback fD _).paste_horiz (IsPullback.of_hasPullback f₀ _)
  have hT₀ : IsPullback (i ≫ b₀) π f₀
      (Spec.map (CommRingCat.ofHom ((V.subtype.comp g).comp δ))) := by
    rw [RingHom.comp_assoc, hgδ]
    have := hT.paste_horiz hb₀
    rwa [← Spec.map_comp, ← CommRingCat.ofHom_comp] at this
  let e := hT₀.isoIsPullback _ _ (hD (V.subtype.comp g))
  obtain ⟨Q, q, _, _, j, hj⟩ := extends_valuationSubring V g hg fD (r ≫ e.hom) (ha.comp_iso e) hGD
  -- the valuation ring and `A`
  have hV₀ := hD g
  rw [hgδ, CommRingCat.ofHom_comp, Spec.map_comp] at hV₀
  let m := hb₀.lift _ (pullback.snd fD _ ≫ Spec.map (CommRingCat.ofHom ψ))
    (hV₀.w.trans (Category.assoc _ _ _).symm)
  have hm₁ : m ≫ b₀ = _ := hb₀.lift_fst _ _ _
  have hm₂ : m ≫ f = _ := hb₀.lift_snd _ _ _
  have hm : IsPullback m (pullback.snd _ _) f (Spec.map (CommRingCat.ofHom ψ)) :=
    IsPullback.of_right (by rw [hm₁]; exact hV₀) hm₂ hb₀
  have hj' : IsPullback j r q (e.hom ≫ stageMap fD g (V.subtype.comp g) V.subtype rfl) :=
    .of_iso hj (Iso.refl _) (Iso.refl _) e.symm (Iso.refl _) (by simp) (by simp) (by simp)
      (by simp)
  have h := Extends.trans hj' (extends_of_isLocalHom ψ f hm q)
  convert h using 1
  refine hb₀.hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, hm₁, stageMap_fst_assoc]
    exact (hT₀.isoIsPullback_hom_fst _ _ (hD (V.subtype.comp g))).symm
  · rw [Category.assoc, Category.assoc, hm₂, stageMap_snd_assoc, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp, hT.w]
    exact congrArg (· ≫ _) (hT₀.isoIsPullback_hom_snd _ _ (hD (V.subtype.comp g))).symm

end SectionConjecture.Standard.CoverSpecialization
