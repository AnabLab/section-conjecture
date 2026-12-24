import SectionConjecture.PartI.AbelPoint

/-!
# Detecting residue graphs by a based Abel map

In draft §8, Lemma 8.2 (`lem:graph`), a graph condition is an abelian test by the Abel map of
the target curve. Reducing the generic Abel value along a residue map with maximal domain gives
the Abel value of the point of the curve that the residue map defines. That point is the stalk
at the centre followed by the residue map, so it determines the domain and the values of the
residue map on the function field. An Abel map that separates points over every field
therefore detects residue graphs.
-/

namespace SectionConjecture.PointKummer

open AlgebraicGeometry CategoryTheory IsLocalRing
open SAV (spec specMap)

noncomputable section

variable {L E : Type} [Field L] [Field E] [Algebra L E]

private theorem isSeparated_model (X : SmoothProjCurve L) : X.toOver.left.IsSeparated :=
  ⟨by
    rw [← Limits.terminal.comp_from X.toOver.hom]
    infer_instance⟩

private theorem isDominant_spec (V : ValuationSubring E) :
    IsDominant (Spec.map (CommRingCat.ofHom (algebraMap V E))) := by
  refine ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical (algebraMap V E)).mpr ?_⟩
  rw [(RingHom.injective_iff_ker_eq_bot (algebraMap V E)).mp Subtype.val_injective]
  exact bot_le

/-- Every extension of the generic map of a model over a valuation ring of the function field
factors through the stalk at its centre, and identifies that stalk with the valuation ring
inside the function field. -/
theorem exists_lift_stalk [CharZero L] (hE : IsCurveFunctionField L E) (X : SmoothProjCurve L)
    [AlgebraicGeometry.IsIntegral X.toOver.left] [IsLocallyNoetherian X.toOver.left]
    (η₀ : spec L E ⟶ X.toOver) (hflat : Flat η₀.left) (hmono : Mono η₀.left) :
    ∃ t : E ≃+* X.toOver.left.functionField,
      ∀ V : ValuationSubring E, (∀ c : L, algebraMap L E c ∈ V) →
        ∀ l : Spec (.of V) ⟶ X.toOver.left,
          Spec.map (CommRingCat.ofHom (algebraMap V E)) ≫ l = η₀.left →
            ∃ (x : X.toOver.left) (g : X.toOver.left.presheaf.stalk x ≃+* V),
              (∀ a, (g a : E) = t.symm (algebraMap _ X.toOver.left.functionField a)) ∧
              Spec.map (CommRingCat.ofHom g.toRingHom) ≫ X.toOver.left.fromSpecStalk x = l := by
  obtain ⟨e, t, hgen, hcod⟩ := X.exists_model_stalks η₀ hflat hmono
  refine ⟨t, fun V hc l hl ↦ ?_⟩
  by_cases hV : V = ⊤
  · have hsurj : Function.Surjective (algebraMap V E) := fun y ↦
      ⟨⟨y, hV ▸ (trivial : y ∈ (⊤ : ValuationSubring E))⟩, rfl⟩
    let u := RingEquiv.ofBijective (algebraMap V E) ⟨Subtype.val_injective, hsurj⟩
    let g : X.toOver.left.presheaf.stalk (genericPoint X.toOver.left) ≃+* V :=
      t.symm.trans u.symm
    have hu (y : E) : ((u.symm y : V) : E) = y := u.apply_symm_apply y
    refine ⟨genericPoint _, g, fun a ↦ ?_, ?_⟩
    · refine (hu _).trans (congrArg t.symm ?_)
      change a = (X.toOver.left.presheaf.stalkSpecializes _).hom a
      rw [TopCat.Presheaf.stalkSpecializes_refl]
      rfl
    · have := isSeparated_model X
      have := isDominant_spec V
      apply ext_of_isDominant (Spec.map (CommRingCat.ofHom (algebraMap V E)))
      have hcomp : CommRingCat.ofHom g.toRingHom ≫ CommRingCat.ofHom (algebraMap V E) =
          CommRingCat.ofHom t.symm.toRingHom := by
        ext a
        exact hu _
      rw [hl, ← hgen, ← Spec.map_comp_assoc, hcomp]
  · have : CharZero E := charZero_of_injective_algebraMap (algebraMap L E).injective
    let : WeilCurves.FunctionField.IsFunctionField L E := hE.isFunctionField
    let Q₀ : WeilCurves.FunctionField.Place L E := ⟨V, hV, hc⟩
    let P := Place.ofWC Q₀
    have hP (y : E) : y ∈ V ↔ 0 ≤ P.ord y :=
      Q₀.mem_iff_ord_nonneg.trans
        ⟨fun h ↦ h.elim (fun h0 ↦ by rw [h0, P.ord_zero]) id, Or.inr⟩
    obtain ⟨g, hg, hext⟩ := hcod P V hP l hl
    exact ⟨_, g, hg, hext⟩

/-- Two points of a model given by local maps on valuation rings of the function field, each
extending the generic map, agree exactly when the local maps have the same domain and the same
values. -/
theorem lift_point_eq_iff [CharZero L] (hE : IsCurveFunctionField L E) (X : SmoothProjCurve L)
    [AlgebraicGeometry.IsIntegral X.toOver.left] [IsLocallyNoetherian X.toOver.left]
    (η₀ : spec L E ⟶ X.toOver) (hflat : Flat η₀.left) (hmono : Mono η₀.left)
    {R : Type} [Field R] {V₁ V₂ : ValuationSubring E}
    (hc₁ : ∀ c : L, algebraMap L E c ∈ V₁) (hc₂ : ∀ c : L, algebraMap L E c ∈ V₂)
    (s₁ : V₁ →+* R) (s₂ : V₂ →+* R) [IsLocalHom s₁] [IsLocalHom s₂]
    (l₁ : Spec (.of V₁) ⟶ X.toOver.left) (l₂ : Spec (.of V₂) ⟶ X.toOver.left)
    (hl₁ : Spec.map (CommRingCat.ofHom (algebraMap V₁ E)) ≫ l₁ = η₀.left)
    (hl₂ : Spec.map (CommRingCat.ofHom (algebraMap V₂ E)) ≫ l₂ = η₀.left) :
    Spec.map (CommRingCat.ofHom s₁) ≫ l₁ = Spec.map (CommRingCat.ofHom s₂) ≫ l₂ ↔
      ∀ (y : E) (z : R), (∃ h : y ∈ V₁, s₁ ⟨y, h⟩ = z) ↔ ∃ h : y ∈ V₂, s₂ ⟨y, h⟩ = z := by
  constructor
  · intro h
    obtain ⟨t, ht⟩ := exists_lift_stalk hE X η₀ hflat hmono
    obtain ⟨x₁, g₁, hg₁, he₁⟩ := ht V₁ hc₁ l₁ hl₁
    obtain ⟨x₂, g₂, hg₂, he₂⟩ := ht V₂ hc₂ l₂ hl₂
    have : IsLocalHom g₁.toRingHom := isLocalHom_of_leftInverse g₁.symm.toRingHom g₁.left_inv
    have : IsLocalHom g₂.toRingHom := isLocalHom_of_leftInverse g₂.symm.toRingHom g₂.left_inv
    let f₁ := CommRingCat.ofHom g₁.toRingHom ≫ CommRingCat.ofHom s₁
    let f₂ := CommRingCat.ofHom g₂.toRingHom ≫ CommRingCat.ofHom s₂
    have hf₁ : IsLocalHom f₁.hom := RingHom.isLocalHom_comp s₁ g₁.toRingHom
    have hf₂ : IsLocalHom f₂.hom := RingHom.isLocalHom_comp s₂ g₂.toRingHom
    have key : (SpecToEquivOfLocalRing X.toOver.left (.of R)).symm ⟨x₁, f₁, hf₁⟩ =
        (SpecToEquivOfLocalRing X.toOver.left (.of R)).symm ⟨x₂, f₂, hf₂⟩ := by
      simp only [SpecToEquivOfLocalRing_symm_apply, f₁, f₂, Spec.map_comp, Category.assoc,
        he₁, he₂]
      exact h
    obtain ⟨hx, hf⟩ := SpecToEquivOfLocalRing_eq_iff.mp ((Equiv.injective _) key)
    dsimp only at hx hf
    subst hx
    simp only [TopCat.Presheaf.stalkCongr_hom, TopCat.Presheaf.stalkSpecializes_refl,
      Category.id_comp] at hf
    have hfa (a : X.toOver.left.presheaf.stalk x₁) : s₁ (g₁ a) = s₂ (g₂ a) :=
      congrArg (fun φ : X.toOver.left.presheaf.stalk x₁ ⟶ CommRingCat.of R ↦ φ.hom a) hf
    have hval (a : X.toOver.left.presheaf.stalk x₁) : ((g₁ a : V₁) : E) = g₂ a :=
      (hg₁ a).trans (hg₂ a).symm
    intro y z
    constructor
    · rintro ⟨hy, rfl⟩
      obtain ⟨a, ha⟩ := g₁.surjective ⟨y, hy⟩
      have h2 : ((g₂ a : V₂) : E) = y := (hval a).symm.trans (congrArg Subtype.val ha)
      refine ⟨h2 ▸ (g₂ a).2, ?_⟩
      have h2' : (⟨y, h2 ▸ (g₂ a).2⟩ : V₂) = g₂ a := Subtype.ext h2.symm
      rw [h2', ← hfa a, ha]
    · rintro ⟨hy, rfl⟩
      obtain ⟨a, ha⟩ := g₂.surjective ⟨y, hy⟩
      have h1 : ((g₁ a : V₁) : E) = y := (hval a).trans (congrArg Subtype.val ha)
      refine ⟨h1 ▸ (g₁ a).2, ?_⟩
      have h1' : (⟨y, h1 ▸ (g₁ a).2⟩ : V₁) = g₁ a := Subtype.ext h1.symm
      rw [h1', hfa a, ha]
  · intro hgr
    have hV : V₁ = V₂ := by
      ext y
      exact ⟨fun hy ↦ ((hgr y _).mp ⟨hy, rfl⟩).1, fun hy ↦ ((hgr y _).mpr ⟨hy, rfl⟩).1⟩
    subst hV
    have hs : s₁ = s₂ := RingHom.ext fun v ↦ by
      obtain ⟨_, e⟩ := (hgr v _).mp ⟨v.2, rfl⟩
      exact e.symm
    subst hs
    have := isSeparated_model X
    have := isDominant_spec V₁
    rw [ext_of_isDominant (Spec.map (CommRingCat.ofHom (algebraMap V₁ E))) (hl₁.trans hl₂.symm)]

/-- Reducing the generic value of a morphism to an abelian variety along a residue map with
maximal domain is its value at the point that the residue map defines, by properness. -/
theorem exists_reduce_point (X : SmoothProjCurve L) (η₀ : spec L E ⟶ X.toOver)
    (A : SAV.AbVar L) (a : X.toOver ⟶ A.sch) (W : ValuationSubring (Ω E)) [Algebra L W]
    [IsScalarTower L W (Ω E)] {C : Type} [Field C] [Algebra L C] (r : W →ₐ[L] C)
    (hmax : ∀ z : W, r z ≠ 0 → (z : Ω E)⁻¹ ∈ W) :
    ∃ (_ : ∀ c : L, algebraMap L E c ∈ W.comap (algebraMap E (Ω E)))
      (y : spec L C ⟶ X.toOver) (l : Spec (.of (W.comap (algebraMap E (Ω E)))) ⟶ X.toOver.left)
      (s : W.comap (algebraMap E (Ω E)) →+* C), IsLocalHom s ∧
      Spec.map (CommRingCat.ofHom (algebraMap _ E)) ≫ l = η₀.left ∧
      (∀ v, s v = r ⟨algebraMap E (Ω E) v, v.2⟩) ∧
      y.left = Spec.map (CommRingCat.ofHom s) ≫ l ∧
      reduce A r (A.map (IsScalarTower.toAlgHom L E (Ω E)) (Additive.ofMul (η₀ ≫ a))) =
        Additive.ofMul (y ≫ a) := by
  let b := IsScalarTower.toAlgHom L E (Ω E)
  let V := W.comap (algebraMap E (Ω E))
  have hconst (x : L) : algebraMap L E x ∈ V := by
    change b (algebraMap L E x) ∈ W
    rw [b.commutes, IsScalarTower.algebraMap_apply L W (Ω E)]
    exact (algebraMap L W x).property
  let : Algebra L V := ((algebraMap L E).codRestrict V.toSubring hconst).toAlgebra
  have : IsScalarTower L V E := .of_algebraMap_eq fun _ ↦ rfl
  let inclV := IsScalarTower.toAlgHom L V E
  let inclW := IsScalarTower.toAlgHom L W (Ω E)
  let d : V →ₐ[L] W :=
    ⟨(b.toRingHom.comp V.subtype).codRestrict W.toSubring (fun z ↦ z.2),
      fun x ↦ Subtype.ext ((b.commutes x).trans
        (IsScalarTower.algebraMap_apply L W (Ω E) x))⟩
  let s := r.comp d
  have hs : IsLocalHom s.toRingHom := by
    refine ⟨fun v hv ↦ ?_⟩
    have h0 : (v : E) ≠ 0 := by
      intro he
      exact hv.ne_zero (by rw [show v = 0 from Subtype.ext he, map_zero])
    have hinv : (v : E)⁻¹ ∈ V := by
      change b ((v : E)⁻¹) ∈ W
      rw [map_inv₀]
      exact hmax (d v) hv.ne_zero
    exact isUnit_iff_exists_inv.mpr ⟨⟨(v : E)⁻¹, hinv⟩, Subtype.ext (mul_inv_cancel₀ h0)⟩
  obtain ⟨l, hl⟩ := SectionConjecture.exists_valuativeLift V η₀
  let y := specMap s ≫ l
  let z : A.Point W := Additive.ofMul (specMap d ≫ l ≫ a)
  have hcomp : inclW.comp d = b.comp inclV := AlgHom.ext fun _ ↦ rfl
  have hz : A.map inclW z = A.map b (Additive.ofMul (η₀ ≫ a)) := by
    apply congrArg Additive.ofMul
    change specMap inclW ≫ specMap d ≫ l ≫ a = specMap b ≫ η₀ ≫ a
    rw [← Category.assoc, ← SAV.specMap_comp, hcomp, SAV.specMap_comp, Category.assoc,
      ← Category.assoc (specMap inclV), hl]
  have hred : reduce A r (A.map b (Additive.ofMul (η₀ ≫ a))) =
      (Additive.ofMul (y ≫ a) : A.Point C) := by
    rw [← hz, reduce_map_of_lift]
    apply congrArg Additive.ofMul
    change specMap r ≫ specMap d ≫ l ≫ a = (specMap s ≫ l) ≫ a
    rw [← Category.assoc, ← SAV.specMap_comp, Category.assoc]
  exact ⟨hconst, y, l.left, s.toRingHom, hs, congrArg Over.Hom.left hl, fun _ ↦ rfl, rfl, hred⟩

end

end SectionConjecture.PointKummer

namespace SectionConjecture

/-- A place is rational if every element of its valuation ring is congruent to a constant. -/
theorem Place.isRational_of_forall_exists_sub_mem {K F : Type} [Field K] [Field F]
    [Algebra K F] {P : Place K F}
    (h : ∀ a ∈ P.valuationSubring, ∃ k : K, a - algebraMap K F k ∈ P.maxSubmodule) :
    P.IsRational := by
  have h1 : (1 : F) ∈ P.intSubmodule := .inr P.ord_one.ge
  have hne : (Submodule.Quotient.mk ⟨1, h1⟩ :
      P.intSubmodule ⧸ P.maxSubmodule.comap P.intSubmodule.subtype) ≠ 0 := by
    rw [Ne, Submodule.Quotient.mk_eq_zero]
    rintro (h | h)
    · exact one_ne_zero h
    · rw [Submodule.subtype_apply, P.ord_one] at h
      exact lt_irrefl _ h
  refine (finrank_eq_one_iff_of_nonzero' _ hne).mpr fun w ↦ ?_
  obtain ⟨⟨a, ha⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ w
  obtain ⟨k, hk⟩ := h a ha
  refine ⟨k, ?_⟩
  rw [← Submodule.Quotient.mk_smul, eq_comm, Submodule.Quotient.eq]
  simpa [Algebra.smul_def] using hk

end SectionConjecture

namespace SectionConjecture.PartI

open AlgebraicGeometry CategoryTheory

/-- Restrict an ambient valuation to a curve field and identify the normalized
place. If every residue is represented by a scalar, the place is rational. -/
theorem exists_rational_place_of_residue {k E N : Type} [Field k] [CharZero k]
    [Field E] [Field N] [Algebra k E] (hE : IsCurveFunctionField k E)
    (e : E →+* N) (W : ValuationSubring N) (hk : ∀ a : k, e (algebraMap k E a) ∈ W)
    (hn : ∃ a : E, e a ∉ W)
    (hres : ∀ x : E, e x ∈ W → ∃ a : k, W.valuation (e x - e (algebraMap k E a)) < 1) :
    ∃ P : Place k E, P.IsRational ∧
      (∀ x, e x ∈ W ↔ x ∈ P.valuationSubring) ∧
      (∀ x, W.valuation (e x) < 1 ↔ x ∈ P.maxSubmodule) := by
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  let : WeilCurves.FunctionField.IsFunctionField k E := hE.isFunctionField
  let Q : WeilCurves.FunctionField.Place k E :=
    ⟨W.comap e, fun h ↦ by
      obtain ⟨a, ha⟩ := hn
      exact ha (show a ∈ W.comap e from h ▸ trivial), hk⟩
  let P := Place.ofWC Q
  have hP (x : E) : e x ∈ W ↔ x ∈ P.valuationSubring := Q.mem_iff_ord_nonneg
  have hlt (x : E) : W.valuation (e x) < 1 ↔ x ∈ P.maxSubmodule := by
    by_cases h0 : x = 0
    · simp [h0]
    have hv (y : E) : W.valuation (e y) ≤ 1 ↔ y ∈ P.valuationSubring :=
      (W.valuation_le_one_iff _).trans (hP y)
    have hpos : 0 < W.valuation (e x) := zero_lt_iff.mpr (by simp [h0])
    have hh := hv x⁻¹
    rw [map_inv₀, map_inv₀, inv_le_one₀ hpos, P.mem_valuationSubring_iff,
      P.ord_inv h0, or_iff_right (inv_ne_zero h0), neg_nonneg] at hh
    rw [← not_le, hh]
    change ¬ P.ord x ≤ 0 ↔ (x = 0 ∨ 0 < P.ord x)
    simp [h0]
  refine ⟨P, Place.isRational_of_forall_exists_sub_mem ?_, hP, hlt⟩
  intro x hx
  obtain ⟨a, ha⟩ := hres x ((hP x).mpr hx)
  refine ⟨a, (hlt _).mp ?_⟩
  simpa only [map_sub] using ha

/-- **The based Abel map detects residue graphs** (draft §8, `lem:graph`, first paragraph:
"A graph condition is an abelian test by the Abel difference on the target curve"). On a curve
of positive genus with a rational point, the generic value of the Abel map based at that point
has equal specializations along two residue maps with maximal domains exactly when the residue
maps have the same domain and the same values on the function field. -/
theorem exists_abel_graph {L E : Type} [Field L] [CharZero L] [Field E] [Algebra L E]
    (hE : IsCurveFunctionField L E) (hg : genus L E ≠ 0) {P : Place L E} (hP : P.IsRational) :
    ∃ (A : SAV.AbVar L) (a : A.Point E),
      ∀ (W₁ W₂ : ValuationSubring (Ω E)) [Algebra L W₁] [IsScalarTower L W₁ (Ω E)]
        [Algebra L W₂] [IsScalarTower L W₂ (Ω E)] (R : Type) [Field R] [Algebra L R]
        (r₁ : W₁ →ₐ[L] R) (r₂ : W₂ →ₐ[L] R),
        (∀ z, r₁ z ≠ 0 → (z : Ω E)⁻¹ ∈ W₁) → (∀ z, r₂ z ≠ 0 → (z : Ω E)⁻¹ ∈ W₂) →
          (PointKummer.reduce A r₁ (A.map (IsScalarTower.toAlgHom L E (Ω E)) a) =
              PointKummer.reduce A r₂ (A.map (IsScalarTower.toAlgHom L E (Ω E)) a) ↔
            ∀ (y : E) (z : R), (∃ h : algebraMap E (Ω E) y ∈ W₁, r₁ ⟨_, h⟩ = z) ↔
              ∃ h : algebraMap E (Ω E) y ∈ W₂, r₂ ⟨_, h⟩ = z) := by
  obtain ⟨X, η₀, hflat, hmono⟩ := hE.exists_smoothProjCurve
  obtain ⟨A, a, -, ha⟩ :=
    X.exists_abel_injective hE hg η₀ hflat hmono (PointKummer.centre η₀ hP)
  have : AlgebraicGeometry.IsIntegral X.toOver.left :=
    GeometricallyIntegral.isIntegral_of_subsingleton X.toOver.hom
  have : IsLocallyNoetherian X.toOver.left :=
    LocallyOfFiniteType.isLocallyNoetherian X.toOver.hom
  refine ⟨A, Additive.ofMul (η₀ ≫ a), fun W₁ W₂ _ _ _ _ R _ _ r₁ r₂ hm₁ hm₂ ↦ ?_⟩
  obtain ⟨hc₁, y₁, l₁, s₁, hs₁, hl₁, hv₁, hy₁, hr₁⟩ :=
    PointKummer.exists_reduce_point X η₀ A a W₁ r₁ hm₁
  obtain ⟨hc₂, y₂, l₂, s₂, hs₂, hl₂, hv₂, hy₂, hr₂⟩ :=
    PointKummer.exists_reduce_point X η₀ A a W₂ r₂ hm₂
  rw [hr₁, hr₂]
  refine ((ha R).eq_iff.trans ?_).trans
    ((PointKummer.lift_point_eq_iff hE X η₀ hflat hmono hc₁ hc₂ s₁ s₂ l₁ l₂ hl₁ hl₂).trans ?_)
  · rw [← hy₁, ← hy₂]
    exact ⟨fun h ↦ by rw [h], Over.OverMorphism.ext⟩
  · simp only [hv₁, hv₂]
    exact Iff.rfl

end SectionConjecture.PartI
