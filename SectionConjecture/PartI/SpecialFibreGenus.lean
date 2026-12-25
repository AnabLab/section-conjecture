import SectionConjecture.PartI.SpecialFibreAbel
import SectionConjecture.PartI.SpecialFibreValuation
import SectionConjecture.Standard.GenusConstancy
import SectionConjecture.Standard.RelativePicZero

/-!
# The special fibre of a good model has the genus of the generic fibre (#1031, item 3)

Let `X` be a smooth projective curve over `ℂ_p` with function field `F`, let `𝒳` be a good model of
`X` over `𝒪_{ℂ_p}`, and let `O_Y` be the valuation of the generic point of the special fibre
(`GoodModel.IsSpecialFibreValuation`). Then `κ(O_Y)` and `F` have the same genus
(`GoodModel.IsSpecialFibreValuation.genus_eq`). This is the hypothesis `hgenus` of step D3 of
Lemma 4.1 (`exists_residueDisks_kummer`, `exists_residueCurves_kummer`).
`GoodModel.exists_isSpecialFibreValuation_genus_eq` gives `O_Y` with all the properties that D3
asks for.

The genus is constant in the family `𝒳 → Spec 𝒪_{ℂ_p}` (`Standard.genus_fibre_eq`; Hartshorne,
*Algebraic geometry*, III.9.10). It remains to see that `κ(O_Y)` is the function field of the
special fibre `𝒳.closedCurve` (`GoodModel.exists_generic_closedCurve`).
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing

namespace SectionConjecture

/-- A function field in one variable over an algebraically closed field is the function field of
a curve. -/
theorem isCurveFunctionField_of_isAlgClosed {k E : Type} [Field k] [IsAlgClosed k] [Field E]
    [Algebra k E] (h : TauCeti.IsFunctionField k E) : IsCurveFunctionField k E where
  fg := IntermediateField.fg_top_iff.mpr h.essFiniteType
  trdeg_eq_one := h.trdeg_eq_one
  algClosed x hx := minpoly.mem_range_of_degree_eq_one k x
    (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible hx.isIntegral))

namespace SpecialFibreStalk

/-- A morphism `φ : Spec W → Y` from the spectrum of a local ring that induces an isomorphism of
stalks at the closed point is a monomorphism: it is `Spec 𝒪_{Y,ξ} → Y` up to an isomorphism. -/
theorem mono_of_isIso_stalkMap {W : Type} [CommRing W] [IsLocalRing W] {Y : Scheme.{0}}
    (φ : Spec (.of W) ⟶ Y) (h : IsIso (φ.stalkMap (closedPoint W))) : Mono φ := by
  have : IsIso (Scheme.stalkClosedPointTo φ) := by
    change IsIso (φ.stalkMap (closedPoint W) ≫ (stalkClosedPointIso (.of W)).hom)
    infer_instance
  rw [← Scheme.Spec_stalkClosedPointTo_fromSpecStalk φ]
  infer_instance

/-- A morphism from the spectrum of a field to an integral scheme that hits the generic point is
flat. -/
theorem flat_of_eq_genericPoint {Y : Scheme.{0}} [IsIntegral Y] {E : Type} [Field E]
    (g : Spec (.of E) ⟶ Y) (h : g (closedPoint E) = genericPoint Y) : Flat g := by
  have hfac : ∃ u : Y.presheaf.stalk (g (closedPoint E)) ⟶ CommRingCat.of E,
      Spec.map u ≫ Y.fromSpecStalk (g (closedPoint E)) = g :=
    ⟨Scheme.stalkClosedPointTo g, Scheme.Spec_stalkClosedPointTo_fromSpecStalk g⟩
  rw [h] at hfac
  obtain ⟨u, rfl⟩ := hfac
  let : Field (Y.presheaf.stalk (genericPoint Y)) := inferInstanceAs (Field Y.functionField)
  have : Flat (Spec.map u) := by
    let := u.hom.toAlgebra
    exact Flat.SpecMap_iff.mpr
      (inferInstanceAs (Module.Flat (Y.presheaf.stalk (genericPoint Y)) E))
  infer_instance

end SpecialFibreStalk

namespace SmoothProjCurve.GoodModel

open LocalCover

section General

variable {K : Type} [Field K] {O : ValuationSubring K} {X : SmoothProjCurve K}

/-- **The special fibre of a good model of a curve has the genus of the curve**, over any
valuation subring `O` of a field `K`. Here `F` and `E` are the function fields of the curve and of
the special fibre. -/
theorem genus_closedCurve (𝒳 : X.GoodModel O) {F E : Type} [Field F] [Algebra K F]
    [Field E] [Algebra (ResidueField O) E]
    (hF : IsCurveFunctionField K F) (η : SAV.spec K F ⟶ X.toOver) (hη : Flat η.left ∧ Mono η.left)
    (hE : IsCurveFunctionField (ResidueField O) E)
    (ζ : SAV.spec (ResidueField O) E ⟶ 𝒳.closedCurve.toOver) (hζ : Flat ζ.left ∧ Mono ζ.left) :
    TauCeti.genus (ResidueField O) E = TauCeti.genus K F := by
  have : SmoothOfRelativeDimension 1 𝒳.sch.hom :=
    Scheme.Hom.smoothOfRelativeDimension_iff_rdim.mpr ⟨inferInstance, 𝒳.rdim_eq_one⟩
  have : IsIso 𝒳.generic.hom.left := inferInstanceAs (IsIso ((Over.forget _).map 𝒳.generic.hom))
  have : IsIso 𝒳.generic.inv.left := inferInstanceAs (IsIso ((Over.forget _).map 𝒳.generic.inv))
  have sq := IsPullback.of_hasPullback 𝒳.sch.hom
    (Spec.map (CommRingCat.ofHom (algebraMap O (ResidueField O))))
  have sq' : IsPullback (𝒳.generic.inv.left ≫ pullback.fst _ _) X.toOver.hom 𝒳.sch.hom
      (Spec.map (CommRingCat.ofHom (algebraMap O K))) :=
    IsPullback.of_iso (IsPullback.of_hasPullback 𝒳.sch.hom
      (Spec.map (CommRingCat.ofHom (algebraMap O K))))
      ((Over.forget _).mapIso 𝒳.generic) (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simp [← Over.comp_left_assoc]) (by simp)
      (by simp) (by simp)
  exact Standard.genus_fibre_eq 𝒳.sch.hom (X := 𝒳.closedCurve) (X' := X) sq sq' hE ζ hζ hF η hη

/-- **The residue field at the generic point of the special fibre is the function field of the
special fibre.** Let `φ : Spec W → 𝒳` be a morphism over `Spec O`, for a valuation subring `W`
over `O`, that sends the closed point to a point `ξ` specializing to the whole special fibre `X₀`,
and that is an isomorphism on stalks there. Then `Spec κ(W) → 𝒳` factors through a flat
monomorphism `Spec κ(W) → X₀`. -/
theorem exists_generic_closedCurve (𝒳 : X.GoodModel O) {F : Type} [Field F] [Algebra K F]
    {W : ValuationSubring F} (hW : W.comap (algebraMap K F) = O)
    [Algebra (ResidueField O) (ResidueField W)]
    (hres : (algebraMap (ResidueField O) (ResidueField W)).comp (algebraMap O (ResidueField O)) =
      (residue W).comp (integralMap hW))
    (φ : Spec (.of W) ⟶ 𝒳.sch.left)
    (hφ : φ ≫ 𝒳.sch.hom = Spec.map (CommRingCat.ofHom (integralMap hW)))
    (hξ : ∀ x : 𝒳.sch.left, 𝒳.sch.hom x = closedPoint O → φ (closedPoint W) ⤳ x)
    (hs : IsIso (φ.stalkMap (closedPoint W))) :
    ∃ ζ : SAV.spec (ResidueField O) (ResidueField W) ⟶ 𝒳.closedCurve.toOver,
      Flat ζ.left ∧ Mono ζ.left := by
  let i := Spec.map (CommRingCat.ofHom (algebraMap O (ResidueField O)))
  let j := Spec.map (CommRingCat.ofHom (residue W))
  let t := Spec.map (CommRingCat.ofHom (algebraMap (ResidueField O) (ResidueField W)))
  have hj : (j ≫ φ) ≫ 𝒳.sch.hom = t ≫ i := by
    rw [Category.assoc, hφ, ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      ← CommRingCat.ofHom_comp, hres]
  let a := pullback.fst 𝒳.sch.hom i
  let ζ : Spec (.of (ResidueField W)) ⟶ pullback 𝒳.sch.hom i := pullback.lift (j ≫ φ) t hj
  have hζ : ζ ≫ a = j ≫ φ := pullback.lift_fst _ _ _
  have : IsClosedImmersion i := IsClosedImmersion.spec_of_surjective _ residue_surjective
  have : IsClosedImmersion j := IsClosedImmersion.spec_of_surjective _ residue_surjective
  have : Mono φ := SpecialFibreStalk.mono_of_isIso_stalkMap φ hs
  have : Mono (ζ ≫ a) := by rw [hζ]; infer_instance
  have : GeometricallyIntegral (pullback.snd 𝒳.sch.hom i) :=
    𝒳.closedCurve.geometricallyIntegral
  have : IsIntegral (pullback 𝒳.sch.hom i) :=
    GeometricallyIntegral.isIntegral_of_subsingleton (pullback.snd 𝒳.sch.hom i)
  refine ⟨Over.homMk ζ (pullback.lift_snd _ _ _), ?_, mono_of_mono ζ a⟩
  refine SpecialFibreStalk.flat_of_eq_genericPoint ζ ?_
  have hz : a (ζ (closedPoint (ResidueField W))) = φ (closedPoint W) := by
    have h := congrArg (fun f : Spec (.of (ResidueField W)) ⟶ 𝒳.sch.left ↦
      f (closedPoint (ResidueField W))) hζ
    refine h.trans ?_
    exact congrArg φ (IsLocalRing.comap_closedPoint (residue W))
  refine (Specializes.antisymm ?_ (genericPoint_specializes _)).eq
  rw [← a.isClosedEmbedding.isInducing.specializes_iff, hz]
  refine hξ _ ?_
  change (a ≫ 𝒳.sch.hom) _ = _
  rw [pullback.condition]
  exact (congrArg i (Subsingleton.elim _ (closedPoint (ResidueField O)))).trans
    (IsLocalRing.comap_closedPoint (residue O))

end General

variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra ℂ_[p] F] {X : SmoothProjCurve ℂ_[p]}

/-- **The residue field of `O_Y` is the function field of the special fibre:** there is a flat
monomorphism from its spectrum to the special fibre. -/
theorem IsSpecialFibreValuation.exists_generic {𝒳 : X.GoodModel (PadicComplexInt p)}
    {η : SAV.spec ℂ_[p] F ⟶ X.toOver} {OY : OverInt p F} (hY : 𝒳.IsSpecialFibreValuation η OY) :
    ∃ ζ : SAV.spec (κ p) (ResidueField OY.1) ⟶ 𝒳.closedCurve.toOver,
      Flat ζ.left ∧ Mono ζ.left := by
  obtain ⟨φ, h₁, h₂, h₃⟩ := hY
  refine exists_generic_closedCurve 𝒳 OY.2 rfl φ ?_ h₂ h₃
  -- `φ` is a morphism over `𝒪_{ℂ_p}`, since its restriction to `Spec F` is one.
  have hg : 𝒳.genericPoint η ≫ 𝒳.sch.hom = Spec.map (CommRingCat.ofHom
      ((algebraMap ℂ_[p] F).comp (algebraMap (PadicComplexInt p) ℂ_[p]))) := by
    have h₁ := Over.w 𝒳.generic.inv
    have h₂ := Over.w η
    simp only [Over.pullback_obj_hom] at h₁
    rw [genericPoint, Category.assoc, Category.assoc, pullback.condition, ← Category.assoc
      𝒳.generic.inv.left, h₁, ← Category.assoc, h₂]
    simp [SAV.spec, ← Spec.map_comp]
  obtain ⟨a, ha⟩ := Spec.map_surjective (φ ≫ 𝒳.sch.hom)
  rw [← h₁, Category.assoc, ← ha, ← Spec.map_comp] at hg
  rw [← ha]
  congr 1
  ext o : 2
  apply Subtype.ext
  exact congrArg (fun f ↦ f.hom o) (Spec.map_injective hg)

/-- **The special fibre has the genus of the generic fibre** (#1031, item 3): the hypothesis
`hgenus` of D3 (`exists_residueDisks_kummer`, `exists_residueCurves_kummer`). -/
theorem IsSpecialFibreValuation.genus_eq (hF : TauCeti.IsFunctionField ℂ_[p] F)
    {𝒳 : X.GoodModel (PadicComplexInt p)} {η : SAV.spec ℂ_[p] F ⟶ X.toOver}
    (hη : Flat η.left ∧ Mono η.left) {OY : OverInt p F} (hY : 𝒳.IsSpecialFibreValuation η OY)
    (hF0 : TauCeti.IsFunctionField (κ p) (ResidueField OY.1)) :
    TauCeti.genus (κ p) (ResidueField OY.1) = TauCeti.genus ℂ_[p] F := by
  obtain ⟨ζ, hζ⟩ := hY.exists_generic
  exact 𝒳.genus_closedCurve (isCurveFunctionField_of_isAlgClosed hF) η hη
    (isCurveFunctionField_of_isAlgClosed hF0) ζ hζ

/-- **The input of D3 from a good model.** The valuation `O_Y` of the generic point of the special
fibre exists, and its residue field is a function field in one variable with the genus of `F`. -/
theorem exists_isSpecialFibreValuation_genus_eq (hF : TauCeti.IsFunctionField ℂ_[p] F)
    (𝒳 : X.GoodModel (PadicComplexInt p)) (η : SAV.spec ℂ_[p] F ⟶ X.toOver)
    (hη : Flat η.left ∧ Mono η.left) :
    ∃ OY : OverInt p F, 𝒳.IsSpecialFibreValuation η OY ∧
      TauCeti.IsFunctionField (κ p) (ResidueField OY.1) ∧
      TauCeti.genus (κ p) (ResidueField OY.1) = TauCeti.genus ℂ_[p] F := by
  obtain ⟨OY, hY, hF0⟩ := exists_isSpecialFibreValuation hF 𝒳 η hη
  exact ⟨OY, hY, hF0, hY.genus_eq hF hη hF0⟩

end SmoothProjCurve.GoodModel

end SectionConjecture
