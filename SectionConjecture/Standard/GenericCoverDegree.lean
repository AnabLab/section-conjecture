import SectionConjecture.Curves.ModelPlaces
import SectionConjecture.PartI.LocalCoverDeck
import OAI.NumberTheory.Transcendence.Geo.Smooth.Reduced

/-!
# Generic fibres and the degree of the Abel pullback

In draft §5, lines 9–12, the geometric deck group is the torsion of the Jacobian.
We embed the generic fibre of a finite étale cover into an algebraically closed
field. For an Abel pullback, translation by distinct torsion points gives distinct
endomorphisms of the extension field, bounding its degree from below.
-/

namespace SectionConjecture.Standard

open AlgebraicGeometry CategoryTheory Limits SAV

noncomputable section

/-- A surjective finite étale morphism from an integral scheme has a finite field extension as
its fibre over a flat monomorphism from a field. In an algebraically closed ambient field,
that fibre can be realized by an intermediate field containing the given base field. -/
theorem exists_genericPoint_of_finiteEtale {k T : Type} [Field k] [Field T] [Algebra k T]
    [IsAlgClosed T] (E : IntermediateField k T) {X Y : Over (Spec (.of k))}
    [IsIntegral Y.left] (b : spec k E ⟶ X) [Flat b.left] [Mono b.left]
    (f : Y ⟶ X) [IsFinite f.left] [Etale f.left] [Surjective f.left] :
    ∃ (N : IntermediateField k T) (h : E ≤ N) (η : spec k N ⟶ Y),
      Flat η.left ∧ Mono η.left ∧ η ≫ f = specMap (IntermediateField.inclusion h) ≫ b := by
  let W := pullback f.left b.left
  let w₁ : W ⟶ Y.left := pullback.fst f.left b.left
  let w₂ : W ⟶ Spec (.of E) := pullback.snd f.left b.left
  have hw : w₁ ≫ f.left = w₂ ≫ b.left := pullback.condition
  have : Flat w₁ := inferInstanceAs (Flat (pullback.fst f.left b.left))
  have : Mono w₁ := inferInstanceAs (Mono (pullback.fst f.left b.left))
  have : IsFinite w₂ := inferInstanceAs (IsFinite (pullback.snd f.left b.left))
  have : Etale w₂ := inferInstanceAs (Etale (pullback.snd f.left b.left))
  have : Surjective w₂ := inferInstanceAs (Surjective (pullback.snd f.left b.left))
  have : Nonempty W := (w₂.surjective (IsLocalRing.closedPoint E)).nonempty
  have : DiscreteTopology W := isDiscrete_univ_iff.mp (by
    have htop : ({IsLocalRing.closedPoint E} : Set (Spec (.of E))) = Set.univ :=
      Set.eq_univ_of_forall fun x ↦ Set.mem_singleton_iff.mpr (Subsingleton.elim x _)
    rw [← Set.preimage_univ (f := ⇑w₂), ← htop]
    exact w₂.isDiscrete_preimage_singleton (IsLocalRing.closedPoint E))
  have hgen (x : W) : w₁ x = genericPoint Y.left := by
    obtain ⟨y, hy, he⟩ := Flat.generalizingMap w₁
      (genericPoint_specializes (w₁ x))
    rwa [specializes_iff_eq.mp hy] at he
  have : Subsingleton W := ⟨fun x y ↦ w₁.injective ((hgen x).trans (hgen y).symm)⟩
  have : IrreducibleSpace W := { toNonempty := inferInstance }
  have : IsReduced W := Smooth.isReduced w₂
  have : IsIntegral W := isIntegral_of_irreducibleSpace_of_isReduced W
  let L := Γ(W, ⊤)
  let : Field L := (isField_of_isIntegral_of_subsingleton W).toField
  let α : CommRingCat.of E ⟶ L := Spec.preimage (W.isoSpec.inv ≫ w₂)
  have hα : Spec.map α = W.isoSpec.inv ≫ w₂ := Spec.map_preimage _
  let : Algebra E L := α.hom.toAlgebra
  have : Module.Finite E L := RingHom.finite_algebraMap.mp
    ((IsFinite.SpecMap_iff α).mp (by rw [hα]; infer_instance))
  have torsionFree (A : Type) [Field A] [Algebra E A] : Module.IsTorsionFree E A :=
    .of_smul_eq_zero fun a x h ↦ by
      rw [Algebra.smul_def, mul_eq_zero] at h
      exact h.imp (fun ha ↦ (algebraMap E A).injective (ha.trans (map_zero _).symm)) id
  have : Module.IsTorsionFree E L := torsionFree L
  have : Module.IsTorsionFree E T := torsionFree T
  let j : L →ₐ[E] T := IsAlgClosed.lift
  let N : IntermediateField k T := j.fieldRange.restrictScalars k
  have hEN : E ≤ N := fun x hx ↦ AlgHom.mem_fieldRange.mpr
    ⟨algebraMap E L ⟨x, hx⟩, j.commutes ⟨x, hx⟩⟩
  let i : L ≃+* N := (AlgEquiv.ofInjectiveField j).toRingEquiv
  let v : Spec (.of N) ⟶ W := Spec.map i.toCommRingCatIso.hom ≫ W.isoSpec.inv
  have : IsIso v := inferInstanceAs (IsIso (Spec.map i.toCommRingCatIso.hom ≫ W.isoSpec.inv))
  have hmap : v ≫ w₂ = (specMap (IntermediateField.inclusion hEN)).left := by
    rw [show v = Spec.map i.toCommRingCatIso.hom ≫ W.isoSpec.inv from rfl, Category.assoc, ← hα,
      ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun x ↦ by
      change i (α.hom x) = IntermediateField.inclusion hEN x
      exact Subtype.ext (j.commutes x)))
  have hcomp : (v ≫ w₁) ≫ f.left = (specMap (IntermediateField.inclusion hEN)).left ≫ b.left := by
    rw [Category.assoc, hw, ← Category.assoc, hmap]
  let η : spec k N ⟶ Y := Over.homMk (v ≫ w₁) (by
    change (v ≫ w₁) ≫ Y.hom = (spec k N).hom
    rw [← Over.w f, ← Category.assoc, hcomp, Category.assoc, Over.w b, Over.w])
  exact ⟨N, hEN, η, inferInstanceAs (Flat (v ≫ w₁)), inferInstanceAs (Mono (v ≫ w₁)),
    Over.OverMorphism.ext hcomp⟩

end

end SectionConjecture.Standard

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry
open scoped CategoryTheory.Obj

namespace SectionConjecture.Standard

variable {K k E N : Type} [Field K] [Field k] [Field E] [Field N]

private theorem generic_lift_over {Y X : Scheme.{0}} [AlgebraicGeometry.IsIntegral Y]
    [Algebra E N] (η η' : Spec (.of N) ⟶ Y) [Flat η] [Mono η] [Flat η'] [Mono η']
    (π : Y ⟶ X) (x : Spec (.of E) ⟶ X) [Mono x]
    (h : η ≫ π = Spec.map (CommRingCat.ofHom (algebraMap E N)) ≫ x)
    (h' : η' ≫ π = η ≫ π) :
    ∃ g : N →ₐ[E] N, Spec.map (CommRingCat.ofHom (g : N →+* N)) ≫ η = η' := by
  obtain ⟨u, hu, he⟩ := SmoothProjCurve.exists_stalk_spec_map η
  obtain ⟨v, _, hf⟩ := SmoothProjCurve.exists_stalk_spec_map η'
  obtain ⟨a, ha₀⟩ := Spec.map_surjective (Spec.map v ≫ inv (Spec.map u))
  have ha : Spec.map a ≫ η = η' := by
    rw [ha₀, ← he, Category.assoc, IsIso.inv_hom_id_assoc, hf]
  have hb : CommRingCat.ofHom (algebraMap E N) ≫ a = CommRingCat.ofHom (algebraMap E N) := by
    apply Spec.map_injective
    rw [Spec.map_comp]
    apply (cancel_mono x).mp
    rw [Category.assoc, ← h, ← Category.assoc, ha, h']
  exact ⟨{ a.hom with commutes' := fun t ↦ DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hb) t }, ha⟩

open LocalCover
open scoped CategoryTheory.MonObj

variable [Algebra K k] {X : SmoothProjCurve K} (𝒥 : X.AbelJacobiSystem) (z : X.Point k)

private theorem translation_injective [Algebra k N] (m : ℕ) (u : SAV.spec k N ⟶ cover 𝒥 z m) :
    Function.Injective fun t ↦ u ≫ (deck 𝒥 z m t).hom := by
  intro s t h
  have he := congrArg (fun r ↦ r ≫ toJac 𝒥 z m) h
  simp only [deck_hom, Category.assoc, translate_toJac, MonObj.comp_mul, comp_toUnit_assoc,
    mul_right_inj] at he
  have hv := congrArg (toJacOver 𝒥) he
  rw [toJacOver_jacPoint, toJacOver_jacPoint] at hv
  have ha := congrArg (fun r ↦ r.left) hv
  change Spec.map (CommRingCat.ofHom (algebraMap k N)) ≫
      (𝟙 _ ≫ (ptHom 𝒥 (s.toAdd.val)).left) =
    Spec.map (CommRingCat.ofHom (algebraMap k N)) ≫
      (𝟙 _ ≫ (ptHom 𝒥 (t.toAdd.val)).left) at ha
  have : Surjective (Spec.map (CommRingCat.ofHom (algebraMap k N))) :=
    ⟨Function.surjective_to_subsingleton _⟩
  have := Flat.epi_of_flat_of_surjective (Spec.map (CommRingCat.ofHom (algebraMap k N)))
  rw [Category.id_comp, Category.id_comp, cancel_epi] at ha
  exact Multiplicative.toAdd.injective
    (Subtype.ext (Additive.toMul.injective (Over.OverMorphism.ext ha)))

/-- Over the generic point of the base, the translations by torsion points of the
Jacobian give distinct endomorphisms of the extension field (draft §5, lines 11–12). -/
theorem card_torsion_le_cover_degree [Algebra k E] [Algebra k N] [Algebra E N]
    [IsScalarTower k E N] [FiniteDimensional E N] (m : ℕ)
    (P : SmoothProjCurve k) (e : P.toOver ≅ cover 𝒥 z m)
    (b : SAV.spec k E ⟶ X.baseChange k) (hb : Mono b.left)
    (u : SAV.spec k N ⟶ P.toOver) (hu : Flat u.left ∧ Mono u.left)
    (hproj : u ≫ e.hom ≫ toCurve 𝒥 z m = SAV.specMap (IsScalarTower.toAlgHom k E N) ≫ b) :
    Nat.card (AddSubgroup.torsionBy ((ofTC 𝒥.J).Point k) (m : ℤ)) ≤ Module.finrank E N := by
  let T := Multiplicative (AddSubgroup.torsionBy ((ofTC 𝒥.J).Point k) (m : ℤ))
  let a (t : T) := e ≪≫ deck 𝒥 z m t ≪≫ e.symm
  let v (t : T) := u ≫ (a t).hom
  have hv (t : T) : v t ≫ e.hom = (u ≫ e.hom) ≫ (deck 𝒥 z m t).hom := by
    change (u ≫ e.hom ≫ (deck 𝒥 z m t).hom ≫ e.inv) ≫ e.hom = _
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hi : Function.Injective v := by
    intro s t h
    apply translation_injective 𝒥 z m (u ≫ e.hom)
    exact (hv s).symm.trans ((congrArg (fun r ↦ r ≫ e.hom) h).trans (hv t))
  obtain ⟨hu₁, hu₂⟩ := hu
  have : AlgebraicGeometry.IsIntegral P.toOver.left :=
    GeometricallyIntegral.isIntegral_of_subsingleton P.toOver.hom
  have h (t : T) : ∃ g : N →ₐ[E] N,
      Spec.map (CommRingCat.ofHom (g : N →+* N)) ≫ u.left = (v t).left := by
    have := (Over.forget _).map_isIso (a t).hom
    have : IsIso (a t).hom.left := this
    have : Flat (v t).left := by dsimp only [v, Over.comp_left]; infer_instance
    have : Mono (v t).left := by dsimp only [v, Over.comp_left]; infer_instance
    have hπ : v t ≫ e.hom ≫ toCurve 𝒥 z m = u ≫ e.hom ≫ toCurve 𝒥 z m := by
      rw [← Category.assoc, hv, Category.assoc, deck_hom, translate_toCurve, Category.assoc]
    exact generic_lift_over u.left (v t).left (e.hom ≫ toCurve 𝒥 z m).left b.left
      (congrArg (fun r ↦ r.left) hproj) (congrArg (fun r ↦ r.left) hπ)
  choose g hg using h
  have hinj : Function.Injective g := fun s t hst ↦
    hi (Over.OverMorphism.ext (by rw [← hg, ← hg, hst]))
  have hcard := Nat.card_le_card_of_injective g hinj
  rw [Nat.card_eq_fintype_card (α := N →ₐ[E] N)] at hcard
  exact hcard.trans AlgHom.card_le

end SectionConjecture.Standard
