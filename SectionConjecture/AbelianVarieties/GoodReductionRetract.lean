import SectionConjecture.AbelianVarieties.GoodReductionSpecialHom
import OAI.AlgebraicGeometry.Picard.PoincareBundle.Kernel.Scheme
import OAI.AlgebraicGeometry.Picard.Homomorphisms.FinitePresentation

/-!
# Good reduction passes to retracts

* `smooth_of_retract`, `geometricallyConnected_of_retract`: a retract `Y` of `X` over `S` is
  smooth, resp. geometrically connected, over `S` if `X` is (for smoothness, if `Y → S` is
  locally of finite presentation).
* `hasGoodReduction_of_retract`: over a discrete valuation ring, if `q : B → D` and `p : D → B`
  satisfy `q ≫ p = 𝟙` and `D` has good reduction, so does `B` (#2172, piece 3 of the plan on
  #1231). The good model is the fixed locus `ker(1 - π)` of the idempotent extension `π` of
  `p ≫ q` to a good model of `D`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace SectionConjecture

universe u

/-- A retract of a formally smooth algebra is formally smooth: if `u : B → A` and `v : A → B`
satisfy `v ∘ u = id` and `u ∘ φ = ψ`, and `ψ : R → A` is formally smooth, so is `φ : R → B`. -/
theorem formallySmooth_of_retract {R A B : Type u} [CommRing R] [CommRing A]
    [CommRing B] {ψ : R →+* A} {φ : R →+* B} (u : B →+* A) (v : A →+* B)
    (hvu : v.comp u = RingHom.id B) (hu : u.comp φ = ψ) (hψ : ψ.FormallySmooth) :
    φ.FormallySmooth := by
  algebraize [ψ, φ]
  have hv : v.comp ψ = φ := by rw [← hu, ← RingHom.comp_assoc, hvu, RingHom.id_comp]
  let u' : B →ₐ[R] A := { u with commutes' := fun r => congrArg (· r) hu }
  let v' : A →ₐ[R] B := { v with commutes' := fun r => congrArg (· r) hv }
  refine .of_comp_surjective fun C _ _ I hI f => ?_
  refine ⟨(Algebra.FormallySmooth.lift I ⟨2, hI⟩ (f.comp v')).comp u', ?_⟩
  refine AlgHom.ext fun b => ?_
  change Ideal.Quotient.mk I (Algebra.FormallySmooth.lift I _ (f.comp v') (u b)) = f b
  refine (Algebra.FormallySmooth.mk_lift I _ (f.comp v') (u b)).trans ?_
  exact congrArg f (congrArg (· b) hvu)

/-- A variant of `formallySmooth_of_retract` up to isomorphisms: `v ∘ u` and `c` need
only be bijective. -/
theorem formallySmooth_of_retract' {R R' A B B' : Type u} [CommRing R] [CommRing R']
    [CommRing A] [CommRing B] [CommRing B'] {ψ : R' →+* A} {φ : R →+* B} (c : R →+* R')
    (hc : Function.Bijective c) (u : B →+* A) (v : A →+* B')
    (hvu : Function.Bijective (v.comp u)) (hu : u.comp φ = ψ.comp c) (hψ : ψ.FormallySmooth) :
    φ.FormallySmooth := by
  let w := RingEquiv.ofBijective (v.comp u) hvu
  refine formallySmooth_of_retract u (w.symm.toRingHom.comp v) ?_ hu
    ((RingHom.FormallySmooth.of_bijective hc).comp hψ)
  ext b
  exact w.symm_apply_apply b

open AlgebraicGeometry in
/-- A retract of a smooth morphism is smooth, if it is locally of finite presentation: if
`i : Y → X` and `r : X → Y` satisfy `i ≫ r = 𝟙` and `r ≫ g = f` with `f` smooth, then `g` is
smooth. At each point, the local ring of `Y` is a retract of that of `X`. -/
theorem smooth_of_retract {X Y S : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S) (i : Y ⟶ X) (r : X ⟶ Y)
    (hir : i ≫ r = 𝟙 Y) (hr : r ≫ g = f) [Smooth f] [LocallyOfFinitePresentation g] :
    Smooth g := by
  rw [← Scheme.Hom.smoothLocus_eq_top_iff, eq_top_iff]
  intro y _
  rw [Scheme.Hom.mem_smoothLocus]
  have hψ : (f.stalkMap (i y)).hom.FormallySmooth := by
    rw [← Scheme.Hom.mem_smoothLocus, f.smoothLocus_eq_top]
    trivial
  have h1 := Scheme.Hom.stalkMap_congr_hom (i ≫ r) (𝟙 Y) hir y
  rw [Scheme.Hom.stalkMap_comp, Scheme.Hom.stalkMap_id] at h1
  have h2 := Scheme.Hom.stalkMap_congr_hom (r ≫ g) f hr (i y)
  rw [Scheme.Hom.stalkMap_comp] at h2
  have hy : r (i y) = y := by
    rw [← Scheme.Hom.comp_apply, hir]
    rfl
  have hb : Function.Bijective (r.stalkMap (i y) ≫ i.stalkMap y).hom := by
    rw [h1]
    exact ConcreteCategory.bijective_of_isIso (Y.presheaf.stalkCongr (.of_eq hy)).hom
  have hg : (g.stalkMap (r (i y))).hom.FormallySmooth :=
    formallySmooth_of_retract' _ (ConcreteCategory.bijective_of_isIso
      (S.presheaf.stalkCongr _).hom) (r.stalkMap (i y)).hom (i.stalkMap y).hom hb
      (congrArg CommRingCat.Hom.hom h2) hψ
  rwa [hy] at hg

open AlgebraicGeometry in
/-- A retract of a geometrically connected morphism is geometrically connected: each geometric
fibre of `g` is a continuous image of the corresponding fibre of `f`. -/
theorem geometricallyConnected_of_retract {X Y S : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S)
    (i : Y ⟶ X) (r : X ⟶ Y) (hir : i ≫ r = 𝟙 Y) (hi : i ≫ f = g) (hr : r ≫ g = f)
    [GeometricallyConnected f] : GeometricallyConnected g := by
  refine ⟨fun K _ y Z fst snd h => ?_⟩
  have hf := (‹GeometricallyConnected f›).geometrically_connectedSpace
  have : ConnectedSpace (pullback f y : Scheme.{u}) :=
    hf y (pullback.fst f y) (pullback.snd f y) (IsPullback.of_hasPullback f y)
  let a : pullback f y ⟶ Z := h.lift (pullback.fst f y ≫ r) (pullback.snd f y) (by
    rw [Category.assoc, hr, pullback.condition])
  let b : Z ⟶ pullback f y := pullback.lift (fst ≫ i) snd (by
    rw [Category.assoc, hi, h.w])
  have hba : b ≫ a = 𝟙 Z := h.hom_ext
    (by simp only [a, b, Category.assoc, IsPullback.lift_fst, pullback.lift_fst_assoc, hir,
      Category.comp_id, Category.id_comp])
    (by simp only [a, b, Category.assoc, IsPullback.lift_snd, pullback.lift_snd,
      Category.id_comp])
  have hs : Function.Surjective a := fun z => ⟨b z, by
    rw [← Scheme.Hom.comp_apply, hba]
    rfl⟩
  exact hs.connectedSpace a.continuous

section AbelianVariety

open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped MonObj CategoryTheory.Obj
open OAI.AlgebraicGeometry.Picard.PoincareBundle.Kernel.Scheme
open OAI.AlgebraicGeometry.Picard.Homomorphisms.FinitePresentation.Construction
  (locallyOfFinitePresentation_of_comp_of_finiteType)

attribute [local instance] kernelGroup

variable {k : Type} [Field k]

/-- **Good reduction passes to retracts.** Over a discrete valuation ring `O ⊆ k`, if `D` has
good reduction and `q : B → D`, `p : D → B` are homomorphisms with `q ≫ p = 𝟙`, then `B` has
good reduction. The extension `π` of `p ≫ q` to the good model `𝒟` of `D` is idempotent, and
its fixed locus `ker(1 - π)` is a retract of `𝒟` over `O`, hence an abelian scheme, with
generic fibre `B`. -/
theorem hasGoodReduction_of_retract (O : ValuationSubring k) [IsDiscreteValuationRing O]
    {B D : AbelianVariety k} (q : B ⟶ D) (p : D ⟶ B) (hqp : q ≫ p = 𝟙 B)
    (hD : (ofTC D).HasGoodReduction O) : (ofTC B).HasGoodReduction O := by
  obtain ⟨𝒟⟩ := hD
  obtain ⟨π, hπ, -⟩ := 𝒟.existsUnique_isExtension 𝒟 (p ≫ q)
  have : IsMonHom π := hπ.1
  have hππ : π ≫ π = π := (hπ.comp hπ).unique (by
    rwa [Category.assoc, reassoc_of% hqp])
  let ψ : 𝒟.sch ⟶ 𝒟.sch := 𝟙 _ * π⁻¹
  have : IsMonHom ψ := by
    change IsMonHom (_ * _)
    rw [Hom.mul_def]
    infer_instance
  have hψ {T : Over (Spec (.of O))} (x : T ⟶ 𝒟.sch) : x ≫ ψ = 1 ↔ x ≫ π = x := by
    rw [MonObj.comp_mul, Category.comp_id, GrpObj.comp_inv, mul_inv_eq_one, eq_comm]
  let E := kernelObject ψ
  let i : E ⟶ 𝒟.sch := kernelInclusion ψ
  have hi : i ≫ π = i := (hψ i).mp (kernelInclusion_comp ψ)
  let r : 𝒟.sch ⟶ E := (kernelPointsEquiv ψ _).symm ⟨π, (hψ π).mpr hππ⟩
  have hri : r ≫ i = π := congrArg Subtype.val ((kernelPointsEquiv ψ _).apply_symm_apply _)
  have hir : i ≫ r = 𝟙 E := (cancel_mono i).mp (by rw [Category.assoc, hri, hi, Category.id_comp])
  -- `E` is an abelian scheme over `O`.
  have hirl : i.left ≫ r.left = 𝟙 E.left := by rw [← Over.comp_left, hir, Over.id_left]
  have : IsClosedImmersion i.left := by
    have : IsClosedImmersion (η[𝒟.sch].left ≫ 𝒟.sch.hom) := by
      rw [Over.w]
      exact inferInstanceAs (IsClosedImmersion (𝟙 _))
    have : IsClosedImmersion η[𝒟.sch].left := IsClosedImmersion.of_comp η[𝒟.sch].left 𝒟.sch.hom
    exact MorphismProperty.of_isPullback (kernel_isPullback ψ).flip this
  have : IsProper E.hom := by
    rw [← Over.w i]
    infer_instance
  have : LocallyOfFinitePresentation ψ.left := by
    refine locallyOfFinitePresentation_of_comp_of_finiteType (g := 𝒟.sch.hom) ?_ inferInstance
    rw [Over.w]
    infer_instance
  have : LocallyOfFinitePresentation E.hom := by
    rw [kernel_hom_eq_snd]
    exact MorphismProperty.of_isPullback (kernel_isPullback ψ) inferInstance
  have : Smooth E.hom := smooth_of_retract 𝒟.sch.hom E.hom i.left r.left hirl (Over.w r)
  have : GeometricallyConnected E.hom := geometricallyConnected_of_retract 𝒟.sch.hom E.hom
    i.left r.left hirl (Over.w i) (Over.w r)
  have : IsCommMonObj E := kernelGroup_commutative ψ
  -- The generic fibre of `E` is `B`.
  let F := genericFibre O
  let adj := Over.mapPullbackAdj (Spec.map (CommRingCat.ofHom (algebraMap O k)))
  have hπF : F.map π ≫ 𝒟.generic.hom = 𝒟.generic.hom ≫ ofTCHom (p ≫ q) := hπ.2
  let f₁ : F.obj E ⟶ (ofTC B).sch := F.map i ≫ 𝒟.generic.hom ≫ ofTCHom p
  let u : (ofTC B).sch ⟶ F.obj 𝒟.sch := ofTCHom q ≫ 𝒟.generic.inv
  let u' := (adj.homEquiv _ _).symm u
  have hcomp {X Y Z : AbelianVariety k} (f : X ⟶ Y) (g : Y ⟶ Z) :
      ofTCHom (f ≫ g) = ofTCHom f ≫ ofTCHom g := AbelianVariety.Hom.toOverHom_comp f g
  have hqp' : ofTCHom q ≫ ofTCHom p = 𝟙 (ofTC B).sch := by
    rw [← hcomp, hqp]
    exact AbelianVariety.Hom.toOverHom_id B
  have hπF' : 𝒟.generic.inv ≫ F.map π = ofTCHom p ≫ ofTCHom q ≫ 𝒟.generic.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc (ofTCHom p), ← hcomp, ← Category.assoc, ← hπF,
      Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hu : u ≫ F.map π = u := by
    simp only [u, Category.assoc, hπF']
    rw [reassoc_of% hqp']
  have hu' : u' ≫ π = u' := by
    rw [← Adjunction.homEquiv_naturality_right_symm]
    exact congrArg _ hu
  let v : (Over.map _).obj (ofTC B).sch ⟶ E := (kernelPointsEquiv ψ _).symm ⟨u', (hψ u').mpr hu'⟩
  have hv : v ≫ i = u' := congrArg Subtype.val ((kernelPointsEquiv ψ _).apply_symm_apply _)
  let f₂ : (ofTC B).sch ⟶ F.obj E := adj.homEquiv _ _ v
  have hf₂ : f₂ ≫ F.map i = u := by
    rw [← Adjunction.homEquiv_naturality_right, hv]
    exact (adj.homEquiv _ _).apply_symm_apply u
  have : Mono (F.map i) := inferInstance
  let e : F.obj E ≅ (ofTC B).sch :=
    { hom := f₁
      inv := f₂
      hom_inv_id := (cancel_mono (F.map i)).mp (by
        rw [Category.assoc, hf₂, Category.id_comp]
        simp only [f₁, u, Category.assoc]
        rw [← hπF', Iso.hom_inv_id_assoc, ← F.map_comp, hi])
      inv_hom_id := by
        rw [← Category.assoc, hf₂]
        simp only [u, Category.assoc]
        rw [Iso.inv_hom_id_assoc]
        exact hqp' }
  have : IsMonHom e.hom := by
    change IsMonHom (F.map i ≫ 𝒟.generic.hom ≫ ofTCHom p)
    infer_instance
  exact ⟨{ sch := E, generic := e, isMonHom_generic := this }⟩

end AbelianVariety

end SectionConjecture
