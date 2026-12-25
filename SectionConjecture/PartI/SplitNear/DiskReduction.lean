import SectionConjecture.AbelianVarieties.ReductionMod
import SectionConjecture.Foundations.AbVarProduct
import SectionConjecture.Standard.AbelianSchemeSections
import TauCeti.RingTheory.RegularLocalRing.Basic

/-!
# Reduction of two evaluations of a point on a regular local base

In draft §4, `splitlocal.tex` lines 276–281, the integral base is the disk over a DVR.
The argument below works over any regular local ring. Extend the point of the fraction
field and compare on the generic fibre by separatedness. Both evaluations then factor
through this one section, so congruence of the ring maps implies congruence of points.
-/

noncomputable section

namespace SectionConjecture.SplitLocal

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory.MonObj

open scoped CategoryTheory.Obj in
/-- Over a regular local base, an abelian scheme point over a subring of the fraction
field containing the base extends to a section. Compare draft §4, lines 276–281. -/
private theorem extend_point_of_regularLocalRing {K : Type} [Field K]
    {A : SAV.AbVar K} {O : ValuationSubring K} (𝒜 : A.GoodModel O)
    {R D : Type} [CommRing R] [IsRegularLocalRing R]
    [CommRing D] [IsDomain D] (j : O →+* R) (i : R →+* D)
    (g : D →+* FractionRing R) (hg : Function.Injective g)
    (hgi : g.comp i = algebraMap R (FractionRing R))
    {l : O →+* D} (hi : i.comp j = l) (y : 𝒜.PointOf l) :
    ∃ z : 𝒜.PointOf j, 𝒜.pointMap i hi z = y := by
  let s := Spec.map (CommRingCat.ofHom j)
  let a := Spec.map (CommRingCat.ofHom (algebraMap R (FractionRing R)))
  let b := Spec.map (CommRingCat.ofHom g)
  let d := Spec.map (CommRingCat.ofHom i)
  have he : b ≫ d = a := by
    dsimp [a, b, d]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hgi]
  have hw : (Additive.toMul y).left ≫ 𝒜.sch.hom = d ≫ s := by
    rw [Over.w]
    change Spec.map (CommRingCat.ofHom l) = Spec.map _ ≫ Spec.map _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hi]
  let G := (Over.pullback s).obj 𝒜.sch
  let : GrpObj G := Functor.grpObjObj
  have : IsCommMonObj G := Functor.isCommMonObj_obj
  have : IsProper G.hom := inferInstanceAs (IsProper (pullback.snd 𝒜.sch.hom s))
  have : Smooth G.hom := inferInstanceAs (Smooth (pullback.snd 𝒜.sch.hom s))
  have : GeometricallyConnected G.hom :=
    inferInstanceAs (GeometricallyConnected (pullback.snd 𝒜.sch.hom s))
  let x : Spec (.of (FractionRing R)) ⟶ G.left :=
    pullback.lift (b ≫ (Additive.toMul y).left) a
      (by rw [Category.assoc, hw, ← Category.assoc, he])
  have hx : x ≫ G.hom = a := pullback.lift_snd _ _ _
  obtain ⟨z, hz, hxz⟩ :=
    Standard.exists_section_of_abelianScheme_of_regularLocalRing G x hx
  let t := pullback.fst 𝒜.sch.hom s
  have ht : z ≫ t ≫ 𝒜.sch.hom = s := by
    rw [show t ≫ 𝒜.sch.hom = G.hom ≫ s from pullback.condition, ← Category.assoc, hz,
      Category.id_comp]
  refine ⟨Additive.ofMul (Over.homMk (z ≫ t) (by rw [Category.assoc]; exact ht)), ?_⟩
  apply Additive.toMul.injective
  apply Over.OverMorphism.ext
  change d ≫ z ≫ t = (Additive.toMul y).left
  have : IsDominant b := by
    refine ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical g).mpr ?_⟩
    rw [(RingHom.injective_iff_ker_eq_bot _).mp hg]
    exact bot_le
  apply ext_of_isDominant_of_isSeparated 𝒜.sch.hom _ b
  · rw [← Category.assoc, he, ← Category.assoc, show a ≫ z = x from hxz]
    exact pullback.lift_fst _ _ _
  · rw [Category.assoc, Category.assoc, ht, hw]

/-- A morphism to an abelian scheme on a subring of the fraction field extends
over a regular local base (draft §4, lines 276–281). -/
theorem exists_extension_of_goodModel {K : Type} [Field K]
    {A : SAV.AbVar K} {O : ValuationSubring K} (𝒜 : A.GoodModel O)
    {R D : Type} [CommRing R] [IsRegularLocalRing R] [CommRing D]
    (j : O →+* R) (i : R →+* D)
    (g : D →+* FractionRing R) (hg : Function.Injective g)
    (hgi : g.comp i = algebraMap R (FractionRing R))
    (y : Spec (.of D) ⟶ 𝒜.sch.left)
    (hy : y ≫ 𝒜.sch.hom = Spec.map (CommRingCat.ofHom (i.comp j))) :
    ∃ z : Spec (.of R) ⟶ 𝒜.sch.left, Spec.map (CommRingCat.ofHom i) ≫ z = y := by
  have : IsDomain D := Function.Injective.isDomain g hg
  let x : 𝒜.PointOf (i.comp j) := Additive.ofMul (Over.homMk y hy)
  obtain ⟨z, hz⟩ := extend_point_of_regularLocalRing 𝒜 j i g hg hgi rfl x
  exact ⟨(Additive.toMul z).left, congrArg (fun w : 𝒜.PointOf (i.comp j) ↦
    (Additive.toMul w).left) hz⟩

section Compare

variable {K Ω D R : Type} [Field K] [Field Ω] [CommRing D] [CommRing R]
  [Algebra K D] [Algebra K Ω] {A : SAV.AbVar K} {O : ValuationSubring K}
  (𝒜 : A.GoodModel O) {W : ValuationSubring Ω}

/-- Forget the generic fibre of the model, for points over an arbitrary algebra. -/
private def diskGeneric (x : A.Point D) :
    𝒜.PointOf ((algebraMap K D).comp (algebraMap O K)) :=
  Additive.ofMul (Over.homMk (𝟙 (Spec (.of D))) (U :=
    specOver ((algebraMap K D).comp (algebraMap O K))) (V :=
    (Over.map (Spec.map (CommRingCat.ofHom (algebraMap O K)))).obj (SAV.spec K D))
      (by
        change 𝟙 _ ≫ Spec.map _ ≫ Spec.map _ = Spec.map _
        rw [Category.id_comp, ← Spec.map_comp]
        rfl) ≫
    ((Over.mapPullbackAdj (Spec.map (CommRingCat.ofHom (algebraMap O K)))).homEquiv _ _).symm
      (Additive.toMul x ≫ 𝒜.generic.inv))

/-- The extension of a disk point, evaluated in a valuation ring, is the unique lift
of the point obtained by evaluation on the generic fibre. -/
private theorem disk_reduction_left (hW : W.comap (algebraMap K Ω) = O)
    {j : O →+* R} (i : R →+* D) (hi : i.comp j = (algebraMap K D).comp (algebraMap O K))
    (x : A.Point D) (z : 𝒜.PointOf j) (hz : 𝒜.pointMap i hi z = diskGeneric 𝒜 x)
    (e : D →ₐ[K] Ω) (f : R →+* W) (hf : ∀ t, (f t : Ω) = e (i t)) (I : Ideal W) :
    (Additive.toMul (𝒜.reductionMod hW I (A.map e x))).left =
      Spec.map (CommRingCat.ofHom ((Ideal.Quotient.mk I).comp f)) ≫
        (Additive.toMul z).left := by
  have hj : f.comp j = integralMap hW := by
    refine RingHom.ext fun t ↦ Subtype.ext ((hf (j t)).trans ?_)
    change e (i.comp j t) = algebraMap K Ω t.val
    rw [hi]
    exact e.commutes _
  have hev : (algebraMap W Ω).comp f = e.toRingHom.comp i := RingHom.ext hf
  have hlift : (𝒜.integralPointEquiv hW).symm (𝒜.genericPoint (A.map e x)) =
      𝒜.pointMap f hj z := by
    apply (𝒜.integralPointEquiv hW).injective
    rw [AddEquiv.apply_symm_apply]
    apply Additive.toMul.injective
    apply Over.OverMorphism.ext
    change 𝟙 _ ≫ (((SAV.specMap e).left ≫ (Additive.toMul x).left) ≫ 𝒜.generic.inv.left) ≫
        pullback.fst _ _ =
      Spec.map (CommRingCat.ofHom (algebraMap W Ω)) ≫
        Spec.map (CommRingCat.ofHom f) ≫ (Additive.toMul z).left
    have hz' : Spec.map (CommRingCat.ofHom i) ≫ (Additive.toMul z).left =
        𝟙 _ ≫ ((Additive.toMul x).left ≫ 𝒜.generic.inv.left) ≫ pullback.fst _ _ :=
      congrArg (fun a ↦ (Additive.toMul a).left) hz
    rw [← Category.assoc (Spec.map _) (Spec.map _), ← Spec.map_comp]
    change _ = Spec.map (CommRingCat.ofHom ((algebraMap W Ω).comp f)) ≫ _
    rw [hev, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc (Spec.map _), hz',
      Category.id_comp, Category.id_comp, Category.assoc, Category.assoc]
    rfl
  change (Additive.toMul (𝒜.pointMap (Ideal.Quotient.mk I) rfl
    ((𝒜.integralPointEquiv hW).symm (𝒜.genericPoint (A.map e x))))).left = _
  rw [hlift]
  change Spec.map _ ≫ Spec.map _ ≫ _ = _
  rw [← Category.assoc, ← Spec.map_comp]
  rfl

end Compare

/-- Draft §4, lines 276–281. Let `R ⊆ D ⊆ Frac R` with `R` regular local.
Two evaluations on `D` that are integral on `R` and agree there modulo an ideal
give congruent points of the abelian scheme. -/
theorem disk_reduction_sub {k K Ω D R : Type} [Field k] [Field K] [Field Ω]
    [CommRing D] [IsDomain D] [CommRing R] [IsRegularLocalRing R]
    [Algebra k K] [Algebra k D] [Algebra k Ω]
    [Algebra K D] [Algebra K Ω] [IsScalarTower k K D] [IsScalarTower k K Ω]
    (A : SAV.AbVar k) {O : ValuationSubring K} (𝒜 : (A.baseChange K).GoodModel O)
    {W : ValuationSubring Ω} (hW : W.comap (algebraMap K Ω) = O) (I : Ideal W)
    {j : O →+* R} (i : R →+* D) (hi : i.comp j = (algebraMap K D).comp (algebraMap O K))
    (g : D →+* FractionRing R) (hg : Function.Injective g)
    (hgi : g.comp i = algebraMap R (FractionRing R))
    (y : A.Point D) (e₀ e₁ : D →ₐ[K] Ω) (f₀ f₁ : R →+* W)
    (hf₀ : ∀ t, (f₀ t : Ω) = e₀ (i t)) (hf₁ : ∀ t, (f₁ t : Ω) = e₁ (i t))
    (he : (Ideal.Quotient.mk I).comp f₁ = (Ideal.Quotient.mk I).comp f₀) :
    𝒜.reductionMod hW I ((AV.baseChangePointEquiv A Ω).symm
      (A.map (e₁.restrictScalars k) y - A.map (e₀.restrictScalars k) y)) = 0 := by
  let x := (AV.baseChangePointEquiv (k := K) A D).symm y
  obtain ⟨z, hz⟩ :=
    extend_point_of_regularLocalRing 𝒜 j i g hg hgi hi (diskGeneric 𝒜 x)
  have hx (e : D →ₐ[K] Ω) : (AV.baseChangePointEquiv (k := K) A Ω).symm
      (A.map (e.restrictScalars k) y) = (A.baseChange K).map e x := by
    apply (AV.baseChangePointEquiv A Ω).injective
    rw [AddEquiv.apply_symm_apply, AV.baseChangePointEquiv_map]
    unfold x
    rw [AddEquiv.apply_symm_apply]
  rw [map_sub, hx, hx, map_sub, sub_eq_zero]
  apply Additive.toMul.injective
  apply Over.OverMorphism.ext
  rw [disk_reduction_left 𝒜 hW i hi x z hz e₁ f₁ hf₁ I,
    disk_reduction_left 𝒜 hW i hi x z hz e₀ f₀ hf₀ I, he]

end SectionConjecture.SplitLocal
