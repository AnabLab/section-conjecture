import SectionConjecture.PartI.SplitNear.EtaleLift
import SectionConjecture.PartI.SplitNear.AbelImage

/-!
# Points of a good model over an algebra (#1821)

Draft §4, `splitlocal.tex` l.252–257 works with points of the models `𝒳 ⊂ 𝒜` over the disk
`R = O_E[[w]]` and with the resulting points of `X ⊂ J` over the disk algebra `𝔇 ⊇ R`, a
`k`-algebra that is not a field. `GoodModel.genericPoint` identifies `A(Ω)` with `𝒜(Ω)` for a
field `Ω`; the same construction works over any `k`-algebra `D`.

* `GoodModel.algebraPoint`: `A(D) ≅ 𝒜(D)` for a `k`-algebra `D`, natural in `D`
  (`GoodModel.algebraPoint_map`), and `GoodModel.genericPoint` for a field.
* `GoodModel.pointOf_ext`: points of the model are determined by their morphisms to it.
* `SplitLocal.abelValue_specMap_comp`: the Abel value commutes with base change of points.
* `SplitLocal.algebraPoint_abelValue`: the Abel value of `x ∈ X(D)` is the image of the morphism
  `Spec D → 𝒳` of `x` under the model `ι : 𝒳 → 𝒜` of the Abel embedding.
* `SplitLocal.intSubringReduction_comp_eq`: integral points of `𝒳` over `O_E` whose Abel images
  agree modulo `p^{n+1}` over `O_{ℂ_p}` agree modulo `p^{n+1}`, since `ι` is a closed immersion.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped MonObj CategoryTheory.Obj

namespace SectionConjecture

section AlgebraPoint

variable {k : Type} [Field k] {A : SAV.AbVar k} {O : ValuationSubring k} (𝒜 : A.GoodModel O)

/-- Points of the model over `S` are determined by their morphisms `Spec S → 𝒜`. -/
theorem _root_.SAV.AbVar.GoodModel.pointOf_ext {S : Type} [CommRing S] {f : O →+* S}
    {x y : 𝒜.PointOf f} (h : (Additive.toMul x).left = (Additive.toMul y).left) : x = y :=
  Additive.toMul.injective (Over.OverMorphism.ext h)

/-- `Spec D → Spec O` through `k`, as the image of `Spec D → Spec k` under `Over.map`, for a
`k`-algebra `D`. -/
def _root_.SAV.AbVar.GoodModel.specGenericAlg (O : ValuationSubring k) (D : Type) [CommRing D]
    [Algebra k D] :
    specOver ((algebraMap k D).comp (algebraMap O k)) ⟶
      (Over.map (Spec.map (CommRingCat.ofHom (algebraMap O k)))).obj (SAV.spec k D) :=
  Over.homMk (𝟙 _) (by
    change 𝟙 _ ≫ Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [Category.id_comp, ← Spec.map_comp]
    rfl)

/-- `A(D)` as points of the model over a `k`-algebra `D`: the generic fibre of `𝒜` is `A`. -/
def _root_.SAV.AbVar.GoodModel.algebraPoint (D : Type) [CommRing D] [Algebra k D] :
    A.Point D →+ 𝒜.PointOf ((algebraMap k D).comp (algebraMap O k)) :=
  show Additive (SAV.spec k D ⟶ A.sch) →+
      Additive (specOver ((algebraMap k D).comp (algebraMap O k)) ⟶ 𝒜.sch) from
  AddMonoidHom.mk' (fun x => Additive.ofMul
    (SAV.AbVar.GoodModel.specGenericAlg O D ≫
      ((Over.mapPullbackAdj (Spec.map (CommRingCat.ofHom (algebraMap O k)))).homEquiv _ _).symm
        (Additive.toMul x ≫ 𝒜.generic.inv))) fun x y => by
    rw [toMul_add, MonObj.mul_comp, adjunction_homEquiv_symm_mul, MonObj.comp_mul, ofMul_mul]

/-- For a field, `GoodModel.algebraPoint` is `GoodModel.genericPoint`. -/
theorem _root_.SAV.AbVar.GoodModel.algebraPoint_eq_genericPoint (Ω : Type) [Field Ω]
    [Algebra k Ω] : 𝒜.algebraPoint Ω = 𝒜.genericPoint :=
  rfl

/-- `A(D)` is the set of `D`-points of the model `𝒜`. -/
theorem _root_.SAV.AbVar.GoodModel.bijective_algebraPoint (D : Type) [CommRing D]
    [Algebra k D] : Function.Bijective (𝒜.algebraPoint D) := by
  let a := Spec.map (CommRingCat.ofHom (algebraMap O k))
  let i : specOver ((algebraMap k D).comp (algebraMap O k)) ≅
      (Over.map a).obj (SAV.spec k D) :=
    Over.isoMk (Iso.refl _) (Over.w (SAV.AbVar.GoodModel.specGenericAlg O D))
  let adj := (Over.mapPullbackAdj a).homEquiv (SAV.spec k D) 𝒜.sch
  exact (𝒜.generic.symm.homToEquiv.trans (adj.symm.trans i.homFromEquiv.symm)).bijective

/-- `A(D) → 𝒜(D)` is natural in the `k`-algebra `D`. -/
theorem _root_.SAV.AbVar.GoodModel.algebraPoint_map {D D' : Type} [CommRing D] [Algebra k D]
    [CommRing D'] [Algebra k D'] (τ : D →ₐ[k] D') (x : A.Point D) :
    𝒜.algebraPoint D' (A.map τ x) =
      𝒜.pointMap (τ : D →+* D') (RingHom.ext fun o => τ.commutes (o : k))
        (𝒜.algebraPoint D x) := by
  change Additive.ofMul (SAV.AbVar.GoodModel.specGenericAlg O D' ≫
      ((Over.mapPullbackAdj _).homEquiv _ _).symm
        ((SAV.specMap τ ≫ Additive.toMul x) ≫ 𝒜.generic.inv)) =
    Additive.ofMul (specOverMap _ _ ≫ SAV.AbVar.GoodModel.specGenericAlg O D ≫ _)
  rw [Category.assoc, Adjunction.homEquiv_naturality_left_symm, ← Category.assoc,
    ← Category.assoc]
  congr 2

end AlgebraPoint

namespace SplitLocal

open LocalCover CpExt TauCeti.AlgebraicGeometry

section Abel

variable {k : Type} [Field k] {X : SmoothProjCurve k} (𝒥 : X.AbelJacobiSystem) (z : X.Point k)
  {O : ValuationSubring k}

/-- The Abel value commutes with the maps of points induced by `k`-algebra maps. -/
theorem abelValue_specMap_comp {D D' : Type} [CommRing D] [Algebra k D] [CommRing D']
    [Algebra k D'] (f : D →ₐ[k] D') (x : SAV.spec k D ⟶ X.baseChange k) :
    abelValue 𝒥 z (SAV.specMap f ≫ x) = (ofTC 𝒥.J).map f (abelValue 𝒥 z x) := by
  change Additive.ofMul ((SAV.specMap f ≫ x) ≫ _) = Additive.ofMul (SAV.specMap f ≫ x ≫ _)
  rw [Category.assoc]

/-- **The Abel value on the model** (draft §2, `intnorms.tex` l.6–8). For `x ∈ X(D)`, the point
`ι(x) ∈ J(D)` corresponds to the image under the model `𝒳 → 𝒜` of the Abel embedding of the
morphism `Spec D → 𝒳` of `x` (`SmoothProjCurve.GoodModel.toModel`). -/
theorem algebraPoint_abelValue (𝒢 : GoodModels 𝒥 z O) {D : Type} [CommRing D] [Algebra k D]
    (x : SAV.spec k D ⟶ X.baseChange k) :
    𝒢.jac.algebraPoint D (abelValue 𝒥 z x) =
      Additive.ofMul (Over.homMk (𝒢.curve.toModel (x ≫ (curveSelfIso (X := X)).hom))
        (𝒢.curve.toModel_comp_hom _) ≫ 𝒢.abel) := by
  have habel :
      ((curveSelfIso (X := X)).hom ≫ 𝒢.curve.generic.inv) ≫ (genericFibre O).map 𝒢.abel =
        (abelEmbedding 𝒥 z ≫ (jacSelfIso 𝒥).hom) ≫ 𝒢.jac.generic.inv := by
    rw [← cancel_mono 𝒢.jac.generic.hom]
    simp [Category.assoc, 𝒢.abel_generic]
  apply Additive.toMul.injective
  change SAV.AbVar.GoodModel.specGenericAlg O D ≫
      ((Over.mapPullbackAdj (Spec.map (CommRingCat.ofHom (algebraMap O k)))).homEquiv _ _).symm
        ((x ≫ abelEmbedding 𝒥 z ≫ (jacSelfIso 𝒥).hom) ≫ 𝒢.jac.generic.inv) = _
  rw [Category.assoc x, ← habel, ← Category.assoc, ← Category.assoc,
    Adjunction.homEquiv_naturality_right_symm]
  apply Over.OverMorphism.ext
  simp only [Over.comp_left]
  rfl

variable (p : ℕ) [Fact p.Prime] [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] [Algebra k ℂ_[p]]
  [IsScalarTower ℚ_[p] k ℂ_[p]]

/-- **Congruent Abel images have congruent integral extensions** (draft §4, `splitlocal.tex`
l.252–253: "Since `ι` is a closed immersion, `x ≡ x'` modulo `p^{b+s+1}` on `𝒳`"). Let `a, a'` be
the morphisms `Spec O_E → 𝒳` extending points `y, y' ∈ X(E)`. If the Abel images of `y, y'` agree
modulo `p^{n+1}` over `O_{ℂ_p}`, then `a, a'` agree on `Spec (O_{ℂ_p} / p^{n+1})`.

Proof: the extension of the Abel image of `y` to `𝒜(O_E)` is `ι ∘ a`
(`algebraPoint_abelValue`), so the reductions are `ι ∘ a` and `ι ∘ a'` on
`Spec (O_{ℂ_p} / p^{n+1})` (`GoodModel.reductionMod_map_extension`), and `ι` is a monomorphism,
being a closed immersion (`GoodModels.isClosedImmersion_abel`). -/
theorem intSubringReduction_comp_eq (hg : 2 ≤ (ofTC 𝒥.J).dimNat)
    (𝒢 : GoodModels 𝒥 z (placeSubring p (algebraMap k ℂ_[p])))
    (E : IntermediateField k ℂ_[p]) (n : ℕ) (y y' : SAV.spec k E ⟶ X.baseChange k)
    (h : 𝒢.jac.reductionMod (comap_padicComplexInt p)
        (Ideal.span {(p : PadicComplexInt p) ^ (n + 1)})
        (abelValue 𝒥 z (SAV.specMap E.val ≫ y)) =
      𝒢.jac.reductionMod (comap_padicComplexInt p)
        (Ideal.span {(p : PadicComplexInt p) ^ (n + 1)})
        (abelValue 𝒥 z (SAV.specMap E.val ≫ y')))
    (a a' : Spec (.of (intSubring p E)) ⟶ 𝒢.curve.sch.left)
    (ha : a ≫ 𝒢.curve.sch.hom = Spec.map (CommRingCat.ofHom (integralMap (comap_intSubring p E))))
    (ha' : a' ≫ 𝒢.curve.sch.hom =
      Spec.map (CommRingCat.ofHom (integralMap (comap_intSubring p E))))
    (hay : Spec.map (CommRingCat.ofHom (algebraMap (intSubring p E) E)) ≫ a =
      𝒢.curve.toModel (y ≫ (curveSelfIso (X := X)).hom))
    (hay' : Spec.map (CommRingCat.ofHom (algebraMap (intSubring p E) E)) ≫ a' =
      𝒢.curve.toModel (y' ≫ (curveSelfIso (X := X)).hom)) :
    Spec.map (CommRingCat.ofHom (intSubringReduction p E n)) ≫ a =
      Spec.map (CommRingCat.ofHom (intSubringReduction p E n)) ≫ a' := by
  have : IsClosedImmersion 𝒢.abel.left := GoodModels.isClosedImmersion_abel 𝒥 z hg 𝒢
  have hV := comap_intSubring p E
  let J := Ideal.span {(p : PadicComplexInt p) ^ (n + 1)}
  -- the extension of the Abel image is the image of the extension
  have hext (y : SAV.spec k E ⟶ X.baseChange k) (a : Spec (.of (intSubring p E)) ⟶ 𝒢.curve.sch.left)
      (ha : a ≫ 𝒢.curve.sch.hom =
        Spec.map (CommRingCat.ofHom (integralMap (comap_intSubring p E))))
      (hay : Spec.map (CommRingCat.ofHom (algebraMap (intSubring p E) E)) ≫ a =
        𝒢.curve.toModel (y ≫ (curveSelfIso (X := X)).hom)) :
      Spec.map (CommRingCat.ofHom (intSubringReduction p E n)) ≫ a ≫ 𝒢.abel.left =
        (Additive.toMul (𝒢.jac.reductionMod (comap_padicComplexInt p) J
          (abelValue 𝒥 z (SAV.specMap E.val ≫ y)))).left := by
    have hP : (𝒢.jac.integralPointEquiv hV).symm (𝒢.jac.genericPoint (abelValue 𝒥 z y)) =
        Additive.ofMul (Over.homMk a ha ≫ 𝒢.abel) := by
      apply (𝒢.jac.integralPointEquiv hV).injective
      rw [AddEquiv.apply_symm_apply, ← SAV.AbVar.GoodModel.algebraPoint_eq_genericPoint,
        algebraPoint_abelValue]
      apply Additive.toMul.injective
      apply Over.OverMorphism.ext
      change 𝒢.curve.toModel (y ≫ (curveSelfIso (X := X)).hom) ≫ 𝒢.abel.left =
        Spec.map (CommRingCat.ofHom (algebraMap (intSubring p E) E)) ≫ a ≫ 𝒢.abel.left
      rw [← hay, Category.assoc]
    rw [abelValue_specMap_comp, 𝒢.jac.reductionMod_map_extension hV (comap_padicComplexInt p) E.val
      (intSubringToPadicComplexInt p E) (fun _ => rfl) J, hP]
    rfl
  rw [← cancel_mono 𝒢.abel.left, Category.assoc, Category.assoc, hext y a ha hay,
    hext y' a' ha' hay', h]

end Abel

end SplitLocal

end SectionConjecture
