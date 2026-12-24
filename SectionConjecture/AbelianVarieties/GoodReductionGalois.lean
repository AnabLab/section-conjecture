import SectionConjecture.AbelianVarieties.GoodReduction

/-!
# Galois action on the connected–étale sequence (#557, item A7)

Draft §4, `splitlocal.tex` l.15–23 and l.35–38: the sequence `0 → L → T → U → 0` is stable under
the local Galois group, and the quotient `U` is unramified. For an extension `Ω/k` with a
valuation subring `W` over `O`, the local Galois group is the decomposition group of `W`:
the automorphisms `τ` of `Ω/k` with `τ(W) = W`. Its inertia group consists of those that act
trivially on the residue field of `W`.

Reduction of points is natural: for such `τ`, with its restriction `τ_W` to `W` and the induced
automorphism `τ_κ` of the residue field, `red(τ x) = τ_κ(red x)` (`GoodModel.reduction_map`).
-/

noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti
open scoped MonObj CategoryTheory.Obj

namespace SectionConjecture

variable {k : Type} [Field k] {A : SAV.AbVar k} {O : ValuationSubring k} (𝒜 : A.GoodModel O)

/-! ### Functoriality of points of a model -/

theorem specOverMap_comp {R S S' S'' : Type} [CommRing R] [CommRing S] [CommRing S']
    [CommRing S''] {f : R →+* S} {f' : R →+* S'} {f'' : R →+* S''} (g : S →+* S')
    (g' : S' →+* S'') (h : g.comp f = f') (h' : g'.comp f' = f'') :
    specOverMap g' h' ≫ specOverMap g h =
      specOverMap (g'.comp g) (by rw [RingHom.comp_assoc, h, h']) := by
  apply Over.OverMorphism.ext
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp]
  rfl

theorem pointMap_pointMap {S S' S'' : Type} [CommRing S] [CommRing S'] [CommRing S'']
    {f : O →+* S} {f' : O →+* S'} {f'' : O →+* S''} (g : S →+* S') (g' : S' →+* S'')
    (h : g.comp f = f') (h' : g'.comp f' = f'') (x : 𝒜.PointOf f) :
    𝒜.pointMap g' h' (𝒜.pointMap g h x) =
      𝒜.pointMap (g'.comp g) (by rw [RingHom.comp_assoc, h, h']) x := by
  change Additive.ofMul (specOverMap g' h' ≫ specOverMap g h ≫ _) =
    Additive.ofMul (specOverMap _ _ ≫ _)
  rw [← Category.assoc, specOverMap_comp]

theorem pointMap_id {S : Type} [CommRing S] {f : O →+* S} (h : (RingHom.id S).comp f = f)
    (x : 𝒜.PointOf f) : 𝒜.pointMap (RingHom.id S) h x = x := by
  change Additive.ofMul (specOverMap _ _ ≫ _) = x
  have : specOverMap (RingHom.id S) h = 𝟙 _ := by
    apply Over.OverMorphism.ext
    change Spec.map (CommRingCat.ofHom (RingHom.id S)) = 𝟙 _
    exact Spec.map_id _
  rw [this, Category.id_comp]
  rfl

/-! ### Automorphisms preserving `W` -/

variable {Ω : Type} [Field Ω] [Algebra k Ω] {W : ValuationSubring Ω}

/-- The restriction to `W` of an automorphism `τ` of `Ω/k` that preserves `W`. -/
def restrictValuationSubring (τ : Ω ≃ₐ[k] Ω) (hτ : ∀ x, τ x ∈ W ↔ x ∈ W) : W ≃+* W where
  toFun x := ⟨τ x, (hτ x).2 x.2⟩
  invFun x := ⟨τ.symm x, (hτ _).1 (by simp)⟩
  left_inv x := Subtype.ext (τ.symm_apply_apply x)
  right_inv x := Subtype.ext (τ.apply_symm_apply x)
  map_mul' x y := Subtype.ext (map_mul τ (x : Ω) y)
  map_add' x y := Subtype.ext (map_add τ (x : Ω) y)

/-- The automorphism of the residue field of `W` induced by `τ`. -/
abbrev residueAut (τ : Ω ≃ₐ[k] Ω) (hτ : ∀ x, τ x ∈ W ↔ x ∈ W) :
    IsLocalRing.ResidueField W →+* IsLocalRing.ResidueField W :=
  IsLocalRing.ResidueField.map (restrictValuationSubring τ hτ : W →+* W)

variable (hW : W.comap (algebraMap k Ω) = O)

theorem restrictValuationSubring_comp_integralMap (τ : Ω ≃ₐ[k] Ω)
    (hτ : ∀ x, τ x ∈ W ↔ x ∈ W) :
    (restrictValuationSubring τ hτ : W →+* W).comp (integralMap hW) = integralMap hW :=
  RingHom.ext fun x => Subtype.ext (τ.commutes (x : k))

theorem residueAut_comp_residueMap (τ : Ω ≃ₐ[k] Ω) (hτ : ∀ x, τ x ∈ W ↔ x ∈ W) :
    (residueAut τ hτ).comp (residueMap hW) = residueMap hW := by
  ext x
  change IsLocalRing.ResidueField.map _ (IsLocalRing.residue W _) = _
  rw [IsLocalRing.ResidueField.map_residue]
  exact congrArg (IsLocalRing.residue W)
    (RingHom.congr_fun (restrictValuationSubring_comp_integralMap hW τ hτ) x)

theorem algEquiv_comp_generic (τ : Ω ≃ₐ[k] Ω) :
    (τ : Ω →+* Ω).comp ((algebraMap k Ω).comp (algebraMap O k)) =
      (algebraMap k Ω).comp (algebraMap O k) :=
  RingHom.ext fun x => τ.commutes (x : k)

/-- `A(Ω) → 𝒜(Ω)` commutes with automorphisms of `Ω/k`. -/
theorem _root_.SAV.AbVar.GoodModel.genericPoint_map (τ : Ω ≃ₐ[k] Ω) (x : A.Point Ω) :
    𝒜.genericPoint (A.map (τ : Ω →ₐ[k] Ω) x) =
      𝒜.pointMap (τ : Ω →+* Ω) (algEquiv_comp_generic τ) (𝒜.genericPoint x) := by
  change Additive.ofMul (SAV.AbVar.GoodModel.specGeneric O Ω ≫
      ((Over.mapPullbackAdj _).homEquiv _ _).symm
        ((SAV.specMap (τ : Ω →ₐ[k] Ω) ≫ Additive.toMul x) ≫ 𝒜.generic.inv)) =
    Additive.ofMul (specOverMap _ _ ≫ SAV.AbVar.GoodModel.specGeneric O Ω ≫ _)
  rw [Category.assoc, Adjunction.homEquiv_naturality_left_symm, ← Category.assoc,
    ← Category.assoc]
  congr 2

/-- **Reduction of points is natural** for automorphisms of `Ω/k` that preserve `W`. -/
theorem _root_.SAV.AbVar.GoodModel.reduction_map (τ : Ω ≃ₐ[k] Ω) (hτ : ∀ x, τ x ∈ W ↔ x ∈ W)
    (x : A.Point Ω) :
    𝒜.reduction hW (A.map (τ : Ω →ₐ[k] Ω) x) =
      𝒜.pointMap (residueAut τ hτ) (residueAut_comp_residueMap hW τ hτ) (𝒜.reduction hW x) := by
  set τW : W →+* W := (restrictValuationSubring τ hτ : W →+* W)
  have hτW := restrictValuationSubring_comp_integralMap hW τ hτ
  -- restriction to `Ω`-points commutes with `τ`
  have hres (y : 𝒜.PointOf (integralMap hW)) :
      𝒜.restrictGeneric hW (𝒜.pointMap τW hτW y) =
        𝒜.pointMap (τ : Ω →+* Ω) (algEquiv_comp_generic τ) (𝒜.restrictGeneric hW y) := by
    unfold SAV.AbVar.GoodModel.restrictGeneric
    rw [pointMap_pointMap, pointMap_pointMap]
    rfl
  have hsymm (y : 𝒜.PointOf ((algebraMap k Ω).comp (algebraMap O k))) :
      (𝒜.integralPointEquiv hW).symm (𝒜.pointMap (τ : Ω →+* Ω) (algEquiv_comp_generic τ) y) =
        𝒜.pointMap τW hτW ((𝒜.integralPointEquiv hW).symm y) := by
    apply (𝒜.integralPointEquiv hW).injective
    rw [AddEquiv.apply_symm_apply]
    change _ = 𝒜.restrictGeneric hW _
    rw [hres]
    congr 1
    exact ((𝒜.integralPointEquiv hW).apply_symm_apply y).symm
  change 𝒜.pointMap (IsLocalRing.residue W) rfl
      ((𝒜.integralPointEquiv hW).symm (𝒜.genericPoint (A.map (τ : Ω →ₐ[k] Ω) x))) =
    𝒜.pointMap (residueAut τ hτ) _ (𝒜.pointMap (IsLocalRing.residue W) rfl
      ((𝒜.integralPointEquiv hW).symm (𝒜.genericPoint x)))
  rw [𝒜.genericPoint_map, hsymm, pointMap_pointMap, pointMap_pointMap]
  congr 1

/-- Inertia acts trivially on the points of the special fibre over the residue field of `W`. -/
theorem _root_.SAV.AbVar.GoodModel.pointMap_residueAut_of_inertia (τ : Ω ≃ₐ[k] Ω)
    (hτ : ∀ x, τ x ∈ W ↔ x ∈ W) (hI : ∀ x ∈ W, W.valuation (τ x - x) < 1) :
    𝒜.pointMap (residueAut τ hτ) (residueAut_comp_residueMap hW τ hτ) = AddMonoidHom.id _ := by
  have hid : residueAut τ hτ = RingHom.id _ := by
    ext y
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective y
    rw [IsLocalRing.ResidueField.map_residue, RingHom.id_apply, ← sub_eq_zero, ← map_sub,
      IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
    exact hI x x.2
  ext y
  have key : ∀ (g : IsLocalRing.ResidueField W →+* IsLocalRing.ResidueField W)
      (hg : g.comp (residueMap hW) = residueMap hW), g = RingHom.id _ →
        𝒜.pointMap g hg y = y := by
    rintro g hg rfl
    exact pointMap_id 𝒜 hg y
  exact key _ _ hid

/-- Inertia fixes the reduction of each point of the generic fibre of a good model. -/
theorem _root_.SAV.AbVar.GoodModel.reduction_map_of_inertia (τ : Ω ≃ₐ[k] Ω)
    (hτ : ∀ x, τ x ∈ W ↔ x ∈ W) (hI : ∀ x ∈ W, W.valuation (τ x - x) < 1)
    (x : A.Point Ω) : 𝒜.reduction hW (A.map τ.toAlgHom x) = 𝒜.reduction hW x := by
  rw [𝒜.reduction_map hW τ hτ, 𝒜.pointMap_residueAut_of_inertia hW τ hτ hI]
  rfl

variable (p : ℕ) [Fact p.Prime]

/-- `T → U` commutes with automorphisms of `Ω/k` that preserve `W`. -/
theorem _root_.SAV.AbVar.GoodModel.tateReduction_map (τ : Ω ≃ₐ[k] Ω)
    (hτ : ∀ x, τ x ∈ W ↔ x ∈ W) (t : TateModule p (A.Point Ω)) :
    𝒜.tateReduction hW p (TateModule.mapLinearMap (A.map (τ : Ω →ₐ[k] Ω)) t) =
      TateModule.mapLinearMap (𝒜.pointMap (residueAut τ hτ) (residueAut_comp_residueMap hW τ hτ))
        (𝒜.tateReduction hW p t) := by
  have h : (𝒜.reduction hW).comp (A.map (τ : Ω →ₐ[k] Ω)) =
      (𝒜.pointMap (residueAut τ hτ) (residueAut_comp_residueMap hW τ hτ)).comp
        (𝒜.reduction hW) :=
    AddMonoidHom.ext fun x => 𝒜.reduction_map hW τ hτ x
  simp only [SAV.AbVar.GoodModel.tateReduction, TateModule.mapLinearMap_apply]
  rw [← AddMonoidHom.comp_apply (TateModule.map _) (TateModule.map _),
    ← AddMonoidHom.comp_apply (TateModule.map _) (TateModule.map _),
    ← TateModule.map_comp, ← TateModule.map_comp, h]

/-- **`L` is stable under the decomposition group** of `W`. Reduction of points commutes with an
automorphism `τ` of `Ω/k` that preserves `W` and with the automorphism it induces on the
residue field of `W`, so it maps the kernel `L` of `T → U` to itself. -/
theorem _root_.SAV.AbVar.GoodModel.map_mem_connectedTate (τ : Ω ≃ₐ[k] Ω)
    (hτ : ∀ x, τ x ∈ W ↔ x ∈ W) {t : TateModule p (A.Point Ω)}
    (ht : t ∈ 𝒜.connectedTate hW p) :
    TateModule.mapLinearMap (A.map (τ : Ω →ₐ[k] Ω)) t ∈ 𝒜.connectedTate hW p := by
  have ht' : 𝒜.tateReduction hW p t = 0 := ht
  change 𝒜.tateReduction hW p _ = 0
  rw [𝒜.tateReduction_map hW p τ hτ, ht', map_zero]

/-- **`U` is unramified.** An automorphism `τ` of `Ω/k` that preserves `W` and acts trivially on
its residue field (`τ` is in the inertia group of `W`) acts trivially on the image of `T → U`. -/
theorem _root_.SAV.AbVar.GoodModel.tateReduction_map_of_inertia (τ : Ω ≃ₐ[k] Ω)
    (hτ : ∀ x, τ x ∈ W ↔ x ∈ W) (hI : ∀ x ∈ W, W.valuation (τ x - x) < 1)
    (t : TateModule p (A.Point Ω)) :
    𝒜.tateReduction hW p (TateModule.mapLinearMap (A.map (τ : Ω →ₐ[k] Ω)) t) =
      𝒜.tateReduction hW p t := by
  rw [𝒜.tateReduction_map hW p τ hτ, 𝒜.pointMap_residueAut_of_inertia hW τ hτ hI,
    TateModule.mapLinearMap_apply, TateModule.map_id]
  rfl

end SectionConjecture
