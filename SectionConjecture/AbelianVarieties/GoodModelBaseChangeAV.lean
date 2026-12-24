import SectionConjecture.AbelianVarieties.GoodModelBaseChange
import SectionConjecture.AbelianVarieties.GoodReductionUnique
import SectionConjecture.Foundations.AbelJacobiBaseChange
import SectionConjecture.Foundations.AbVarBaseChange
import SectionConjecture.PartI.Defect

/-!
# Good reduction, `p`-rank and dimension under base change (#1027)

Theorem 5.1 (`metrotower`) assumes good reduction of `X` and a positive `p`-rank of `J_X` over the
number field `K`, at `placeSubring p σ₀`. Theorem 4.3 (`splitnorm`) and `exists_goodModels` work
over a `p`-adic field `k` through which `σ₀` factors. This file passes from `K` to `k`.

Let `φ : k →+* Ω` be a map of fields, `O` a valuation subring of `k` and `W` a valuation subring
of `Ω` with `W.comap φ = O`.

* `SAVGoodModel.baseChange 𝒜 φ hW B e`: for a good model `𝒜` of the abelian variety `A` over `O`
  and an abelian variety `B` over `Ω` with an isomorphism of group schemes `e : A_Ω ≅ B`, the base
  change `𝒜 ×_O W` is a good model of `B`.
* `SAVGoodModel.pRank_baseChange`: if the residue field of `W` is algebraic over that of `O`,
  base change does not change the `p`-rank. The points of `𝒜 ×_O W` over `κ̄(W)` are the points
  of `𝒜` over `κ̄(W)`, and `κ̄(W)` is an algebraic closure of `κ(O)`.
* `SAVGoodModel.reductionPRank_eq_pRank`: if moreover `W` is a discrete valuation ring, the
  `p`-rank of the reduction of `A` at `O` is the `p`-rank of any good model of `B` over `W`. This
  uses the uniqueness of good models over a DVR (`GoodModel.reductionPRank_eq`).
* `SAVGoodModel.curve_hasGoodReduction_baseChange`, `SAVGoodModel.jacobian_reductionPRank_eq` and
  `SAVGoodModel.dimNat_baseChange_jacobian`: the three statements in the form used by the proof of
  Theorem 5.1, for `X_k` and the Jacobian `J_k` of `AbelJacobiSystem.baseChange`. There, the
  good reduction of `J` at `O` comes from a positive `p`-rank
  (`SAVGoodModel.hasGoodReduction_of_reductionPRank_pos`), and `W` lies over
  `placeSubring p σ₀` when `σ₀ = τ ∘ (K → k)` (`SAVGoodModel.placeSubring_comap`).

For `k = ℚ_p`, the valuation ring `placeSubring p (algebraMap ℚ_[p] ℂ_[p])` is a discrete
valuation ring with residue field `𝔽_p` (`Standard/SplitPlace.lean`, #975), which gives the
hypotheses `[IsDiscreteValuationRing W]` and `isIntegral_residueFieldMap_of_finite`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti
open scoped MonObj CategoryTheory.Obj

namespace SectionConjecture.SAVGoodModel

open SmoothProjCurve.GoodModel (comapRingHom)

variable {k Ω : Type} [Field k] [Field Ω] {O : ValuationSubring k} {W : ValuationSubring Ω}

/-! ### The map of residue fields -/

/-- The map `O → W` of valuation rings is local. -/
theorem isLocalHom_comapRingHom (φ : k →+* Ω) (hW : W.comap φ = O) :
    IsLocalHom (comapRingHom φ hW) := by
  refine ⟨fun a ha => ?_⟩
  obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.mp ha
  have hb' : φ (a : k) * (b : Ω) = 1 := congrArg Subtype.val hb
  have ha0 : (a : k) ≠ 0 := by
    intro h
    rw [h, map_zero, zero_mul] at hb'
    exact zero_ne_one hb'
  have hinv : (a : k)⁻¹ ∈ O := by
    have h : (a : k)⁻¹ ∈ W.comap φ := by
      change φ (a : k)⁻¹ ∈ W
      rw [map_inv₀, ← eq_inv_of_mul_eq_one_right hb']
      exact b.2
    exact hW ▸ h
  exact isUnit_iff_exists_inv.mpr ⟨⟨_, hinv⟩, Subtype.ext (mul_inv_cancel₀ ha0)⟩

/-- The map `κ(O) → κ(W)` of residue fields. -/
def residueFieldMap (φ : k →+* Ω) (hW : W.comap φ = O) :
    IsLocalRing.ResidueField O →+* IsLocalRing.ResidueField W :=
  haveI := isLocalHom_comapRingHom φ hW
  IsLocalRing.ResidueField.map (comapRingHom φ hW)

/-- `κ(O) → κ(W)` sends the residue of `x` to the residue of its image in `W`. -/
theorem residueFieldMap_residue (φ : k →+* Ω) (hW : W.comap φ = O) (x : O) :
    residueFieldMap φ hW (IsLocalRing.residue O x) =
      IsLocalRing.residue W (comapRingHom φ hW x) :=
  haveI := isLocalHom_comapRingHom φ hW
  IsLocalRing.ResidueField.map_residue _ x

/-- A finite residue field of `W` is algebraic over the residue field of `O`. -/
theorem isIntegral_residueFieldMap_of_finite (φ : k →+* Ω) (hW : W.comap φ = O)
    [Finite (IsLocalRing.ResidueField W)] : (residueFieldMap φ hW).IsIntegral := by
  let _ := (residueFieldMap φ hW).toAlgebra
  have : Module.Finite (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField W) :=
    Module.Finite.of_finite
  exact fun x => Algebra.IsIntegral.isIntegral (R := IsLocalRing.ResidueField O) x

/-- If `κ(W)` is algebraic over `κ(O)`, the algebraic closures of the two residue fields are
isomorphic, compatibly with the maps from `O`. -/
theorem exists_closureEquiv (φ : k →+* Ω) (hW : W.comap φ = O)
    (hκ : (residueFieldMap φ hW).IsIntegral) :
    ∃ τ : AlgebraicClosure (IsLocalRing.ResidueField O) ≃+*
        AlgebraicClosure (IsLocalRing.ResidueField W),
      τ.toRingHom.comp (specialGeometric O) = (specialGeometric W).comp (comapRingHom φ hW) := by
  let _ := (residueFieldMap φ hW).toAlgebra
  have : Algebra.IsIntegral (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField W) := ⟨hκ⟩
  let τ := (IsAlgClosure.equivOfAlgebraic (IsLocalRing.ResidueField O)
    (IsLocalRing.ResidueField W) (AlgebraicClosure (IsLocalRing.ResidueField W))
    (AlgebraicClosure (IsLocalRing.ResidueField O))).symm
  refine ⟨τ.toRingEquiv, RingHom.ext fun x => ?_⟩
  change τ (algebraMap _ _ (IsLocalRing.residue O x)) =
    algebraMap (IsLocalRing.ResidueField W) _ (IsLocalRing.residue W (comapRingHom φ hW x))
  rw [AlgEquiv.commutes, ← residueFieldMap_residue]
  exact IsScalarTower.algebraMap_apply (IsLocalRing.ResidueField O)
    (IsLocalRing.ResidueField W) (AlgebraicClosure (IsLocalRing.ResidueField W)) _

/-! ### Group structures under pullback -/

/-- Pullbacks along equal morphisms agree as group objects. -/
def monPullbackCongr {X Y : Scheme} {f g : X ⟶ Y} (h : f = g) (M : Mon (Over Y)) :
    (Over.pullback f).mapMon.obj M ≅ (Over.pullback g).mapMon.obj M :=
  eqToIso (by subst h; rfl)

variable {A : SAV.AbVar k}

/-- The generic fibre of `𝒜 ×_O W` is `B`, as group objects: the pasting of pullbacks
`(𝒜 ×_O W) ×_W Ω ≅ (𝒜 ×_O k) ×_k Ω`, the generic fibre of `𝒜` and `e : A_Ω ≅ B`. -/
def genericMonIso (𝒜 : A.GoodModel O) (φ : k →+* Ω) (hW : W.comap φ = O) (B : SAV.AbVar Ω)
    (e : (Over.pullback (Spec.map (CommRingCat.ofHom φ))).obj A.sch ≅ B.sch)
    [IsMonHom e.hom] :
    (genericFibre W).mapMon.obj
        ((Over.pullback (Spec.map (CommRingCat.ofHom (comapRingHom φ hW)))).mapMon.obj
          (Mon.mk 𝒜.sch)) ≅ Mon.mk B.sch :=
  (Functor.mapMonCompIso.app (Mon.mk 𝒜.sch)).symm ≪≫
    (Functor.mapMonNatIso (Over.pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap W Ω)))
      (Spec.map (CommRingCat.ofHom (comapRingHom φ hW))))).symm.app (Mon.mk 𝒜.sch) ≪≫
    monPullbackCongr (SmoothProjCurve.GoodModel.spec_map_comp_comapRingHom φ hW)
      (Mon.mk 𝒜.sch) ≪≫
    (Functor.mapMonNatIso (Over.pullbackComp (Spec.map (CommRingCat.ofHom φ))
      (Spec.map (CommRingCat.ofHom (algebraMap O k))))).app (Mon.mk 𝒜.sch) ≪≫
    (Functor.mapMonCompIso.app (Mon.mk 𝒜.sch)) ≪≫
    (Over.pullback (Spec.map (CommRingCat.ofHom φ))).mapMon.mapIso
      (Mon.mkIso' (M := (genericFibre O).obj 𝒜.sch) (N := A.sch) 𝒜.generic) ≪≫
    Mon.mkIso' e

/-! ### Base change of a good model of an abelian variety -/

/-- **Base change of a good model** of an abelian variety along `O → W`. The model is `𝒜 ×_O W`
with the group structure induced by pullback; its generic fibre is identified with `B` through
the pasting of pullbacks, the generic fibre of `𝒜` and the isomorphism `e : A_Ω ≅ B`. -/
def baseChange (𝒜 : A.GoodModel O) (φ : k →+* Ω) (hW : W.comap φ = O) (B : SAV.AbVar Ω)
    (e : (Over.pullback (Spec.map (CommRingCat.ofHom φ))).obj A.sch ≅ B.sch)
    [IsMonHom e.hom] : B.GoodModel W where
  sch := (Over.pullback (Spec.map (CommRingCat.ofHom (comapRingHom φ hW)))).obj 𝒜.sch
  proper := inferInstanceAs
    (IsProper (pullback.snd 𝒜.sch.hom (Spec.map (CommRingCat.ofHom (comapRingHom φ hW)))))
  smooth := inferInstanceAs
    (Smooth (pullback.snd 𝒜.sch.hom (Spec.map (CommRingCat.ofHom (comapRingHom φ hW)))))
  geometricallyConnected := inferInstanceAs
    (GeometricallyConnected
      (pullback.snd 𝒜.sch.hom (Spec.map (CommRingCat.ofHom (comapRingHom φ hW)))))
  group := Functor.grpObjObj
  comm := Functor.isCommMonObj_obj
  generic := (Mon.forget _).mapIso (genericMonIso 𝒜 φ hW B e)
  isMonHom_generic := (genericMonIso 𝒜 φ hW B e).hom.isMonHom_hom

variable (𝒜 : A.GoodModel O) (φ : k →+* Ω) (hW : W.comap φ = O) (B : SAV.AbVar Ω)
  (e : (Over.pullback (Spec.map (CommRingCat.ofHom φ))).obj A.sch ≅ B.sch) [IsMonHom e.hom]

/-- The scheme of `baseChange 𝒜 φ hW B e` is `𝒜 ×_O W`. -/
theorem baseChange_sch :
    (baseChange 𝒜 φ hW B e).sch =
      (Over.pullback (Spec.map (CommRingCat.ofHom (comapRingHom φ hW)))).obj 𝒜.sch :=
  rfl

/-! ### Points and the `p`-rank -/

/-- `Spec S → Spec W → Spec O` is `Spec S → Spec O` for `g : W →+* S`. -/
def specOverMapIso {S : Type} [CommRing S] (g : W →+* S) :
    (Over.map (Spec.map (CommRingCat.ofHom (comapRingHom φ hW)))).obj (specOver g) ≅
      specOver (g.comp (comapRingHom φ hW)) :=
  Over.isoMk (Iso.refl _) (by
    change 𝟙 _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
    rw [Category.id_comp, ← Spec.map_comp]
    rfl)

/-- The adjunction `Over.map ⊣ Over.pullback` along `Spec W → Spec O`. -/
abbrev bcAdj := Over.mapPullbackAdj (Spec.map (CommRingCat.ofHom (comapRingHom φ hW)))

/-- **Points of the base change.** For a `W`-algebra `S`, the `S`-points of `𝒜 ×_O W` are the
`S`-points of `𝒜`, as groups. -/
def pointEquiv {S : Type} [CommRing S] (g : W →+* S) :
    (baseChange 𝒜 φ hW B e).PointOf g ≃+ 𝒜.PointOf (g.comp (comapRingHom φ hW)) :=
  show Additive (specOver g ⟶
      (Over.pullback (Spec.map (CommRingCat.ofHom (comapRingHom φ hW)))).obj 𝒜.sch) ≃+
    Additive (specOver (g.comp (comapRingHom φ hW)) ⟶ 𝒜.sch) from
  { toFun := fun x => Additive.ofMul ((specOverMapIso φ hW g).inv ≫
      ((bcAdj φ hW).homEquiv _ _).symm (Additive.toMul x))
    invFun := fun y => Additive.ofMul
      ((bcAdj φ hW).homEquiv _ _ ((specOverMapIso φ hW g).hom ≫ Additive.toMul y))
    left_inv := fun x => by
      simp
    right_inv := fun y => by
      simp
    map_add' := fun x y => by
      rw [toMul_add, adjunction_homEquiv_symm_mul, MonObj.comp_mul, ofMul_mul] }

/-- `specOverMap` respects composition. -/
theorem specOverMap_comp {R S S' S'' : Type} [CommRing R] [CommRing S] [CommRing S']
    [CommRing S''] {f : R →+* S} {f' : R →+* S'} {f'' : R →+* S''} (g : S →+* S')
    (g' : S' →+* S'') (h : g.comp f = f') (h' : g'.comp f' = f'') :
    specOverMap g' h' ≫ specOverMap g h =
      specOverMap (g'.comp g) (by rw [RingHom.comp_assoc, h, h']) := by
  ext
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp]
  rfl

/-- `specOverMap` of the identity is the identity. -/
theorem specOverMap_eq_id {R S : Type} [CommRing R] [CommRing S] {f : R →+* S} (g : S →+* S)
    (hg : g = RingHom.id S) (h : g.comp f = f) : specOverMap g h = 𝟙 _ := by
  subst hg
  ext
  change Spec.map (CommRingCat.ofHom (RingHom.id S)) = 𝟙 _
  rw [CommRingCat.ofHom_id, Spec.map_id]

/-- An isomorphism `τ : S ≃+* S'` of `O`-algebras identifies the points of a good model. -/
def pointEquivOfRingEquiv {R : SAV.AbVar k} (ℛ : R.GoodModel O) {S S' : Type} [CommRing S]
    [CommRing S'] {f : O →+* S} {f' : O →+* S'} (τ : S ≃+* S')
    (h : τ.toRingHom.comp f = f') : ℛ.PointOf f ≃+ ℛ.PointOf f' :=
  have h' : τ.symm.toRingHom.comp f' = f := by
    rw [← h, ← RingHom.comp_assoc, RingEquiv.symm_toRingHom_comp_toRingHom, RingHom.id_comp]
  { ℛ.pointMap τ.toRingHom h with
    invFun := ℛ.pointMap τ.symm.toRingHom h'
    left_inv := fun x => by
      apply Additive.toMul.injective
      change specOverMap _ h' ≫ specOverMap _ h ≫ _ = _
      rw [← Category.assoc, specOverMap_comp,
        specOverMap_eq_id _ (RingEquiv.symm_toRingHom_comp_toRingHom τ), Category.id_comp]
    right_inv := fun y => by
      apply Additive.toMul.injective
      change specOverMap _ h ≫ specOverMap _ h' ≫ _ = _
      rw [← Category.assoc, specOverMap_comp,
        specOverMap_eq_id _ (RingEquiv.toRingHom_comp_symm_toRingHom τ), Category.id_comp] }

/-- Two additive groups that are isomorphic have Tate modules of the same rank. -/
theorem finrank_tateModule_eq {M N : Type} [AddCommGroup M] [AddCommGroup N] (u : M ≃+ N)
    (p : ℕ) [Fact p.Prime] :
    Module.finrank ℤ_[p] (TateModule p M) = Module.finrank ℤ_[p] (TateModule p N) := by
  let E : TateModule p M ≃ₗ[ℤ_[p]] TateModule p N :=
    LinearEquiv.ofLinearMap (TateModule.mapLinearMap u.toAddMonoidHom)
      (TateModule.mapLinearMap u.symm.toAddMonoidHom)
      (by
        ext x n
        simp [TateModule.mapLinearMap_apply, TateModule.proj_map])
      (by
        ext x n
        simp [TateModule.mapLinearMap_apply, TateModule.proj_map])
  exact E.finrank_eq

/-- **Base change does not change the `p`-rank**, when the residue field of `W` is algebraic over
that of `O`: `κ̄(W)` is then an algebraic closure of `κ(O)`. -/
theorem pRank_baseChange (hκ : (residueFieldMap φ hW).IsIntegral) (p : ℕ) [Fact p.Prime] :
    (baseChange 𝒜 φ hW B e).pRank p = 𝒜.pRank p := by
  obtain ⟨τ, hτ⟩ := exists_closureEquiv φ hW hκ
  exact (finrank_tateModule_eq ((pointEquiv 𝒜 φ hW B e (specialGeometric W)).trans
    (pointEquivOfRingEquiv 𝒜 τ hτ).symm) p)

include e in
/-- **The `p`-rank of the reduction after base change.** If `A` has good reduction at `O`, `W` is
a discrete valuation ring and its residue field is algebraic over that of `O`, then the `p`-rank
of the reduction of `A` at `O` is the `p`-rank of any good model of `B ≅ A_Ω` over `W`. -/
theorem reductionPRank_eq_pRank [IsDiscreteValuationRing W]
    (hκ : (residueFieldMap φ hW).IsIntegral) (h : A.HasGoodReduction O) (ℬ : B.GoodModel W)
    (p : ℕ) [Fact p.Prime] : A.reductionPRank O p = ℬ.pRank p := by
  have h₁ : A.reductionPRank O p = h.some.pRank p := by
    unfold SAV.AbVar.reductionPRank
    split_ifs
    rfl
  rw [h₁, ← pRank_baseChange h.some φ hW B e hκ p]
  exact SAV.AbVar.GoodModel.pRank_eq _ _ p

omit [Field Ω] in
/-- A positive `p`-rank of the reduction forces good reduction: the `p`-rank is `0` at a place of
bad reduction. -/
theorem hasGoodReduction_of_reductionPRank_pos {p : ℕ} [Fact p.Prime]
    (h : 0 < A.reductionPRank O p) : A.HasGoodReduction O := by
  by_contra h'
  simp [SAV.AbVar.reductionPRank, h'] at h

/-- The place of `τ ∘ φ` is the restriction along `φ` of the place of `τ`. -/
theorem placeSubring_comap {K : Type} [Field K] (p : ℕ) [Fact p.Prime] (τ : k →+* ℂ_[p])
    (φ : K →+* k) : (placeSubring p τ).comap φ = placeSubring p (τ.comp φ) := by
  ext x
  rfl

/-! ### The form used in Theorem 5.1 -/

section Jacobian

variable {K : Type} [Field K] [Algebra K k] {O' : ValuationSubring K} {W' : ValuationSubring k}

/-- **(a) Good reduction of the curve after base change**: if `X` has good reduction at `O'` and
`W'` lies over `O'`, then `X_k` has good reduction at `W'`. -/
theorem curve_hasGoodReduction_baseChange {X : SmoothProjCurve K} (h : X.HasGoodReduction O')
    (hW : W'.comap (algebraMap K k) = O') : (X.baseChangeCurve k).HasGoodReduction W' :=
  h.baseChange (algebraMap K k) hW (X.baseChangeCurve k) (Iso.refl _)

/-- **(b) The `p`-rank of the Jacobian after base change.** If the reduction of `J` at `O'` has
positive `p`-rank, `W'` is a discrete valuation ring over `O'` and its residue field is algebraic
over that of `O'`, then the `p`-rank of the reduction of `J` at `O'` is the `p`-rank of any good
model of `J_k` over `W'`. -/
theorem jacobian_reductionPRank_eq {X : SmoothProjCurve K} (𝒥 : X.AbelJacobiSystem)
    [IsDiscreteValuationRing W'] (hW : W'.comap (algebraMap K k) = O')
    (hκ : (residueFieldMap (algebraMap K k) hW).IsIntegral) {p : ℕ} [Fact p.Prime]
    (h : 0 < (ofTC 𝒥.J).reductionPRank O' p) (ℬ : (ofTC (𝒥.baseChange k).J).GoodModel W') :
    (ofTC 𝒥.J).reductionPRank O' p = ℬ.pRank p :=
  let e : (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K k)))).obj (ofTC 𝒥.J).sch ≅
      (ofTC (𝒥.baseChange k).J).sch := Iso.refl _
  have : IsMonHom e.hom := inferInstanceAs (IsMonHom (𝟙 _))
  reductionPRank_eq_pRank (algebraMap K k) hW (ofTC (𝒥.baseChange k).J) e hκ
    (hasGoodReduction_of_reductionPRank_pos h) ℬ p

/-- **(d) The dimension of the Jacobian** does not change under base change. -/
theorem dimNat_baseChange_jacobian {X : SmoothProjCurve K} (𝒥 : X.AbelJacobiSystem) :
    (ofTC (𝒥.baseChange k).J).dimNat = (ofTC 𝒥.J).dimNat :=
  congrArg (fun d => (WithBot.unbotD 0 d).toNat) (AV.baseChange_dim (k := k) (ofTC 𝒥.J))

end Jacobian

end SectionConjecture.SAVGoodModel
