import OAI.NumberTheory.ShaAV.Statement.AbVar
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Geometrically.Connected
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
import Mathlib.NumberTheory.Padics.Complex
import TauCeti.Algebra.Module.Torsion.TateModule
import SectionConjecture.Foundations.Jacobian

/-!
# Good reduction, the `p`-rank and the connected–étale sequence (#557, item A7)

Draft §4, `splitlocal.tex` l.15–21, and the choice of `p` in §5 (`splitglobal.tex` l.24–48).

Let `k` be a field with a valuation subring `O`.

* `SAV.AbVar.GoodModel A O` is an abelian scheme over `Spec O` (smooth, proper, geometrically
  connected fibres, commutative group scheme) whose generic fibre is `A` as a group scheme.
  `A.HasGoodReduction O` says that one exists. `SmoothProjCurve.GoodModel` and
  `SmoothProjCurve.HasGoodReduction` are the same for curves: smooth proper models.
* `GoodModel.pRank 𝒜 p` is the `p`-rank of the special fibre: the `ℤ_p`-rank of the Tate module
  of its points over an algebraic closure of the residue field. `A.reductionPRank O p` is this
  number for a chosen good model, and `0` if `A` has bad reduction.
* For an extension `Ω/k` and a valuation subring `W` of `Ω` over `O`, the reduction of points
  `GoodModel.reduction : A(Ω) → 𝒜(κ(W))` is the inverse of the bijection `𝒜(W) → A(Ω)` of the
  valuative criterion, followed by the residue map `𝒜(W) → 𝒜(κ(W))`. On Tate modules it gives
  `GoodModel.tateReduction : T → U`, where `T = T_p A(Ω)` and `U = T_p 𝒜(κ(W))` is the Tate
  module of the geometric special fibre (`GoodModel.SpecialTate`). Its kernel is
  `L = GoodModel.connectedTate`. When `Ω` is algebraically closed this is the connected–étale
  sequence `0 → L → T → U → 0` of `𝒜[p^∞]` (draft §4 l.15–21, citing Tate, *p-divisible
  groups*): `L` is the Tate module of the kernel of reduction, that is of the connected part.

For a number field `K` and an embedding `σ : K →+* ℂ_p`, `placeSubring p σ` is the valuation
subring of the place of `σ`, as in the indexing of places in `PartI/Defect.lean`.

Defined through the reduction of points, as suggested in #557, without Néron models.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti
open scoped MonObj CategoryTheory.Obj

namespace SectionConjecture

/-! ### Points of a group object under the adjunction `Over.map ⊣ Over.pullback` -/

section Adjunction

open CartesianMonoidalCategory MonoidalCategory

variable {C D : Type*} [Category C] [Category D] [CartesianMonoidalCategory C]
  [CartesianMonoidalCategory D] {L : D ⥤ C} {F : C ⥤ D} (adj : L ⊣ F) [F.Monoidal]

/-- The bijection `(X ⟶ F G) ≃ (L X ⟶ G)` of an adjunction respects the group laws when the
right adjoint is monoidal and `F G` carries the induced monoid structure. -/
theorem adjunction_homEquiv_symm_mul (X : D) (G : C) [MonObj G] (f g : X ⟶ F.obj G) :
    (adj.homEquiv X G).symm (f * g) =
      (adj.homEquiv X G).symm f * (adj.homEquiv X G).symm g := by
  have hlift : (adj.homEquiv X (G ⊗ G)).symm (lift f g ≫ Functor.LaxMonoidal.μ F G G) =
      lift ((adj.homEquiv X G).symm f) ((adj.homEquiv X G).symm g) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [← Adjunction.homEquiv_naturality_right_symm, Category.assoc,
        Functor.Monoidal.μ_fst, lift_fst, lift_fst]
    · rw [← Adjunction.homEquiv_naturality_right_symm, Category.assoc,
        Functor.Monoidal.μ_snd, lift_snd, lift_snd]
  rw [CategoryTheory.Hom.mul_def, CategoryTheory.Hom.mul_def, ← hlift,
    ← Adjunction.homEquiv_naturality_right_symm, Category.assoc]
  rfl

end Adjunction

variable {k : Type} [Field k]

/-- The generic fibre: base change along `Spec k → Spec O`. -/
abbrev genericFibre (O : ValuationSubring k) : Over (Spec (.of O)) ⥤ Over (Spec (.of k)) :=
  Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap O k)))

/-- `Spec S` as a scheme over `Spec R`, through a ring map `f : R →+* S`. -/
abbrev specOver {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) : Over (Spec (.of R)) :=
  Over.mk (Spec.map (CommRingCat.ofHom f))

/-- The morphism `Spec S' → Spec S` over `Spec R` induced by a ring map `g : S →+* S'`
compatible with the structure maps. -/
def specOverMap {R S S' : Type} [CommRing R] [CommRing S] [CommRing S'] {f : R →+* S}
    {f' : R →+* S'} (g : S →+* S') (h : g.comp f = f') : specOver f' ⟶ specOver f :=
  Over.homMk (Spec.map (CommRingCat.ofHom g)) (by
    subst h
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    rfl)

/-! ### Valuation rings over `O` -/

section Over

variable {O : ValuationSubring k} {Ω : Type} [Field Ω] [Algebra k Ω] {W : ValuationSubring Ω}

/-- The map `O → W` of valuation rings, for a valuation subring `W` of `Ω` lying over `O`. -/
def integralMap (hW : W.comap (algebraMap k Ω) = O) : O →+* W :=
  ((algebraMap k Ω).comp O.subtype).codRestrict W.toSubring fun x => by
    have hx : (x : k) ∈ W.comap (algebraMap k Ω) := hW ▸ x.2
    exact hx

/-- The map from `O` to the residue field of `W`: the base point of the special fibre. -/
abbrev residueMap (hW : W.comap (algebraMap k Ω) = O) : O →+* IsLocalRing.ResidueField W :=
  (IsLocalRing.residue W).comp (integralMap hW)

theorem algebraMap_comp_integralMap (hW : W.comap (algebraMap k Ω) = O) :
    (algebraMap W Ω).comp (integralMap hW) = (algebraMap k Ω).comp (algebraMap O k) :=
  RingHom.ext fun _ => rfl

end Over

/-! ### Good models of abelian varieties -/

/-- **A good model** of the abelian variety `A` over the valuation subring `O`: an abelian
scheme `𝒜` over `Spec O` (a smooth proper commutative group scheme with geometrically
connected fibres) together with an isomorphism of group schemes from its generic fibre
to `A`. -/
structure _root_.SAV.AbVar.GoodModel (A : SAV.AbVar k) (O : ValuationSubring k) where
  /-- The abelian scheme over `Spec O`. -/
  sch : Over (Spec (.of O))
  [proper : IsProper sch.hom]
  [smooth : Smooth sch.hom]
  [geometricallyConnected : GeometricallyConnected sch.hom]
  [group : GrpObj sch]
  [comm : IsCommMonObj sch]
  /-- The generic fibre of `sch` is `A`. -/
  generic : (genericFibre O).obj sch ≅ A.sch
  isMonHom_generic : IsMonHom generic.hom

attribute [instance] SAV.AbVar.GoodModel.proper SAV.AbVar.GoodModel.smooth
  SAV.AbVar.GoodModel.geometricallyConnected SAV.AbVar.GoodModel.group SAV.AbVar.GoodModel.comm

/-- **Good reduction**: `A` extends to an abelian scheme over `O`. -/
def _root_.SAV.AbVar.HasGoodReduction (A : SAV.AbVar k) (O : ValuationSubring k) : Prop :=
  Nonempty (A.GoodModel O)

section GoodModel

variable {A : SAV.AbVar k} {O : ValuationSubring k} (𝒜 : A.GoodModel O)

attribute [instance] SAV.AbVar.GoodModel.isMonHom_generic

/-- Points of the model over an `O`-algebra `S`, given by its structure map `f : O →+* S`;
additive notation. -/
def _root_.SAV.AbVar.GoodModel.PointOf {S : Type} [CommRing S] (f : O →+* S) : Type :=
  Additive (specOver f ⟶ 𝒜.sch)

instance {S : Type} [CommRing S] (f : O →+* S) : AddCommGroup (𝒜.PointOf f) := by
  unfold SAV.AbVar.GoodModel.PointOf; infer_instance

/-- The map of points induced by a ring map `g : S →+* S'` compatible with the structure maps. -/
def _root_.SAV.AbVar.GoodModel.pointMap {S S' : Type} [CommRing S] [CommRing S']
    {f : O →+* S} {f' : O →+* S'} (g : S →+* S') (h : g.comp f = f') :
    𝒜.PointOf f →+ 𝒜.PointOf f' where
  toFun x := Additive.ofMul (specOverMap g h ≫ Additive.toMul x)
  map_zero' := MonObj.comp_one (M := 𝒜.sch) _
  map_add' x y := MonObj.comp_mul _ (Additive.toMul x) (Additive.toMul y)

/-- The geometric special fibre: `O` maps to an algebraic closure of its residue field. -/
abbrev specialGeometric (O : ValuationSubring k) :
    O →+* AlgebraicClosure (IsLocalRing.ResidueField O) :=
  (algebraMap (IsLocalRing.ResidueField O) _).comp (IsLocalRing.residue O)

/-- **The `p`-rank** of the reduction: the `ℤ_p`-rank of the Tate module of the points of the
special fibre over an algebraic closure of the residue field. When `p` is the residue
characteristic, this is the `f` with `𝒜₀[p](κ̄) ≅ (ℤ/p)^f`. -/
def _root_.SAV.AbVar.GoodModel.pRank (p : ℕ) [Fact p.Prime] : ℕ :=
  Module.finrank ℤ_[p] (TateModule p (𝒜.PointOf (specialGeometric O)))

/-! ### Reduction of geometric points -/

variable {Ω : Type} [Field Ω] [Algebra k Ω] {W : ValuationSubring Ω}

/-- `Spec Ω → Spec O` through `k`, compared with the image of `Spec Ω → Spec k` under `Over.map`. -/
def _root_.SAV.AbVar.GoodModel.specGeneric (O : ValuationSubring k) (Ω : Type) [Field Ω]
    [Algebra k Ω] :
    specOver ((algebraMap k Ω).comp (algebraMap O k)) ⟶
      (Over.map (Spec.map (CommRingCat.ofHom (algebraMap O k)))).obj (SAV.spec k Ω) :=
  Over.homMk (𝟙 _) (by
    change 𝟙 _ ≫ Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [Category.id_comp, ← Spec.map_comp]
    rfl)

/-- `A(Ω)` as points of the model: the generic fibre is `A`. -/
def _root_.SAV.AbVar.GoodModel.genericPoint :
    A.Point Ω →+ 𝒜.PointOf ((algebraMap k Ω).comp (algebraMap O k)) :=
  show Additive (SAV.spec k Ω ⟶ A.sch) →+
      Additive (specOver ((algebraMap k Ω).comp (algebraMap O k)) ⟶ 𝒜.sch) from
  AddMonoidHom.mk' (fun x => Additive.ofMul
    (SAV.AbVar.GoodModel.specGeneric O Ω ≫
      ((Over.mapPullbackAdj (Spec.map (CommRingCat.ofHom (algebraMap O k)))).homEquiv _ _).symm
        (Additive.toMul x ≫ 𝒜.generic.inv))) fun x y => by
    rw [toMul_add, MonObj.mul_comp, adjunction_homEquiv_symm_mul, MonObj.comp_mul, ofMul_mul]

/-- `A(Ω)` is the set of `Ω`-points of the model `𝒜`, since the generic fibre of `𝒜` is `A`. -/
theorem _root_.SAV.AbVar.GoodModel.bijective_genericPoint :
    Function.Bijective (𝒜.genericPoint (Ω := Ω)) := by
  let a := Spec.map (CommRingCat.ofHom (algebraMap O k))
  let i : specOver ((algebraMap k Ω).comp (algebraMap O k)) ≅
      (Over.map a).obj (SAV.spec k Ω) :=
    Over.isoMk (Iso.refl _) (Over.w (SAV.AbVar.GoodModel.specGeneric O Ω))
  let adj := (Over.mapPullbackAdj a).homEquiv (SAV.spec k Ω) 𝒜.sch
  exact (𝒜.generic.symm.homToEquiv.trans (adj.symm.trans i.homFromEquiv.symm)).bijective

/-- Restriction of `W`-points of the model to `Ω`-points. -/
def _root_.SAV.AbVar.GoodModel.restrictGeneric (hW : W.comap (algebraMap k Ω) = O) :
    𝒜.PointOf (integralMap hW) →+ 𝒜.PointOf ((algebraMap k Ω).comp (algebraMap O k)) :=
  𝒜.pointMap (algebraMap W Ω) (algebraMap_comp_integralMap hW)

/-- **Valuative criterion.** Every `Ω`-point of the proper model extends uniquely to a
`W`-point. -/
theorem _root_.SAV.AbVar.GoodModel.bijective_restrictGeneric
    (hW : W.comap (algebraMap k Ω) = O) : Function.Bijective (𝒜.restrictGeneric hW) := by
  have hp : ValuativeCriterion 𝒜.sch.hom := by
    have h : IsProper 𝒜.sch.hom := inferInstance
    rw [IsProper.eq_valuativeCriterion] at h
    exact h.1.1.1
  have hcomp : Spec.map (CommRingCat.ofHom (algebraMap W Ω)) ≫
      Spec.map (CommRingCat.ofHom (integralMap hW)) =
      Spec.map (CommRingCat.ofHom ((algebraMap k Ω).comp (algebraMap O k))) := by
    rw [← Spec.map_comp]
    rfl
  let sq (y : specOver ((algebraMap k Ω).comp (algebraMap O k)) ⟶ 𝒜.sch) :
      ValuativeCommSq 𝒜.sch.hom :=
    { R := W
      K := Ω
      i₁ := y.left
      i₂ := Spec.map (CommRingCat.ofHom (integralMap hW))
      commSq := ⟨(Over.w y).trans hcomp.symm⟩ }
  let lift (x : specOver (integralMap hW) ⟶ 𝒜.sch)
      (y : specOver ((algebraMap k Ω).comp (algebraMap O k)) ⟶ 𝒜.sch)
      (h : specOverMap (algebraMap W Ω) (algebraMap_comp_integralMap hW) ≫ x = y) :
      (sq y).commSq.LiftStruct :=
    { l := x.left
      fac_left := congrArg CommaMorphism.left h
      fac_right := Over.w x }
  constructor
  · intro x x' hxx
    obtain ⟨u⟩ := hp (sq (Additive.toMul (𝒜.restrictGeneric hW x')))
    have h1 : lift (Additive.toMul x) _ (congrArg Additive.toMul hxx) =
        lift (Additive.toMul x') _ rfl := (u.uniq _).trans (u.uniq _).symm
    exact Additive.toMul.injective (Over.OverMorphism.ext (congrArg CommSq.LiftStruct.l h1))
  · intro y
    obtain ⟨u⟩ := hp (sq (Additive.toMul y))
    refine ⟨Additive.ofMul (Over.homMk u.default.l u.default.fac_right), ?_⟩
    exact Additive.toMul.injective (Over.OverMorphism.ext u.default.fac_left)

/-- The bijection `𝒜(W) ≅ 𝒜(Ω)` of the valuative criterion, as an isomorphism of groups. -/
def _root_.SAV.AbVar.GoodModel.integralPointEquiv (hW : W.comap (algebraMap k Ω) = O) :
    𝒜.PointOf (integralMap hW) ≃+ 𝒜.PointOf ((algebraMap k Ω).comp (algebraMap O k)) :=
  AddEquiv.ofBijective _ (𝒜.bijective_restrictGeneric hW)

/-- **Reduction of points** `A(Ω) → 𝒜(κ(W))`: extend a point over `W` (valuative criterion),
then reduce it modulo the maximal ideal of `W`. -/
def _root_.SAV.AbVar.GoodModel.reduction (hW : W.comap (algebraMap k Ω) = O) :
    A.Point Ω →+ 𝒜.PointOf (residueMap hW) :=
  (𝒜.pointMap (IsLocalRing.residue W) rfl).comp
    ((𝒜.integralPointEquiv hW).symm.toAddMonoidHom.comp 𝒜.genericPoint)

/-- `U`: the `p`-adic Tate module of the points of the special fibre over the residue field
of `W`. For `Ω` algebraically closed, the Tate module of the geometric special fibre. -/
abbrev _root_.SAV.AbVar.GoodModel.SpecialTate (hW : W.comap (algebraMap k Ω) = O) (p : ℕ) :=
  TateModule p (𝒜.PointOf (residueMap hW))

/-- **`T → U`**: reduction on `p`-adic Tate modules, `T_p A(Ω) → T_p 𝒜(κ(W))`. -/
def _root_.SAV.AbVar.GoodModel.tateReduction (hW : W.comap (algebraMap k Ω) = O) (p : ℕ)
    [Fact p.Prime] : TateModule p (A.Point Ω) →ₗ[ℤ_[p]] 𝒜.SpecialTate hW p :=
  TateModule.mapLinearMap (𝒜.reduction hW)

/-- **`L`**: the kernel of `T → U`, the Tate module of the `p`-power torsion points that reduce
to zero. For `Ω` algebraically closed it is the Tate module of the connected part of
`𝒜[p^∞]` in the connected–étale sequence `0 → L → T → U → 0` (draft §4 l.15–21). -/
def _root_.SAV.AbVar.GoodModel.connectedTate (hW : W.comap (algebraMap k Ω) = O) (p : ℕ)
    [Fact p.Prime] : Submodule ℤ_[p] (TateModule p (A.Point Ω)) :=
  LinearMap.ker (𝒜.tateReduction hW p)

end GoodModel

open Classical in
/-- **The `p`-rank of the reduction** of `A` at `O`: the `p`-rank of a chosen good model, and `0`
if `A` has bad reduction at `O`. -/
def _root_.SAV.AbVar.reductionPRank (A : SAV.AbVar k) (O : ValuationSubring k) (p : ℕ)
    [Fact p.Prime] : ℕ :=
  if h : A.HasGoodReduction O then h.some.pRank p else 0

/-! ### Good models of curves -/

/-- **A good model** of the curve `X` over the valuation subring `O`: a smooth proper scheme over
`Spec O` with geometrically connected fibres whose generic fibre is `X`. -/
structure SmoothProjCurve.GoodModel (X : SmoothProjCurve k) (O : ValuationSubring k) where
  /-- The model over `Spec O`. -/
  sch : Over (Spec (.of O))
  [proper : IsProper sch.hom]
  [smooth : Smooth sch.hom]
  [geometricallyConnected : GeometricallyConnected sch.hom]
  /-- The generic fibre of `sch` is `X`. -/
  generic : (genericFibre O).obj sch ≅ X.toOver

attribute [instance] SmoothProjCurve.GoodModel.proper SmoothProjCurve.GoodModel.smooth
  SmoothProjCurve.GoodModel.geometricallyConnected

/-- **Good reduction** of a curve: it has a smooth proper model over `O`. -/
def SmoothProjCurve.HasGoodReduction (X : SmoothProjCurve k) (O : ValuationSubring k) : Prop :=
  Nonempty (X.GoodModel O)

/-! ### Places of a number field -/

/-- The valuation subring of `K` at the place of the embedding `σ : K →+* ℂ_p`: the elements
that `σ` maps into `𝓞_ℂ_p`. Places over `p` are indexed by such embeddings, as in
`PartI/Defect.lean`. -/
def placeSubring {K : Type} [Field K] (p : ℕ) [Fact p.Prime] (σ : K →+* ℂ_[p]) :
    ValuationSubring K :=
  (PadicComplexInt p).comap σ

end SectionConjecture
