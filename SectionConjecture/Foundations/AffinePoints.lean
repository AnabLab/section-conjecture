import OAI.NumberTheory.ShaAV.Statement.AbVar
import Mathlib.AlgebraicGeometry.Gluing

/-!
# Morphisms of schemes over `Spec Ω` from their affine points

For (`eq:big`, layerfinite.tex l.114–118) we compare `(Res_{K/ℚ} F)_{ℚ̄}` with the product of
the conjugates of `F` on points with values in `ℚ̄`-algebras. This file turns such a comparison
into an isomorphism of schemes over `Spec Ω`: a family of maps on `L`-points for all
`Ω`-algebras `L`, natural in `L`, comes from a unique morphism.

* `AffinePoints.hom_ext`: morphisms over `Spec Ω` agree if they agree on affine points.
* `AffinePoints.glue`: the morphism defined by a natural family of maps on affine points, with
  `AffinePoints.comp_glue`.
* `AffinePoints.iso`: a natural family of bijections gives an isomorphism.
* `AffinePoints.one_comp`, `AffinePoints.mul_comp`: for group objects, a family of
  homomorphisms gives a morphism of group objects.
-/

open CategoryTheory AlgebraicGeometry Limits SAV MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace SectionConjecture.AffinePoints

noncomputable section

variable {Ω : Type} [Field Ω]

/-- The `Ω`-algebra structure on `C` given by a morphism `Spec C → Spec Ω`. -/
abbrev chartAlgebra {C : CommRingCat} (t : Spec C ⟶ Spec (.of Ω)) : Algebra Ω C :=
  (Spec.preimage t).hom.toAlgebra

theorem chartAlgebra_spec {C : CommRingCat} (t : Spec C ⟶ Spec (.of Ω)) :
    letI := chartAlgebra t
    (spec Ω C).hom = t := by
  change Spec.map (CommRingCat.ofHom (Spec.preimage t).hom) = t
  rw [CommRingCat.ofHom_hom, Spec.map_preimage]

/-- The affine point of `Z` given by a morphism `Spec C → Z`. -/
def chartPoint {Z : Over (Spec (.of Ω))} {C : CommRingCat} (a : Spec C ⟶ Z.left) :
    letI := chartAlgebra (a ≫ Z.hom)
    spec Ω C ⟶ Z :=
  letI := chartAlgebra (a ≫ Z.hom)
  Over.homMk a (chartAlgebra_spec (a ≫ Z.hom)).symm

/-- Morphisms out of a scheme over `Spec Ω` agree if they agree on all affine points. -/
theorem left_ext {Z : Over (Spec (.of Ω))} {T : Scheme} {f₁ f₂ : Z.left ⟶ T}
    (h : ∀ (L : Type) [CommRing L] [Algebra Ω L] (p : spec Ω L ⟶ Z),
      p.left ≫ f₁ = p.left ≫ f₂) : f₁ = f₂ :=
  Z.left.affineOpenCover.openCover.hom_ext _ _ fun j =>
    letI := chartAlgebra (Z.left.affineOpenCover.f j ≫ Z.hom)
    h _ (chartPoint (Z.left.affineOpenCover.f j))

/-- Morphisms over `Spec Ω` agree if they agree on all affine points. -/
theorem hom_ext {Z Y : Over (Spec (.of Ω))} {g h : Z ⟶ Y}
    (H : ∀ (L : Type) [CommRing L] [Algebra Ω L] (p : spec Ω L ⟶ Z), p ≫ g = p ≫ h) :
    g = h :=
  Over.OverMorphism.ext (left_ext fun L _ _ p => congrArg CommaMorphism.left (H L p))

variable {X Y : Over (Spec (.of Ω))}

/-- Naturality of a family of maps on affine points, for all morphisms of affine schemes over
`Spec Ω`. -/
def IsNat (Φ : ∀ (L : Type) [CommRing L] [Algebra Ω L], (spec Ω L ⟶ X) → (spec Ω L ⟶ Y)) :
    Prop :=
  ∀ (L M : Type) [CommRing L] [Algebra Ω L] [CommRing M] [Algebra Ω M]
    (g : spec Ω M ⟶ spec Ω L) (p : spec Ω L ⟶ X), Φ M (g ≫ p) = g ≫ Φ L p

/-- Naturality for algebra maps implies naturality for all morphisms of affine schemes. -/
theorem isNat_of_specMap
    {Φ : ∀ (L : Type) [CommRing L] [Algebra Ω L], (spec Ω L ⟶ X) → (spec Ω L ⟶ Y)}
    (h : ∀ (L M : Type) [CommRing L] [Algebra Ω L] [CommRing M] [Algebra Ω M]
      (f : L →ₐ[Ω] M) (p : spec Ω L ⟶ X), Φ M (specMap f ≫ p) = specMap f ≫ Φ L p) :
    IsNat Φ := by
  intro L M _ _ _ _ g p
  let ψ := Spec.preimage g.left
  have hψ : ψ.hom.comp (algebraMap Ω L) = algebraMap Ω M := by
    have h := Over.w g
    change g.left ≫ Spec.map (CommRingCat.ofHom (algebraMap Ω L)) =
      Spec.map (CommRingCat.ofHom (algebraMap Ω M)) at h
    rw [← Spec.map_preimage g.left, ← Spec.map_comp] at h
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective h)
  let f : L →ₐ[Ω] M := { ψ.hom with commutes' := fun c => congrFun (congrArg DFunLike.coe hψ) c }
  have hg : specMap f = g := by
    apply Over.OverMorphism.ext
    change Spec.map (CommRingCat.ofHom f.toRingHom) = g.left
    exact Spec.map_preimage g.left
  rw [← hg]
  exact h L M f p

section Glue

variable (Φ : ∀ (L : Type) [CommRing L] [Algebra Ω L], (spec Ω L ⟶ X) → (spec Ω L ⟶ Y))
  (hΦ : IsNat Φ)

/-- The value of `Φ` on the charts of the affine open cover of `X`. -/
private def chartMap (j : X.left.affineOpenCover.openCover.I₀) :
    X.left.affineOpenCover.openCover.X j ⟶ Y.left :=
  letI := chartAlgebra (X.left.affineOpenCover.f j ≫ X.hom)
  (Φ _ (chartPoint (X.left.affineOpenCover.f j))).left

include hΦ in
private theorem chartMap_compat (i j : X.left.affineOpenCover.openCover.I₀) :
    pullback.fst (X.left.affineOpenCover.openCover.f i)
        (X.left.affineOpenCover.openCover.f j) ≫ chartMap Φ i =
      pullback.snd _ _ ≫ chartMap Φ j := by
  let 𝒰 := X.left.affineOpenCover.openCover
  apply left_ext (Z := Over.mk (pullback.fst (𝒰.f i) (𝒰.f j) ≫ 𝒰.f i ≫ X.hom))
  intro L _ _ p
  let := chartAlgebra (X.left.affineOpenCover.f i ≫ X.hom)
  let := chartAlgebra (X.left.affineOpenCover.f j ≫ X.hom)
  have hp : p.left ≫ pullback.fst (𝒰.f i) (𝒰.f j) ≫ 𝒰.f i ≫ X.hom = (spec Ω L).hom := p.w
  have hp' : p.left ≫ pullback.snd (𝒰.f i) (𝒰.f j) ≫ 𝒰.f j ≫ X.hom = (spec Ω L).hom :=
    (congrArg (p.left ≫ ·) (pullback.condition_assoc X.hom)).symm.trans hp
  let ci : spec Ω L ⟶ spec Ω (X.left.affineOpenCover.X i) :=
    Over.homMk (p.left ≫ pullback.fst (𝒰.f i) (𝒰.f j))
      ((congrArg ((p.left ≫ pullback.fst (𝒰.f i) (𝒰.f j)) ≫ ·) (chartAlgebra_spec _)).trans
        ((Category.assoc _ _ _).trans hp))
  let cj : spec Ω L ⟶ spec Ω (X.left.affineOpenCover.X j) :=
    Over.homMk (p.left ≫ pullback.snd (𝒰.f i) (𝒰.f j))
      ((congrArg ((p.left ≫ pullback.snd (𝒰.f i) (𝒰.f j)) ≫ ·) (chartAlgebra_spec _)).trans
        ((Category.assoc _ _ _).trans hp'))
  have key : ci ≫ chartPoint (X.left.affineOpenCover.f i) =
      cj ≫ chartPoint (X.left.affineOpenCover.f j) :=
    Over.OverMorphism.ext ((Category.assoc _ _ _).trans
      ((congrArg (p.left ≫ ·) pullback.condition).trans (Category.assoc _ _ _).symm))
  have e1 : p.left ≫ pullback.fst (𝒰.f i) (𝒰.f j) ≫ chartMap Φ i =
      (Φ L (ci ≫ chartPoint (X.left.affineOpenCover.f i))).left :=
    (Category.assoc _ _ _).symm.trans (congrArg Over.Hom.left (hΦ _ _ ci _)).symm
  have e2 : p.left ≫ pullback.snd (𝒰.f i) (𝒰.f j) ≫ chartMap Φ j =
      (Φ L (cj ≫ chartPoint (X.left.affineOpenCover.f j))).left :=
    (Category.assoc _ _ _).symm.trans (congrArg Over.Hom.left (hΦ _ _ cj _)).symm
  exact e1.trans ((congrArg (fun q => (Φ L q).left) key).trans e2.symm)

include hΦ in
private theorem glue_w :
    X.left.affineOpenCover.openCover.glueMorphisms (chartMap Φ) (chartMap_compat Φ hΦ) ≫
      Y.hom = X.hom := by
  refine X.left.affineOpenCover.openCover.hom_ext _ _ fun j => ?_
  let := chartAlgebra (X.left.affineOpenCover.f j ≫ X.hom)
  exact (Scheme.Cover.ι_glueMorphisms_assoc _ _ _ j _).trans
    ((Over.w (Φ _ (chartPoint (X.left.affineOpenCover.f j)))).trans (chartAlgebra_spec _))

/-- The morphism over `Spec Ω` defined by a natural family of maps on affine points. -/
def glue : X ⟶ Y :=
  Over.homMk (X.left.affineOpenCover.openCover.glueMorphisms (chartMap Φ)
    (chartMap_compat Φ hΦ)) (glue_w Φ hΦ)

/-- `glue Φ` induces `Φ` on affine points. -/
theorem comp_glue (L : Type) [CommRing L] [Algebra Ω L] (p : spec Ω L ⟶ X) :
    p ≫ glue Φ hΦ = Φ L p := by
  let 𝒰 := X.left.affineOpenCover.openCover
  let G := 𝒰.glueMorphisms (chartMap Φ) (chartMap_compat Φ hΦ)
  apply Over.OverMorphism.ext
  change p.left ≫ G = (Φ L p).left
  refine Scheme.Cover.hom_ext (𝒰.pullback₁ p.left) _ _ fun j => ?_
  change pullback.fst p.left (𝒰.f j) ≫ p.left ≫ G = pullback.fst p.left (𝒰.f j) ≫ (Φ L p).left
  have h1 : pullback.fst p.left (𝒰.f j) ≫ p.left ≫ G =
      pullback.snd p.left (𝒰.f j) ≫ chartMap Φ j :=
    (pullback.condition_assoc G).trans
      (congrArg (pullback.snd p.left (𝒰.f j) ≫ ·)
        (Scheme.Cover.ι_glueMorphisms 𝒰 (chartMap Φ) (chartMap_compat Φ hΦ) j))
  refine h1.trans ?_
  apply left_ext (Z := Over.mk (pullback.fst p.left (𝒰.f j) ≫ (spec Ω L).hom))
  intro M _ _ r
  let := chartAlgebra (X.left.affineOpenCover.f j ≫ X.hom)
  have hr : r.left ≫ pullback.fst p.left (𝒰.f j) ≫ (spec Ω L).hom = (spec Ω M).hom := r.w
  let d : spec Ω M ⟶ spec Ω L :=
    Over.homMk (r.left ≫ pullback.fst p.left (𝒰.f j)) ((Category.assoc _ _ _).trans hr)
  have hc : (r.left ≫ pullback.snd p.left (𝒰.f j)) ≫
      (spec Ω (X.left.affineOpenCover.X j)).hom = (spec Ω M).hom := by
    refine (congrArg ((r.left ≫ pullback.snd p.left (𝒰.f j)) ≫ ·) (chartAlgebra_spec _)).trans ?_
    refine (Category.assoc _ _ _).trans ((congrArg (r.left ≫ ·)
      (pullback.condition_assoc X.hom).symm).trans ?_)
    refine (congrArg (fun q => r.left ≫ pullback.fst p.left (𝒰.f j) ≫ q) (Over.w p)).trans hr
  let c : spec Ω M ⟶ spec Ω (X.left.affineOpenCover.X j) :=
    Over.homMk (r.left ≫ pullback.snd p.left (𝒰.f j)) hc
  have key : c ≫ chartPoint (X.left.affineOpenCover.f j) = d ≫ p :=
    Over.OverMorphism.ext ((Category.assoc _ _ _).trans
      ((congrArg (r.left ≫ ·) pullback.condition.symm).trans (Category.assoc _ _ _).symm))
  have e1 : r.left ≫ pullback.snd p.left (𝒰.f j) ≫ chartMap Φ j =
      (Φ M (c ≫ chartPoint (X.left.affineOpenCover.f j))).left :=
    (Category.assoc _ _ _).symm.trans (congrArg Over.Hom.left (hΦ _ _ c _)).symm
  have e2 : r.left ≫ pullback.fst p.left (𝒰.f j) ≫ (Φ L p).left = (Φ M (d ≫ p)).left :=
    (Category.assoc _ _ _).symm.trans (congrArg Over.Hom.left (hΦ _ _ d _)).symm
  exact e1.trans ((congrArg (fun q => (Φ M q).left) key).trans e2.symm)

end Glue

section Iso

variable (Φ : ∀ (L : Type) [CommRing L] [Algebra Ω L], (spec Ω L ⟶ X) ≃ (spec Ω L ⟶ Y))
  (hΦ : IsNat fun L _ _ => Φ L)

include hΦ in
theorem isNat_symm : IsNat fun L _ _ => (Φ L).symm := by
  intro L M _ _ _ _ g q
  dsimp only
  apply (Φ M).injective
  rw [Equiv.apply_symm_apply]
  have := hΦ L M g ((Φ L).symm q)
  dsimp only at this
  rw [Equiv.apply_symm_apply] at this
  exact this.symm

/-- **A natural family of bijections on affine points is an isomorphism** over `Spec Ω`. -/
def iso : X ≅ Y where
  hom := glue (fun L _ _ => Φ L) hΦ
  inv := glue (fun L _ _ => (Φ L).symm) (isNat_symm Φ hΦ)
  hom_inv_id := hom_ext fun L _ _ p => by
    rw [← Category.assoc, comp_glue (fun L _ _ => Φ L) hΦ L p,
      comp_glue (fun L _ _ => (Φ L).symm) (isNat_symm Φ hΦ) L, Category.comp_id]
    exact Equiv.symm_apply_apply _ _
  inv_hom_id := hom_ext fun L _ _ p => by
    rw [← Category.assoc, comp_glue (fun L _ _ => (Φ L).symm) (isNat_symm Φ hΦ) L p,
      comp_glue (fun L _ _ => Φ L) hΦ L, Category.comp_id]
    exact Equiv.apply_symm_apply _ _

theorem comp_iso_hom (L : Type) [CommRing L] [Algebra Ω L] (p : spec Ω L ⟶ X) :
    p ≫ (iso Φ hΦ).hom = Φ L p :=
  comp_glue (fun L _ _ => Φ L) hΦ L p

theorem comp_iso_inv (L : Type) [CommRing L] [Algebra Ω L] (p : spec Ω L ⟶ Y) :
    p ≫ (iso Φ hΦ).inv = (Φ L).symm p :=
  comp_glue (fun L _ _ => (Φ L).symm) (isNat_symm Φ hΦ) L p

end Iso

section Group

variable [GrpObj X] [GrpObj Y] {e : X ⟶ Y}

/-- A morphism that preserves the unit on affine points preserves the unit section. -/
theorem one_comp (h : ∀ (L : Type) [CommRing L] [Algebra Ω L], (1 : spec Ω L ⟶ X) ≫ e = 1) :
    η[X] ≫ e = η[Y] :=
  hom_ext fun L _ _ p => by
    have hp : p = toUnit _ := toUnit_unique _ _
    rw [← Category.assoc, hp, ← Hom.one_def, h, Hom.one_def]

/-- A morphism that is additive on affine points preserves the multiplication. -/
theorem mul_comp (h : ∀ (L : Type) [CommRing L] [Algebra Ω L] (p q : spec Ω L ⟶ X),
    (p * q) ≫ e = p ≫ e * q ≫ e) :
    μ[X] ≫ e = (e ⊗ₘ e) ≫ μ[Y] :=
  hom_ext fun L _ _ p => by
    rw [← lift_comp_fst_snd p, ← Category.assoc, ← Hom.mul_def, h, ← Category.assoc, lift_map,
      ← Hom.mul_def]

end Group

end

end SectionConjecture.AffinePoints
