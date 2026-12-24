import SectionConjecture.AbelianVarieties.FiniteFlatLifting
import SectionConjecture.AbelianVarieties.FlatTorsion

/-!
# Reduction on torsion points of a good model

For the surjection in draft §4 (`splitlocal.tex`, lines 15–23), the finite flat
kernel of multiplication by `p^n` gives both finiteness of the generic torsion
and lifts of all special fibre torsion points, even in residue characteristic `p`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti
open scoped MonObj CategoryTheory.Obj

namespace SectionConjecture.AV

open OAI.ArithmeticGeometry.OrdinaryLocus.Openness.DefinitionsTorsion.Construction
  (torsionScheme torsionInclusion torsionPointsEquiv)
open OAI.ArithmeticGeometry.OrdinaryLocus.Openness.Multiplication.Construction
  (finite_fieldPoints_of_isFinite)

variable {k : Type} [Field k] {A : SAV.AbVar k} {O : ValuationSubring k} (𝒜 : A.GoodModel O)
  {Ω : Type} [Field Ω] [Algebra k Ω] {W : ValuationSubring Ω}

/-- The generic fibre isomorphism and the base change adjunction identify the two
descriptions of a generic point of the model. -/
private theorem bijective_genericPoint :
    Function.Bijective (𝒜.genericPoint (Ω := Ω)) := by
  let a := Spec.map (CommRingCat.ofHom (algebraMap O k))
  let i : specOver ((algebraMap k Ω).comp (algebraMap O k)) ≅
      (Over.map a).obj (SAV.spec k Ω) :=
    Over.isoMk (Iso.refl _) (Over.w (SAV.AbVar.GoodModel.specGeneric O Ω))
  let adj := (Over.mapPullbackAdj a).homEquiv (SAV.spec k Ω) 𝒜.sch
  exact (𝒜.generic.symm.homToEquiv.trans (adj.symm.trans i.homFromEquiv.symm)).bijective

/-- Identify kernel points with a Tate module level, allowing an additive change of
coordinates on the group of model points. -/
private def torsionLevelEquiv {R : Type} [CommRing R] {f : O →+* R}
    {M : Type} [AddCommGroup M] (e : 𝒜.PointOf f ≃+ M) (p n : ℕ) :
    (specOver f ⟶ torsionScheme 𝒜.sch (p ^ n)) ≃ TateModuleLevel p M n := by
  refine (torsionPointsEquiv 𝒜.sch (p ^ n) (specOver f)).trans ?_
  refine Equiv.subtypeEquiv (Additive.ofMul.trans e.toEquiv) ?_
  intro x
  let u : 𝒜.PointOf f := Additive.ofMul x
  change x ^ (p ^ n) = 1 ↔ e u ∈ AddSubgroup.torsionBy M ((p ^ n : ℕ) : ℤ)
  rw [AddSubgroup.torsionBy.nsmul_iff, ← map_nsmul, e.map_eq_zero_iff]
  rfl

variable (hW : W.comap (algebraMap k Ω) = O)

/-- Base change to `W`, lift the prescribed point to a section, and project back to `T`. -/
private theorem exists_lift_of_finite_flat [IsAlgClosed Ω] (T : Over (Spec (.of O)))
    [IsFinite T.hom] [Flat T.hom] (t : specOver (residueMap hW) ⟶ T) :
    ∃ s : specOver (integralMap hW) ⟶ T,
      specOverMap (IsLocalRing.residue W) rfl ≫ s = t := by
  let a := Spec.map (CommRingCat.ofHom (integralMap hW))
  let r := Spec.map (CommRingCat.ofHom (IsLocalRing.residue W))
  have h : t.left ≫ T.hom = r ≫ a :=
    (Over.w t).trans (Over.w (specOverMap (IsLocalRing.residue W)
      (f := integralMap hW) rfl)).symm
  obtain ⟨s, hs, ht⟩ := exists_section_of_finite_flat W (pullback.snd T.hom a)
    (pullback.lift t.left r h) (pullback.lift_snd _ _ _)
  refine ⟨Over.homMk (s ≫ pullback.fst T.hom a) ?_, ?_⟩
  · rw [Category.assoc, pullback.condition, ← Category.assoc, hs]
    exact Category.id_comp a
  · apply Over.OverMorphism.ext
    change r ≫ s ≫ pullback.fst T.hom a = t.left
    rw [← Category.assoc, ht, pullback.lift_fst]

/-- At every level the generic `p^n`-torsion is finite and reduction maps it onto the
`p^n`-torsion of the special fibre over the residue field of `W`. -/
theorem finite_and_surjective_torsionReduction (p : ℕ) [Fact p.Prime] [IsAlgClosed Ω] (n : ℕ) :
    Finite (TateModuleLevel p (A.Point Ω) n) ∧
      Function.Surjective (TateModule.levelMap (p := p) (𝒜.reduction hW) n) := by
  obtain ⟨hfin, hflat⟩ := torsionScheme_finite_flat 𝒜.sch (p ^ n)
    (pow_pos (Fact.out : p.Prime).pos n)
  let g := AddEquiv.ofBijective _ (bijective_genericPoint 𝒜 (Ω := Ω))
  constructor
  · have := finite_fieldPoints_of_isFinite (torsionScheme 𝒜.sch (p ^ n))
      (Spec.map (CommRingCat.ofHom ((algebraMap k Ω).comp (algebraMap O k))))
    exact Finite.of_equiv _ (torsionLevelEquiv 𝒜 g.symm p n)
  · intro y
    let d := AddEquiv.refl (𝒜.PointOf (residueMap hW))
    obtain ⟨t, rfl⟩ := (torsionLevelEquiv 𝒜 d p n).surjective y
    obtain ⟨s, hs⟩ := exists_lift_of_finite_flat hW _ t
    let e := g.trans (𝒜.integralPointEquiv hW).symm
    refine ⟨torsionLevelEquiv 𝒜 e.symm p n s, Subtype.ext ?_⟩
    let j := torsionInclusion 𝒜.sch (p ^ n)
    let u : 𝒜.PointOf (integralMap hW) := Additive.ofMul (s ≫ j)
    change 𝒜.pointMap (IsLocalRing.residue W) (f := integralMap hW) rfl
      (e (e.symm u)) = Additive.ofMul (t ≫ j)
    rw [e.apply_symm_apply, ← hs, Category.assoc]
    rfl

end SectionConjecture.AV
