import SectionConjecture.AbelianVarieties.FiniteFlatLifting
import SectionConjecture.AbelianVarieties.FlatTorsion

/-!
# Lifting torsion points of the special fibre

For a good model `𝒜` over `O` and a valuation subring `W` of an algebraically closed field `Ω` over
`O`, every point of the special fibre over the residue field of `W` killed by `m > 0` is the
reduction of a point of `A(Ω)` killed by `m` (`GoodModel.exists_nsmul_eq_zero_reduction_eq`). The
kernel of `[m]` is finite flat over `O` (`AV.torsionScheme_finite_flat`), so its residue points
lift to sections over `W` (`AV.exists_section_of_finite_flat`). This is the argument of
`AV.finite_and_surjective_torsionReduction` for `m` in place of `p^n`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped MonObj CategoryTheory.Obj

namespace SectionConjecture.AV

open OAI.ArithmeticGeometry.OrdinaryLocus.Openness.DefinitionsTorsion.Construction
  (torsionScheme torsionInclusion torsionPointsEquiv)

variable {k : Type} [Field k] {A : SAV.AbVar k} {O : ValuationSubring k} (𝒜 : A.GoodModel O)
  {Ω : Type} [Field Ω] [Algebra k Ω] {W : ValuationSubring Ω}

/-- `A(Ω) → 𝒜(Ω)`, through the generic fibre, is bijective. -/
theorem bijective_genericPoint' : Function.Bijective (𝒜.genericPoint (Ω := Ω)) := by
  let a := Spec.map (CommRingCat.ofHom (algebraMap O k))
  let i : specOver ((algebraMap k Ω).comp (algebraMap O k)) ≅
      (Over.map a).obj (SAV.spec k Ω) :=
    Over.isoMk (Iso.refl _) (Over.w (SAV.AbVar.GoodModel.specGeneric O Ω))
  let adj := (Over.mapPullbackAdj a).homEquiv (SAV.spec k Ω) 𝒜.sch
  exact (𝒜.generic.symm.homToEquiv.trans (adj.symm.trans i.homFromEquiv.symm)).bijective

/-- Points of the kernel of `[m]` are the points of `𝒜` killed by `m`, after an additive change of
coordinates. -/
def torsionPointEquiv {R : Type} [CommRing R] {f : O →+* R} {M : Type} [AddCommGroup M]
    (e : 𝒜.PointOf f ≃+ M) (m : ℕ) :
    (specOver f ⟶ torsionScheme 𝒜.sch m) ≃ {x : M // m • x = 0} := by
  refine (torsionPointsEquiv 𝒜.sch m (specOver f)).trans ?_
  refine Equiv.subtypeEquiv (Additive.ofMul.trans e.toEquiv) ?_
  intro x
  let u : 𝒜.PointOf f := Additive.ofMul x
  change x ^ m = 1 ↔ m • e u = 0
  rw [← map_nsmul, e.map_eq_zero_iff]
  rfl

variable (hW : W.comap (algebraMap k Ω) = O)

/-- **Lifting torsion of the special fibre.** If `Ω` is algebraically closed and `m > 0`, every
point of `𝒜(κ(W))` killed by `m` is the reduction of a point of `A(Ω)` killed by `m`. -/
theorem _root_.SAV.AbVar.GoodModel.exists_nsmul_eq_zero_reduction_eq [IsAlgClosed Ω] {m : ℕ}
    (hm : 0 < m) (y : 𝒜.PointOf (residueMap hW)) (hy : m • y = 0) :
    ∃ x : A.Point Ω, m • x = 0 ∧ 𝒜.reduction hW x = y := by
  obtain ⟨hfin, hflat⟩ := torsionScheme_finite_flat 𝒜.sch m hm
  let g := AddEquiv.ofBijective _ (bijective_genericPoint' 𝒜 (Ω := Ω))
  let d := AddEquiv.refl (𝒜.PointOf (residueMap hW))
  obtain ⟨t, ht⟩ := (torsionPointEquiv 𝒜 d m).surjective ⟨y, hy⟩
  let T := torsionScheme 𝒜.sch m
  let a := Spec.map (CommRingCat.ofHom (integralMap hW))
  let r := Spec.map (CommRingCat.ofHom (IsLocalRing.residue W))
  have h : t.left ≫ T.hom = r ≫ a :=
    (Over.w t).trans (Over.w (specOverMap (IsLocalRing.residue W)
      (f := integralMap hW) rfl)).symm
  obtain ⟨s, hs, hst⟩ := exists_section_of_finite_flat W (pullback.snd T.hom a)
    (pullback.lift t.left r h) (pullback.lift_snd _ _ _)
  let s' : specOver (integralMap hW) ⟶ T := Over.homMk (s ≫ pullback.fst T.hom a) (by
    rw [Category.assoc, pullback.condition, ← Category.assoc, hs]
    exact Category.id_comp a)
  have hs' : specOverMap (IsLocalRing.residue W) rfl ≫ s' = t := by
    apply Over.OverMorphism.ext
    change r ≫ s ≫ pullback.fst T.hom a = t.left
    rw [← Category.assoc, hst, pullback.lift_fst]
  let e := g.trans (𝒜.integralPointEquiv hW).symm
  let x := torsionPointEquiv 𝒜 e.symm m s'
  refine ⟨x.1, x.2, ?_⟩
  have hy' : y = ((torsionPointEquiv 𝒜 d m) t).1 := (congrArg Subtype.val ht).symm
  rw [hy']
  let j := torsionInclusion 𝒜.sch m
  let u : 𝒜.PointOf (integralMap hW) := Additive.ofMul (s' ≫ j)
  change 𝒜.pointMap (IsLocalRing.residue W) (f := integralMap hW) rfl
    (e (e.symm u)) = Additive.ofMul (t ≫ j)
  rw [e.apply_symm_apply, ← hs', Category.assoc]
  rfl

end SectionConjecture.AV
