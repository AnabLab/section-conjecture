import SectionConjecture.Standard.CurveModel
import SectionConjecture.Standard.JacobianGenus
import OAI.NumberTheory.Transcendence.PeriodRelations.GoodCurve.Extension
import TauCeti.FieldTheory.FunctionField.RiemannRoch.RatFunc

/-!
# Rational curves in abelian varieties

Extend a point over the rational function field to a morphism from its smooth
projective model. The first coherent cohomology of that model vanishes, so its
Albanese is trivial. The argument works in every characteristic.
-/

open CategoryTheory Limits AlgebraicGeometry SAV
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.AGp
open OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods
open OAI.AlgebraicGeometry.FunctionFieldBSD OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore
open SectionConjecture SectionConjecture.JacobianExistence
open SectionConjecture.LogBound.Vertical (model model_abVar)
open scoped CategoryTheory.MonObj

namespace SectionConjecture

noncomputable section

variable {k F : Type} [Field k] [Field F] [Algebra k F]

private theorem smoothRelDimOne (X : SmoothProjCurve k) [IsIntegral X.toOver.left] :
    SmoothOfRelativeDimension 1 X.toOver.hom := by
  refine Scheme.Hom.smoothOfRelativeDimension_iff_rdim.mpr ⟨inferInstance, fun x ↦ ?_⟩
  exact_mod_cast (X.toOver.hom.rdim_eq_dim x).trans X.dim_eq_one

/-- The valuative criterion extends a morphism from the function field of a smooth
curve to any proper target over the base field. -/
private theorem extend_from_functionField (X : SmoothProjCurve k)
    (ξ : spec k F ⟶ X.toOver) (hξ : Flat ξ.left ∧ Mono ξ.left)
    (Y : Over (Sp k)) [IsProper Y.hom] (u : spec k F ⟶ Y) :
    ∃ f : X.toOver ⟶ Y, ξ ≫ f = u := by
  have : IsIntegral X.toOver.left := GeometricallyIntegral.isIntegral_of_subsingleton X.toOver.hom
  have : SmoothOfRelativeDimension 1 X.toOver.hom := smoothRelDimOne X
  obtain ⟨i, hi⟩ := (Scheme.Hom.flat_mono_iff_generic ξ.left).mp hξ
  have hc : (i.inv ≫ u.left) ≫ Y.hom =
      X.toOver.left.fromSpecStalk (genericPoint X.toOver.left) ≫ X.toOver.hom := by
    rw [← cancel_epi i.hom, Category.assoc i.inv, Iso.hom_inv_id_assoc,
      ← Category.assoc, hi, u.w, ξ.w]
  obtain ⟨U, hU, v, hv, hw⟩ := spread_out_of_isGermInjective' X.toOver.hom Y.hom
    (i.inv ≫ u.left) hc
  have : IsDominant U.ι := Opens.isDominant_ι (U.isOpen.dense ⟨_, hU⟩)
  obtain ⟨f, hf, he⟩ := PeriodRelations.GoodCurve.extend
    X.toOver.hom Y.hom U.ι v hw
  refine ⟨Over.homMk f he, Over.OverMorphism.ext ?_⟩
  change ξ.left ≫ f = u.left
  rw [← hi, Category.assoc, ← U.fromSpecStalkOfMem_ι _ hU,
    Category.assoc, hf, ← hv, Iso.hom_inv_id_assoc]

/-- A zero-dimensional smooth geometrically connected group over a field is the
one-point group. -/
private theorem iso_zeroHom_of_dim_eq_zero (J : AGp (Sp k)) (hJ : J.AbVar)
    (hd : J.dim = 0) : IsIso J.zeroHom.hom := by
  have : GeometricallyIntegral J.alg.π := hJ.toGood.geomIntegral
  have : IsIntegral J.alg.X := GeometricallyIntegral.isIntegral_of_subsingleton J.alg.π
  have hdim : topologicalKrullDim J.alg.X ≤ 0 := by
    rw [hJ.toGood.topologicalKrullDim, hd, Nat.cast_zero]
  have hgen (x : J.alg.X) : IsGenericPoint x Set.univ := by
    let C : TopologicalSpace.IrreducibleCloseds J.alg.X :=
      ⟨closure {x}, isIrreducible_singleton.closure, isClosed_closure⟩
    let U : TopologicalSpace.IrreducibleCloseds J.alg.X :=
      ⟨Set.univ, IrreducibleSpace.isIrreducible_univ _, isClosed_univ⟩
    have hC : IsMax C := Order.krullDim_nonpos_iff_forall_isMax.mp hdim C
    have hUC : U ≤ C := hC (show C ≤ U from Set.subset_univ _)
    exact (Set.subset_univ _).antisymm hUC
  have : Surjective J.zeroHom.hom := ⟨fun x ↦
    ⟨IsLocalRing.closedPoint k, (hgen _).eq (hgen x)⟩⟩
  have : IsClosedImmersion J.zeroHom.hom :=
    isClosedImmersion_of_comp_eq_id _ _ J.zeroHom.over
  exact isIso_of_isClosedImmersion_of_surjective _

/-- The pointed Albanese property for a smooth proper genus-zero curve makes
all its pointed morphisms to abelian varieties zero. -/
private theorem pointed_eq_zero_of_hOne_eq_zero (X : SmoothProjCurve k)
    (p : PicCore.star k ⟶ X.toSFT) [IsIntegral X.toOver.left]
    (hX : X.toSFT.X.𝒪.self.h X.toSFT.π 1 = 0)
    (B : AGp (Sp k)) (hB : B.AbVar) (g : X.toSFT ⟶ B.alg) (hg : p ≫ g = B.zeroHom) :
    g = X.toSFT.toBase ≫ B.zeroHom := by
  have : SmoothOfRelativeDimension 1 X.toSFT.π := smoothRelDimOne X
  have : ConnectedSpace (X.toSFT.π.fiber (IsLocalRing.closedPoint k)) :=
    GeometricallyConnected.geometrically_connectedSpace _ _ _ (.of_hasPullback _ _)
  have : IsProjective X.toSFT.π := PeriodRelations.Proper.Curve.projective _ p.hom p.over
  have : Smooth X.toSFT.π := X.smooth
  obtain ⟨D, P, hDp, hDc, r⟩ := Picard.exists_rep X.toSFT p
  have : IsProper D.alg.π := hDp.isProper
  obtain ⟨C, i, hi⟩ := exists_abPart D
  have : IsClosedImmersion i.alg.hom := hi.closed
  have hdi : Function.Injective (i.d (Sp.pt (RingHom.id k))) :=
    d_injective i (fun x y h ↦ by
      apply pt.ext
      apply i.alg.hom.pt_injective
      simpa only [← alg_val] using congrArg (fun z ↦ z.val) h)
  have : Module.Finite k D.ratLie := Module.Finite.of_surjective
    (Lie.tanEquiv D _).symm.toLinearMap (Lie.tanEquiv D _).symm.surjective
  have hdim : C.dim = 0 := by
    apply Nat.eq_zero_of_le_zero
    exact ((i.d _).finrank_le_finrank_of_injective hdi).trans
      (le_of_eq ((PicCore.Tangent.h r).trans hX))
  obtain ⟨J, Q, q⟩ := DualTheory.exists_dual hi.ab
  obtain ⟨b, -, hb⟩ := pointed_albanese r hi q
  have : IsIso J.zeroHom.hom := iso_zeroHom_of_dim_eq_zero J q.right ((DualTheory.dim q).trans hdim)
  have he : b = X.toSFT.toBase ≫ J.zeroHom := by
    apply SFT.Hom.ext
    have hπ : IsIso J.alg.π := by
      rw [← isIso_comp_left_iff J.zeroHom.hom]
      simpa only [J.zeroHom.over] using (inferInstance : IsIso (𝟙 (Sp k)))
    apply (cancel_mono J.alg.π).mp
    rw [b.over, SFT.comp_hom, Category.assoc, J.zeroHom.over, Category.comp_id, SFT.toBase_hom]
  obtain ⟨ψ, hψ, -⟩ := hb B hB g hg
  rw [← hψ, he, Category.assoc, AGp.comm_alg_zeroHom]

/-- A morphism from a smooth proper genus-zero curve with a rational point to an
abelian variety factors through the ground field. -/
private theorem eq_constant_of_hOne_eq_zero (X : SmoothProjCurve k)
    (p : PicCore.star k ⟶ X.toSFT) [IsIntegral X.toOver.left]
    (hX : X.toSFT.X.𝒪.self.h X.toSFT.π 1 = 0)
    (B : AGp (Sp k)) (hB : B.AbVar) (f : X.toSFT ⟶ B.alg) :
    f = X.toSFT.toBase ≫ p ≫ f := by
  let c : X.toSFT ⟶ B.alg := X.toSFT.toBase ≫ p ≫ f
  let f' : PicCore.over X.toSFT ⟶ B.over := PicCore.toOver f
  let c' : PicCore.over X.toSFT ⟶ B.over := PicCore.toOver c
  let d := f' / c'
  let g : X.toSFT ⟶ B.alg := ⟨d.left, d.w⟩
  have hp : p ≫ g = B.zeroHom := by
    have hpc : p ≫ c = p ≫ f := by
      simp only [c, ← Category.assoc,
        show p ≫ X.toSFT.toBase = 𝟙 _ from Subsingleton.elim _ _, Category.id_comp]
    have hp' : PicCore.toOver p ≫ d = B.oneOver := by
      dsimp only [d]
      rw [GrpObj.comp_div, show PicCore.toOver p ≫ c' = PicCore.toOver (p ≫ c) from rfl, hpc,
        show PicCore.toOver (p ≫ f) = PicCore.toOver p ≫ f' from rfl]
      change (PicCore.toOver p ≫ f') / (PicCore.toOver p ≫ f') = 1
      exact div_self' _
    exact SFT.Hom.ext (congrArg Over.Hom.left hp')
  have hg := pointed_eq_zero_of_hOne_eq_zero X p hX B hB g hp
  have hd : d = 1 := by
    have he : PicCore.toOver X.toSFT.toBase ≫ B.oneOver =
        (1 : PicCore.over X.toSFT ⟶ B.over) := by
      exact MonObj.comp_one (M := B.over) (PicCore.toOver X.toSFT.toBase)
    apply Over.OverMorphism.ext
    rw [← he]
    exact congrArg SFT.Hom.hom hg
  have he : f' = c' := div_eq_one.mp hd
  exact SFT.Hom.ext (congrArg (fun q : PicCore.over X.toSFT ⟶ B.over ↦ q.left) he)

/-- For an algebraically closed field, points of an abelian variety over a rational
function field are constant (Milne, Abelian Varieties, Corollary 3.8). -/
theorem ratFunc_points_constant [IsAlgClosed k] (A : SAV.AbVar k) (x : A.Point (RatFunc k)) :
    ∃ y : A.Point k, x = A.map (Algebra.ofId k (RatFunc k)) y := by
  have hF := TauCeti.IsFunctionField.ratFunc k
  have := hF.essFiniteType
  have hK : IsCurveFunctionField k (RatFunc k) :=
    ⟨IntermediateField.fg_top k (RatFunc k), hF.trdeg_eq_one,
      TauCeti.isIntegrallyClosedIn_iff_forall_isAlgebraic.mp TauCeti.isIntegrallyClosedIn_ratFunc⟩
  obtain ⟨X, ξ, hξ⟩ := hK.exists_smoothProjCurve_of_perfectField
  obtain ⟨u, hu⟩ := extend_from_functionField X ξ hξ A.sch x.toMul
  have : IsIntegral X.toOver.left := GeometricallyIntegral.isIntegral_of_subsingleton X.toOver.hom
  have : CompactSpace X.toOver.left := QuasiCompact.compactSpace_of_compactSpace X.toOver.hom
  obtain ⟨z, -, hz⟩ := (isClosed_univ (X := X.toOver.left)).exists_closed_singleton
    Set.univ_nonempty
  let p : PicCore.star k ⟶ X.toSFT := ⟨pointOfClosedPoint _ z hz, pointOfClosedPoint_comp ..⟩
  have h0 := JacobianGenus.finrank_cohomology_one_eq_genus hK X ξ hξ
  have hX : X.toSFT.X.𝒪.self.h X.toSFT.π 1 = 0 := by
    have h := (JacobianGenus.h_eq_finrank_cohomology X.toSFT.X k X.toSFT.π 1).trans h0
    rw [genus_eq_tauCeti, TauCeti.genus_ratFunc] at h
    exact h
  let f : X.toSFT ⟶ (model A).alg := ⟨u.left, u.w⟩
  have he := eq_constant_of_hOne_eq_zero X p hX (model A) (model_abVar A) f
  have hspec : (spec k k).hom = 𝟙 _ := Spec.map_id _
  let y : A.Point k := Additive.ofMul (Over.homMk (p ≫ f).hom
    ((p ≫ f).over.trans hspec.symm))
  refine ⟨y, Additive.toMul.injective (Over.OverMorphism.ext ?_)⟩
  change x.toMul.left = (specMap (Algebra.ofId k (RatFunc k))).left ≫ (p ≫ f).hom
  rw [← congrArg Over.Hom.left hu]
  change ξ.left ≫ f.hom = (specMap (Algebra.ofId k (RatFunc k))).left ≫ (p ≫ f).hom
  rw [congrArg SFT.Hom.hom he, SFT.comp_hom, SFT.toBase_hom, ← Category.assoc, ξ.w]
  rfl

end
end SectionConjecture
