import SectionConjecture.Standard.RelativePicZero
import SectionConjecture.Standard.PicardZeroReduction
import OAI.AlgebraicGeometry.FunctionFieldBSD.PicardSchemes.Morph
import OAI.AlgebraicGeometry.FunctionFieldBSD.PicardSchemes.Eval
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# The Picard variety of a curve and its reduction

The descended `Pic⁰` of a smooth projective curve (`exists_picZero_form`) is an abelian variety,
because the Picard scheme of a curve is smooth (`smooth_of_representsZero`). If the curve has a
good model over a discrete valuation ring, this abelian variety has good reduction
(`hasGoodReduction_of_representsZero`). Together they give the Picard scheme for §4
(`splitlocal.tex`, lines 5–21).
-/

namespace SectionConjecture.JacobianExistence

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.AGp
open OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods
open OAI.AlgebraicGeometry.FunctionFieldBSD OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore

/-- Compare two Picard schemes across a cartesian identification of pointed curves. -/
theorem smooth_of_representsZero_cart {K : Type} [Field K] {Y Z : SchFT K}
    {y : star K ⟶ Y} {z : star K ⟶ Z} (c : SFT.Cart (𝟙 (Sp K)) Z Y)
    (hz : z.hom ≫ c.hom = y.hom)
    {D E : AGp (Sp K)} {P : Lines Y (PicCore.over D.alg)}
    {Q : Lines Z (PicCore.over E.alg)} (r : RepresentsZero Y y D P)
    (s : RepresentsZero Z z E Q) (hE : Smooth E.alg.π) : Smooth D.alg.π := by
  have r' := r.base c (Cart.id D) (x' := z) (hz.trans (Category.id_comp _).symm)
  obtain ⟨e, -⟩ := r'.exists_iso s
  exact MorphismProperty.of_isPullback (Cart.ofIso e).alg.pb hE

/-- Let `Y` be a smooth projective geometrically connected curve over a
field `K` with a rational point `y`. A group scheme `D` over `K` representing the families of
fibrewise algebraically trivial line bundles on `Y` trivial along `y` (that is, `Pic⁰_{Y/K}`)
is smooth over `K`.

By the relative Picard theorem on the constant family over `K⟦t⟧`, the special fibre is
a smooth group scheme representing the same functor. Compare along the cartesian
identification of the pointed special fibre with `(Y, y)` (draft §4, `splitlocal.tex`,
lines 5–21). -/
theorem smooth_of_representsZero {K : Type} [Field K] {Y : SchFT K} [IsProjective Y.π]
    [SmoothOfRelativeDimension 1 Y.π] [GeometricallyConnected Y.π] {y : star K ⟶ Y}
    {D : AGp (Sp K)} {P : Lines Y (PicCore.over D.alg)} (r : RepresentsZero Y y D P) :
    Smooth D.alg.π := by
  let u := Spec.map (CommRingCat.ofHom (PowerSeries.C : K →+* PowerSeries K))
  let v := Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff : PowerSeries K →+* K))
  have vu : v ≫ u = 𝟙 (Sp K) := by
    unfold v u
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, PowerSeries.constantCoeff_comp_C]
    exact Spec.map_id _
  have := SmoothOfRelativeDimension.smooth 1 Y.π
  have := IsProjective.isProper Y.π
  let X := Y.baseChange u
  have : Smooth X.π := MorphismProperty.of_isPullback (Y.cart u).pb inferInstance
  have : IsProper X.π := MorphismProperty.of_isPullback (Y.cart u).pb inferInstance
  have : GeometricallyConnected X.π :=
    MorphismProperty.of_isPullback (Y.cart u).pb inferInstance
  have hd : ∀ t, X.π.rdim t = 1 := fun t ↦
    (Scheme.Hom.rdim_baseChange (Y.cart u).pb t).trans
      ((Scheme.Hom.smoothOfRelativeDimension_iff_rdim.mp
        (inferInstance : SmoothOfRelativeDimension 1 Y.π)).2 _)
  let q : SFT.base _ ⟶ X := sectionBaseChange y u
  have hq : q.hom ≫ (Y.cart u).hom = u ≫ y.hom :=
    pullback.lift_fst _ _ _
  obtain ⟨𝒥, _, _, hs, _, hrep⟩ := exists_picZero_abelianScheme X hd q
  obtain ⟨Q, hQ, _⟩ := hrep K PowerSeries.constantCoeff
  let z := sectionBaseChange q v
  have hz : z.hom ≫ (X.cart v).hom = v ≫ q.hom := pullback.lift_fst _ _ _
  have hE : Smooth (𝒥.baseChange v).alg.π :=
    MorphismProperty.of_isPullback (𝒥.cart v).alg.pb hs
  let c : SFT.Cart (𝟙 (Sp K)) (X.baseChange v) Y :=
    ((X.cart v).comp (Y.cart u)).cast vu
  have hzy : z.hom ≫ c.hom = y.hom := by
    change z.hom ≫ (X.cart v).hom ≫ (Y.cart u).hom = _
    rw [← Category.assoc, hz, Category.assoc, hq, ← Category.assoc, vu, Category.id_comp]
  exact smooth_of_representsZero_cart c hzy r hQ hE

variable {k : Type} [Field k]

/-- **Standard result.** Let `O` be a discrete valuation ring with fraction field `k`, and `X/k`
a smooth projective geometrically integral curve with a smooth proper model `𝒳` over `O` with
geometrically connected fibres. Then the Picard variety `Pic⁰_{X/k}` has good reduction. Here
`Pic⁰_{X/k}` is an abelian variety `C` over `k` such that, over every extension `L` of `k` and
for every point `x` of `X_L`, `C_L` represents the families of fibrewise algebraically trivial
line bundles on `X_L` trivial along `x`, with addition given by tensor product.

Namely `Pic⁰_{𝒳/O}` is an abelian scheme (S. Bosch, W. Lütkebohmert, M. Raynaud,
*Néron Models* (1990), §9.3 and §9.4, Proposition 4). The Picard functor commutes with base
change, so the generic fibre of `Pic⁰_{𝒳/O}` is `Pic⁰_{X/k}`, which is `C` with its group law by
the universal property. See also
J. S. Milne, *Jacobian varieties*, in *Arithmetic Geometry* (Cornell–Silverman eds., 1986),
Theorem 8.1 and the discussion following it on smooth families.

Searched Mathlib, TauCeti and openai/math: openai/math constructs `Pic⁰` over fields only
(`FunctionFieldBSD.PicardSchemes`). `SmoothProjCurve.GoodModel.exists_relativeJacobian`
(`Standard/RelativeJacobian.lean`) gives a relative Jacobian when `X` has a `k`-point;
without one, `𝒳` has a section only after an étale extension of `O`.
Proof: from `SmoothProjCurve.GoodModel.hasGoodReduction_of_forall_isAlbanese`, applied to the
dual `J` of `C`, and `hasGoodReduction_of_isDual`. -/
theorem hasGoodReduction_of_representsZero {O : ValuationSubring k} [IsDiscreteValuationRing O]
    [PerfectField (IsLocalRing.ResidueField O)]
    {X : SmoothProjCurve k} (𝒳 : X.GoodModel O) {C : AGp (Sp k)} (hC : C.AbVar)
    (hpic : ∀ (L : Type) [Field L] [Algebra k L] (x : star L ⟶ X.sftBaseChange L),
      ∃ P, RepresentsZero (X.sftBaseChange L) x (C.baseChange (Sp.map (algebraMap k L))) P) :
    (ofTC (asTC hC)).HasGoodReduction O := by
  obtain ⟨J, Q, q⟩ := DualTheory.exists_dual hC
  have hi : IsAbPart (𝟙 C) := by
    refine ⟨hC, ?_, ?_⟩ <;> rw [AGp.id_alg, SFT.id_hom] <;> infer_instance
  -- Over every extension with a point, the dual `J` of `C` is an Albanese variety of `X`.
  have key (L : Type) [Field L] [Algebra k L] (x₀ : X.Point L) :
      ∃ a : X.baseChange L ⟶ ((asTC q.right).baseChange L).toOver,
        AbelianVariety.IsAlbanese x₀ a := by
    let u := Sp.map (algebraMap k L)
    obtain ⟨g⟩ := exists_cart_baseChange q.right L
    obtain ⟨P, r⟩ := hpic L ⟨x₀.left, Over.w x₀⟩
    obtain ⟨b, hb, hu⟩ :=
      pointed_albanese r (hi.base (C.cart u) (C.cart u)) (q.base (C.cart u) g)
    exact ⟨_, isAlbanese_of_pointed x₀ _ b hb hu⟩
  -- So `J` has good reduction, and so has `C`, the dual of `J`.
  exact hasGoodReduction_of_isDual (DualTheory.swap q)
    (𝒳.hasGoodReduction_of_forall_isAlbanese key)

/-- The descended `Pic⁰` of a smooth projective curve is an abelian variety that represents the
based families of fibrewise algebraically trivial line bundles over every extension with a
point. -/
theorem exists_picZero_abVar (X : SmoothProjCurve k) :
    ∃ (C : AGp (Sp k)) (_ : C.AbVar), ∀ (L : Type) [Field L] [Algebra k L]
      (x : star L ⟶ X.sftBaseChange L),
        ∃ P, RepresentsZero (X.sftBaseChange L) x (C.baseChange (Sp.map (algebraMap k L))) P := by
  have : IsIntegral X.toOver.left :=
    GeometricallyIntegral.isIntegral_of_subsingleton X.toOver.hom
  obtain ⟨K', _, _, hfin, ⟨η⟩⟩ := exists_finite_point X
  let u := Sp.map (algebraMap k K')
  have : IsFinite u := (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr hfin)
  have : IsProjective (X.sftBaseChange K').π :=
    X.isProjective_sftBaseChange K' (X.sftPointOfSpec K' η)
  have : Smooth X.toSFT.π := X.smooth
  obtain ⟨E, _, hEc, hE⟩ := exists_picZero_form u (X.toSFT.cart _) (X.sftPointOfSpec K' η)
  have hrep (L : Type) [Field L] [Algebra k L] (x : star L ⟶ X.sftBaseChange L) :
      ∃ P, RepresentsZero (X.sftBaseChange L) x (E.baseChange (Sp.map (algebraMap k L))) P := by
    have := X.isProjective_sftBaseChange L x
    exact hE _ (X.toSFT.cart _) (E.cart _) x
  have : SmoothOfRelativeDimension 1 (X.sftBaseChange K').π :=
    Scheme.Hom.smoothOfRelativeDimension_iff_rdim.mpr ⟨inferInstance, X.rdim_sftBaseChange K'⟩
  obtain ⟨P, r⟩ := hrep K' (X.sftPointOfSpec K' η)
  have hg : E.Good := (E.cart u).desc_good ⟨smooth_of_representsZero r,
    MorphismProperty.of_isPullback (P := @GeometricallyConnected) (E.cart u).alg.pb hEc⟩
  exact ⟨E, { toGood := hg, projective := proper_projective E }, hrep⟩

end SectionConjecture.JacobianExistence
