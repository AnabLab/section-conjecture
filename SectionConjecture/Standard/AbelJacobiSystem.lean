import SectionConjecture.Foundations.AbelJacobiSystem
import SectionConjecture.Standard.AlbaneseBridge
import SectionConjecture.Standard.AlbaneseChange
import SectionConjecture.Standard.AlbaneseModel
import SectionConjecture.Standard.PicardChange

/-!
# Existence of a coherent system of Abel–Jacobi maps

Descend Pic⁰ once over the ground field. Its identity section determines a class
of line bundles modulo twists from the parameter scheme. Over each field with
a point, choose the representative rigidified at that point. Passing to the
dual of the abelian part gives a pointed Albanese map. The class controls both
changes of base point and arbitrary changes of coefficient field.
-/

noncomputable section

namespace SectionConjecture.SmoothProjCurve

open AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence

/-- The projection between two scalar extensions is Cartesian over the map of
coefficient fields. Its composite with the projection to the original curve
is the projection from the larger extension. -/
theorem exists_cart_proj {k L K : Type} [Field k] [Field L] [Field K]
    (X : SmoothProjCurve k) [Algebra k L] [Algebra k K] (i : L →ₐ[k] K) :
    Sp.map i.toRingHom ≫ Sp.map (algebraMap k L) = Sp.map (algebraMap k K) ∧
    ∃ c : SFT.Cart (Sp.map i.toRingHom) (X.sftBaseChange K) (X.sftBaseChange L),
      c.hom = baseChangeProj X.toOver i ∧
      c.hom ≫ (X.toSFT.cart (Sp.map (algebraMap k L))).hom =
        (X.toSFT.cart (Sp.map (algebraMap k K))).hom := by
  let j := Sp.map (algebraMap k L)
  let j' := Sp.map (algebraMap k K)
  let ι := Sp.map i.toRingHom
  have hji : ι ≫ j = j' := by
    change Spec.map (CommRingCat.ofHom i.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap k L)) = Spec.map (CommRingCat.ofHom (algebraMap k K))
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    exact i.comp_algebraMap
  let a := X.toSFT.cart j
  let b := X.toSFT.cart j'
  let f := baseChangeProj X.toOver i
  have hf₁ : f ≫ a.hom = b.hom := by
    change f ≫ pullback.fst X.toOver.hom (Spec.map (CommRingCat.ofHom (algebraMap k L))) =
      pullback.fst X.toOver.hom (Spec.map (CommRingCat.ofHom (algebraMap k K)))
    simp only [f, baseChangeProj, pullback.map, pullback.lift_fst, Category.comp_id]
  have hf₂ : f ≫ (X.sftBaseChange L).π = (X.sftBaseChange K).π ≫ ι := by
    change f ≫ pullback.snd X.toOver.hom (Spec.map (CommRingCat.ofHom (algebraMap k L))) =
      pullback.snd X.toOver.hom (Spec.map (CommRingCat.ofHom (algebraMap k K))) ≫
        Spec.map (CommRingCat.ofHom i.toRingHom)
    simp only [f, baseChangeProj, pullback.map, pullback.lift_snd]
  have hpb : IsPullback (f ≫ a.hom) (X.sftBaseChange K).π X.toSFT.π (ι ≫ j) := by
    rw [hf₁, hji]
    exact b.pb
  exact ⟨hji, ⟨f, hpb.of_right hf₂ a.pb⟩, rfl, hf₁⟩

end SectionConjecture.SmoothProjCurve

namespace SectionConjecture.JacobianExistence

open CategoryTheory Limits AlgebraicGeometry OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.AGp
open OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods
open OAI.AlgebraicGeometry.FunctionFieldBSD OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore
open TauCeti.AlgebraicGeometry
open LogBound.Vertical (model)
open scoped CategoryTheory.MonObj

variable {k K L : Type} [Field k] [Field K] [Field L]
  {X : SchFT k} {Y : SchFT L} {v : Sp K ⟶ Sp k} {j : Sp L ⟶ Sp k}
  {E C J : AGp (Sp k)} {G : AGp (Sp L)}

/-- The pointed map classifies the restriction of the rigidified family
to the abelian part of the descended Picard scheme. -/
private def ClassifiesFamily (eE : ∀ T : Over (Sp k), Sec E T.hom ≃+ Desc X v T)
    (i : C ⟶ E) (Q : Bi C J) (d : SFT.Cart j Y X) (w : Cart j G J)
    (x : star L ⟶ Y) (b : Y ⟶ G.alg) : Prop :=
  ∃ P : Lines Y (PicCore.over (E.baseChange j).alg), Based Y x P ∧
    cls d v (PicCore.over (E.baseChange j).alg) P =
      (eE (down j (PicCore.over (E.baseChange j).alg))
        (Sec.cart (E.cart j) rfl (Sec.identity (E.baseChange j)))).val ∧
    x ≫ b = G.zeroHom ∧
    specializeLine (C.baseChange j).alg (toOver b) (Q.base (C.cart j) w) =
      (pullbackSymmetry (C.baseChange j).alg.π Y.π).hom.picMap
        (specializeLine Y (toOver ((C.cart j).liftMap (E.cart j) i).alg) P)

variable {eE : ∀ T : Over (Sp k), Sec E T.hom ≃+ Desc X v T} {i : C ⟶ E}
  {Q : Bi C J} {d : SFT.Cart j Y X} {w : Cart j G J}
  {x : star L ⟶ Y} {b : Y ⟶ G.alg}

private theorem ClassifiesFamily.translate [IsProjective Y.π] [GeometricallyConnected Y.π]
    [Smooth Y.π] (q : IsDual C J Q) (h : ClassifiesFamily eE i Q d w x b)
    {y : star L ⟶ Y} {b' : Y ⟶ G.alg} (h' : ClassifiesFamily eE i Q d w y b') :
    letI : GrpObj (PicCore.over G.alg) := G.overGrp
    toOver b' = toOver b / toOver (Y.toBase ≫ y ≫ b) := by
  obtain ⟨P, -, hP, -, hb⟩ := h
  obtain ⟨P', hPy, hP', hy, hb'⟩ := h'
  have : ConnectedSpace Y.X := GeometricallyConnected.connectedSpace_of_subsingleton Y.π
  refine pointed_map_translate (q.base (C.cart j) w) y hb hb' hy ?_
  apply eq_normalize_of_cls_eq (i := v) d (hPy.specialize _)
  rw [cls_nat, cls_nat, hP, hP']

private theorem ClassifiesFamily.base_change [Smooth X.π] [GeometricallyConnected X.π]
    {L' : Type} [Field L'] {g : Sp L' ⟶ Sp L} {j' : Sp L' ⟶ Sp k}
    {Y' : SchFT L'} [IsProjective Y'.π] {G' : AGp (Sp L')} {w' : Cart j' G' J}
    {d' : SFT.Cart j' Y' X} {x' : star L' ⟶ Y'} {b' : Y' ⟶ G'.alg}
    (hE : ∀ {T U : Over (Sp k)} (f : T ⟶ U) (s : Sec E U.hom),
      Tw.pull X (prod.map f (𝟙 _)) (eE U s).val =
        (eE T (Sec.pull f.left (Over.w f) s)).val)
    (q : IsDual C J Q) (h : ClassifiesFamily eE i Q d w x b)
    (h' : ClassifiesFamily eE i Q d' w' x' b') (hgj : g ≫ j = j')
    (c : SFT.Cart g Y' Y) (hc : c.hom ≫ d.hom = d'.hom)
    (hx : x'.hom ≫ c.hom = g ≫ x.hom) :
    c.hom ≫ b.hom ≫ w.alg.hom = b'.hom ≫ w'.alg.hom := by
  obtain ⟨P, hp, hP, -, hb⟩ := h
  obtain ⟨P', hp', hP', -, hb'⟩ := h'
  refine pointed_albanese_base_change hgj c i q w w' P P' ?_ b b' hb hb'
  exact based_family_baseChange hgj d d' c hc v eE hE (E.cart j) (E.cart j')
    (cartFactorTower hgj _ _) (cartFactorTower_hom_comp hgj _ _) hx hp hp' hP hP'

private theorem exists_classifying_map (Z : SmoothProjCurve k) [IsIntegral Z.toOver.left]
    [IsIntegralHom v] (e : ∀ T : Over (Sp k), Sec E T.hom ≃+ Desc Z.toSFT v T)
    (he : ∀ {T U : Over (Sp k)} (f : T ⟶ U) (s : Sec E U.hom),
      Tw.pull Z.toSFT (prod.map f (𝟙 _)) (e U s).val =
        (e T (Sec.pull f.left (Over.w f) s)).val)
    (hi : IsAbPart i) (q : IsDual C J Q) (L : Type) [Field L] [Algebra k L]
    (a : Cart (Sp.map (algebraMap k L)) (model (ofTC ((asTC q.right).baseChange L))) J)
    (y : Z.Point L) :
    ∃ b : Z.sftBaseChange L ⟶ (model (ofTC ((asTC q.right).baseChange L))).alg,
      ClassifiesFamily e i Q (Z.toSFT.cart _) a ⟨y.left, Over.w y⟩ b ∧
        AbelianVariety.IsAlbanese y
          (Over.homMk b.hom b.over : Z.baseChange L ⟶ ((asTC q.right).baseChange L).toOver) := by
  let u := Sp.map (algebraMap k L)
  let x₀ : star L ⟶ Z.sftBaseChange L := ⟨y.left, Over.w y⟩
  have : Smooth Z.toSFT.π := Z.smooth
  have := Z.isProjective_sftBaseChange L x₀
  obtain ⟨P, r, hP⟩ := exists_based_family e he (Z.toSFT.cart u) (E.cart u) x₀
  obtain ⟨b, hb, hbQ, hu⟩ :=
    pointed_albanese_with_family r (hi.base (C.cart u) (E.cart u)) (q.base (C.cart u) a)
  exact ⟨b, ⟨P, r.based, hP, hb, hbQ⟩, isAlbanese_of_pointed y _ b hb hu⟩

private theorem assemble_system (Z : SmoothProjCurve k) [IsIntegral Z.toOver.left]
    [IsIntegralHom v] (e : ∀ T : Over (Sp k), Sec E T.hom ≃+ Desc Z.toSFT v T)
    (he : ∀ {T U : Over (Sp k)} (f : T ⟶ U) (s : Sec E U.hom),
      Tw.pull Z.toSFT (prod.map f (𝟙 _)) (e U s).val =
        (e T (Sec.pull f.left (Over.w f) s)).val)
    (hi : IsAbPart i) (q : IsDual C J Q) : Nonempty Z.AbelJacobiSystem := by
  have : Smooth Z.toSFT.π := Z.smooth
  let a (L : Type) [Field L] [Algebra k L] := (exists_cart_baseChange_proj q.right L).choose
  let key (L : Type) [Field L] [Algebra k L] (y : Z.Point L) :=
    exists_classifying_map Z e he hi q L (a L) y
  let b (L : Type) [Field L] [Algebra k L] (y : Z.Point L) := (key L y).choose
  let data : JacobianData k Z := {
    J := asTC q.right
    abelJacobi := fun L _ _ y ↦ Over.homMk (b L y).hom (b L y).over
    isAlbanese := fun L _ _ y ↦ (key L y).choose_spec.2 }
  refine ⟨⟨data, ?_, ?_⟩⟩
  · intro L _ _ y z
    have := Z.isProjective_sftBaseChange L ⟨y.left, Over.w y⟩
    exact translate_of_model _ z (b L y) (b L z)
      (ClassifiesFamily.translate q (key L y).choose_spec.1 (key L z).choose_spec.1)
  · intro L L' _ _ _ _ f y y' hy
    have := Z.isProjective_sftBaseChange L' ⟨y'.left, Over.w y'⟩
    obtain ⟨hf, c, hc, hc'⟩ := Z.exists_cart_proj f
    have h := ClassifiesFamily.base_change he q (key L y).choose_spec.1
      (key L' y').choose_spec.1 hf c hc' (by rw [hc]; exact hy)
    rw [hc, (exists_cart_baseChange_proj q.right L).choose_spec,
      (exists_cart_baseChange_proj q.right L').choose_spec] at h
    exact h

end SectionConjecture.JacobianExistence

namespace SectionConjecture.SmoothProjCurve

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods
open OAI.NumberTheory.Transcendence.AGp
open OAI.AlgebraicGeometry.FunctionFieldBSD OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore
open JacobianExistence

variable {K : Type} [Field K]

/-- Every smooth projective geometrically integral curve has a Jacobian whose
pointed Albanese maps translate under a change of base point and commute with
extension of scalars. See Milne, *Jacobian Varieties*, Thm. 1.1, §2 and Prop. 6.1. -/
theorem exists_abelJacobiSystem (X : SmoothProjCurve K) : Nonempty X.AbelJacobiSystem := by
  have : IsIntegral X.toOver.left :=
    GeometricallyIntegral.isIntegral_of_subsingleton X.toOver.hom
  obtain ⟨K', _, _, hfin, ⟨η⟩⟩ := exists_finite_point X
  have : IsFinite (Sp.map (algebraMap K K')) :=
    (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr hfin)
  have : IsProjective (X.sftBaseChange K').π :=
    X.isProjective_sftBaseChange K' (X.sftPointOfSpec K' η)
  have : Smooth X.toSFT.π := X.smooth
  obtain ⟨E, _, _, e, he⟩ := exists_picZero_descent (Sp.map (algebraMap K K'))
    (X.toSFT.cart _) (X.sftPointOfSpec K' η)
  obtain ⟨C, i, hi⟩ := exists_abPart E
  obtain ⟨J, Q, q⟩ := DualTheory.exists_dual hi.ab
  exact assemble_system X e he hi q

end SectionConjecture.SmoothProjCurve

namespace SectionConjecture.JacobianGenus

open AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.AGp
open OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods
open OAI.AlgebraicGeometry.FunctionFieldBSD OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore
open TauCeti.AlgebraicGeometry JacobianExistence SmoothProjCurve

variable {K : Type} [Field K]

/-- The Jacobian built by `exists_abelJacobiSystem` has the dimension of `H¹(X_{K'}, 𝒪)`, for a
finite extension `K'` of `K` over which `X` has a point `y`: it is the dual of the abelian part
of the descended `Pic⁰`, whose Lie algebra is `H¹(X_{K'}, 𝒪)` (`PicCore.Tangent`). Over `K'` it
is Albanese for `(X_{K'}, y)`. -/
theorem exists_albanese_krullDim_eq [CharZero K] (X : SmoothProjCurve K) :
    ∃ (K' : Type) (_ : Field K') (_ : Algebra K K') (y : X.Point K') (J₀ : AbelianVariety K)
      (a : X.baseChange K' ⟶ (J₀.baseChange K').toOver), AbelianVariety.IsAlbanese y a ∧
      topologicalKrullDim J₀.toOver.left =
        ((X.sftBaseChange K').X.𝒪.self.h (X.sftBaseChange K').π 1 : ℕ) := by
  have : IsIntegral X.toOver.left :=
    GeometricallyIntegral.isIntegral_of_subsingleton X.toOver.hom
  obtain ⟨K', _, _, hfin, ⟨η⟩⟩ := exists_finite_point X
  have : CharZero K' := charZero_of_injective_algebraMap (algebraMap K K').injective
  have : IsFinite (Sp.map (algebraMap K K')) :=
    (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr hfin)
  have : IsProjective (X.sftBaseChange K').π :=
    X.isProjective_sftBaseChange K' (X.sftPointOfSpec K' η)
  have : Smooth X.toSFT.π := X.smooth
  obtain ⟨E, hEp, hEc, e, he⟩ := exists_picZero_descent (Sp.map (algebraMap K K'))
    (X.toSFT.cart _) (X.sftPointOfSpec K' η)
  obtain ⟨C, i, hi⟩ := exists_abPart E
  obtain ⟨J, Q, q⟩ := DualTheory.exists_dual hi.ab
  let x₀ := X.sftPointOfSpec K' η
  let y : X.Point K' := Over.homMk x₀.hom x₀.over
  obtain ⟨a, -⟩ := exists_cart_baseChange_proj q.right K'
  obtain ⟨b, -, hb⟩ := exists_classifying_map X e he hi q K' a y
  refine ⟨K', inferInstance, inferInstance, y, asTC q.right, _, hb, ?_⟩
  let u := Sp.map (algebraMap K K')
  obtain ⟨P, r, -⟩ := exists_based_family e he (X.toSFT.cart u) (E.cart u) x₀
  have hE : E.Good := ⟨E.cartier, hEc⟩
  have hE' : (E.baseChange u).Good := ⟨(E.baseChange u).cartier,
    MorphismProperty.of_isPullback (P := @GeometricallyConnected) (E.cart u).alg.pb hEc⟩
  have h₁ : ((E.baseChange u).dim : WithBot ℕ∞) =
      ((X.sftBaseChange K').X.𝒪.self.h (X.sftBaseChange K').π 1 : ℕ) := by
    exact_mod_cast PicCore.Tangent.h r
  have h₂ : topologicalKrullDim (E.baseChange u).alg.X = topologicalKrullDim E.alg.X := by
    rw [IsHomeomorph.topologicalKrullDim_eq _
      ((E.cart u).alg.pb.isoPullback.hom.homeomorph.isHomeomorph)]
    exact topologicalKrullDim_pullback_Spec_map_of_field E.alg.π
  have h₃ : topologicalKrullDim C.alg.X = topologicalKrullDim E.alg.X := by
    have := hi.closed
    exact IsHomeomorph.topologicalKrullDim_eq _
      (isHomeomorph_iff_isEmbedding_surjective.mpr
        ⟨i.alg.hom.isClosedEmbedding.isEmbedding, hi.surj.surj⟩)
  have h₄ : J.dim = C.dim := DualTheory.dim q
  change topologicalKrullDim J.alg.X = _
  rw [q.right.toGood.topologicalKrullDim, h₄, ← hi.ab.toGood.topologicalKrullDim, h₃, ← h₂,
    hE'.topologicalKrullDim, h₁]

end SectionConjecture.JacobianGenus
