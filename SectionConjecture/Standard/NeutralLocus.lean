import SectionConjecture.Standard.GenericFibreDimension
import SectionConjecture.Standard.PicZeroTranslates
import SectionConjecture.Standard.ReducedCurveH1
import OAI.AlgebraicGeometry.FunctionFieldBSD.IntersectionTheory.Cut
import OAI.AlgebraicGeometry.FunctionFieldBSD.IntersectionTheory.Section
import OAI.AlgebraicGeometry.FunctionFieldBSD.PicardSchemes.Degree
import OAI.AlgebraicGeometry.FormalGeometry.Completion.NoetherianComponents

/-!
# Algebraic triviality in families of line bundles on a curve (#2343)

Tools for `RelPic.exists_neutralAt_locus` (`RelativePicChart.lean`): the points of a parameter
scheme where a family of line bundles `𝒪(D − D₀)` is algebraically trivial form an open set.

* `algTrivial_specialize_of_mem_connectedComponent`: over an algebraically closed field `k`, let `L`
  be a line bundle on `X ×_k Y`. If algebraic triviality descends along extensions of `k`
  for the line bundles on `X`, then algebraic triviality of the restriction of `L` to a geometric
  point of `Y` depends only on the connected component of the point.
* `degree_of_isHypersurface`: on the fibres that are integral curves, the degree of `𝒪(D)` for a
  relative effective divisor `D` is the length of the fibre of `D`.
* `algTrivial_of_degree_eq_zero`: a line bundle of degree `0` on a smooth connected proper scheme of
  dimension at most `1` over an algebraically closed field is algebraically trivial.
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry OAI.NumberTheory.Transcendence
open OAI.AlgebraicGeometry.FunctionFieldBSD Topology
open OAI.AlgebraicGeometry.FormalGeometry.Completion.NoetherianComponents.Construction

namespace SectionConjecture.NeutralLocus

open PicCore

/-- The connected components of a scheme of finite type over a field are open. -/
theorem isOpen_connectedComponent {k : Type} [Field k] (Y : SchFT k) (y : Y.X) :
    IsOpen (connectedComponent y) :=
  have := Y.π.noetherian_dom
  (noetherian_connectedComponent_isClopen Y.X y).isOpen

private lemma algTrivial_iff_of_sub {k : Type} [Field k] [IsAlgClosed k] {X : SchFT k}
    {p q : X.X.Pic} (h : AlgTrivial X (p - q)) : AlgTrivial X p ↔ AlgTrivial X q :=
  ⟨fun hp ↦ by simpa using hp.add h.neg, fun hq ↦ by simpa using h.add hq⟩

/-- Let `L` be a family of line bundles on `X`, parametrized by a scheme `Y` of finite type over an
algebraically closed field `k`, and `x`, `x'` geometric points of `Y` in the same connected
component. If `L_x` is algebraically trivial, then so is `L_x'`, provided that a line bundle
on `X` is algebraically trivial as soon as it becomes so over an algebraically closed extension.

Proof: let `y₀` be a rational point of the component `W`. The family `L − L_{y₀}` on `X × W` is `0`
at `y₀`, so it is algebraically trivial at all geometric points of `W`. -/
theorem algTrivial_specialize_of_mem_connectedComponent {k : Type} [Field k] [IsAlgClosed k]
    {X Y : SchFT k}
    (hX : ∀ {K : Type} [Field K] [IsAlgClosed K] (i : Sp K ⟶ Sp k) (p : X.X.Pic),
      AlgTrivial (X.baseChange i) ((X.cart i).hom.picMap p) → AlgTrivial X p)
    (L : Lines X (PicCore.over Y)) {K K' : Type} [Field K] [IsAlgClosed K] [Field K']
    [IsAlgClosed K'] {i : Sp K ⟶ Sp k} {i' : Sp K' ⟶ Sp k} (x : Over.mk i ⟶ PicCore.over Y)
    (x' : Over.mk i' ⟶ PicCore.over Y)
    (h : x'.left (IsLocalRing.closedPoint K') ∈
      connectedComponent (x.left (IsLocalRing.closedPoint K)))
    (hL : AlgTrivial (X.baseChange i) (specializeLine X x L)) :
    AlgTrivial (X.baseChange i') (specializeLine X x' L) := by
  let z : Y.X := x.left (IsLocalRing.closedPoint K)
  let W : Y.X.Opens := ⟨connectedComponent z, isOpen_connectedComponent Y z⟩
  have : IsSFT (W.ι ≫ Y.π) := { }
  let Y' : SchFT k := ⟨W, W.ι ≫ Y.π⟩
  let j : Y' ⟶ Y := ⟨W.ι, rfl⟩
  have hc : ConnectedSpace Y'.X :=
    isConnected_iff_connectedSpace.mp (isConnected_connectedComponent (x := z))
  have : GeometricallyConnected Y'.π := Y'.π.geometricallyConnected_iff_of_algClosed.mpr hc
  obtain ⟨y₀, -⟩ := PicZeroTranslates.exists_star_mem Y' ⊤ ⟨hc.toNonempty.some, trivial⟩
  let F : Lines X (PicCore.over Y') := specializeLine X (toOver j) L
  let N : Lines X (PicCore.over Y') := F - specializeLine X (toOver (Y'.toBase ≫ y₀)) F
  have hN : Neutral X N := by
    refine neutral_of_conn (y := y₀) ?_
    rw [map_sub, atRat_specialize y₀ (Y'.toBase ≫ y₀) F, ← Category.assoc,
      show y₀ ≫ Y'.toBase = 𝟙 _ from SFT.Hom.ext y₀.over, Category.id_comp, sub_self]
  -- the family and the constant family are both algebraically trivial, or both not
  have key {E : Type} [Field E] [IsAlgClosed E] {a : Sp E ⟶ Sp k} (t : Over.mk a ⟶ PicCore.over Y)
      (ht : t.left (IsLocalRing.closedPoint E) ∈ W) :
      AlgTrivial (X.baseChange a) (specializeLine X t L) ↔
        AlgTrivial (X.baseChange a) ((X.cart a).hom.picMap (atRat y₀ F)) := by
    have hr : Set.range t.left ⊆ Set.range W.ι := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨w, rfl⟩
      rwa [Subsingleton.elim (α := PrimeSpectrum E) w (IsLocalRing.closedPoint E)]
    let t' : Over.mk a ⟶ PicCore.over Y' := Over.homMk (IsOpenImmersion.lift W.ι t.left hr) (by
      show _ ≫ W.ι ≫ Y.π = _
      rw [IsOpenImmersion.lift_fac_assoc]
      exact Over.w t)
    have ht' : t' ≫ toOver j = t := by
      ext : 1
      exact IsOpenImmersion.lift_fac W.ι t.left hr
    have hc' : (X.cart a).hom.picMap (atRat y₀ F) =
        specializeLine X t' (specializeLine X (toOver (Y'.toBase ≫ y₀)) F) := by
      rw [specializeLine_specializeLine]
      refine picMap_fiber (.id X) (X.cart a) (Category.comp_id _) (toOver y₀)
        (t' ≫ toOver (Y'.toBase ≫ y₀)) ?_ F
      have ha : a ≫ y₀.hom = t'.left ≫ Y'.π ≫ y₀.hom := by
        rw [← Category.assoc]
        exact congrArg (· ≫ y₀.hom) (Over.w t').symm
      exact ((X.cart a).over_assoc _).trans (congrArg ((X.baseChange a).π ≫ ·) ha)
    have hL' : specializeLine X t L = specializeLine X t' F := by
      rw [specializeLine_specializeLine, ht']
    rw [hc', hL']
    exact algTrivial_iff_of_sub (map_sub (specializeLine X t') F _ ▸ hN a t')
  exact (key x' h).mpr ((hX i _ ((key x mem_connectedComponent).mp hL)).base (X.cart i'))

/-- A line bundle of degree `0` on a smooth connected proper scheme of dimension at most `1` over
an algebraically closed field is algebraically trivial. In dimension `1` this is
openai/math's `PicCore.algTrivial_degree`; in dimension `0` the scheme is a point, and nothing has
to be assumed on the line bundle. -/
theorem algTrivial_of_degree_eq_zero {k : Type} [Field k] [IsAlgClosed k] {X : SchFT k}
    [Smooth X.π] [IsProper X.π] [ConnectedSpace X.X] (hd : Order.krullDim X.X ≤ 1) (p : X.X.Pic)
    (hp : Order.krullDim X.X = 1 → p.degree X.π = 0) : AlgTrivial X p := by
  have := X.π.isIntegral_of_smooth
  by_cases h1 : Order.krullDim X.X = 1
  · obtain ⟨x, -⟩ := PicZeroTranslates.exists_star_mem X ⊤ ⟨genericPoint X.X, trivial⟩
    exact algTrivial_degree h1 x p (hp h1)
  · have h0 : Order.krullDim X.X ≤ 0 := by
      have := lt_of_le_of_ne hd h1
      generalize Order.krullDim X.X = d at this
      cases d with
      | bot => exact bot_le
      | coe d => exact_mod_cast (Order.lt_one_iff.mp (by exact_mod_cast this : d < 1)).le
    have : Unique X.X := by
      refine ⟨⟨genericPoint X.X⟩, fun a ↦ ?_⟩
      have hs := genericPoint_specializes a
      have := Order.krullDim_nonpos_iff_forall_isMin.mp h0
      have h2 : a ≤ genericPoint X.X := hs
      exact (hs.antisymm (this _ h2)).symm.eq
    have := X.X.pic_subsingleton
    rw [Subsingleton.elim p 0]
    exact algTrivial_zero

/-- **The degree of a relative divisor.** Let `P → T` be proper, `i : Z → P` the closed
subscheme cut out by a section `σ` of a line bundle `M`, and `x : Spec K → T` a point whose fibre
`X` is integral of dimension `1`. If `Z → T` is finite, and its fibre at the image of `x` has
length `g`, then the restriction of `M` to `X` has degree `g`. -/
theorem degree_of_isHypersurface {P T Z : Scheme.{0}} (π : P ⟶ T) [IsProper π] {i : Z ⟶ P}
    {M : P.Line} {σ : P.Raw} (hM : M.Reg σ) (hi : i.IsHypersurface σ) [IsFinite (i ≫ π)] {g : ℕ}
    {K : Type} [Field K] (x : Sp K ⟶ T)
    (hg : (RingSh.free ((i ≫ π).fiber (x (IsLocalRing.closedPoint K))).𝒪 Unit).h
      (k := T.residueField (x (IsLocalRing.closedPoint K)))
      ((i ≫ π).fiberToSpecResidueField (x (IsLocalRing.closedPoint K))) 0 = g)
    {X : Scheme.{0}} [IsIntegral X] {q : X ⟶ P} {r : X ⟶ Sp K} (sq : IsPullback q r π x)
    (hd : Order.krullDim X = 1) : (q.lineMap M).degree r = g := by
  have : IsProper r := MorphismProperty.of_isPullback sq inferInstance
  have sqZ := IsPullback.of_hasPullback i q
  let j : pullback i q ⟶ X := pullback.snd i q
  have hj : j.IsHypersurface (q.rawMap σ) := hi.pull sqZ
  have := hj.closed
  have sqK : IsPullback (pullback.fst i q) (j ≫ r) (i ≫ π) x := (sqZ.paste_vert sq)
  have hf : IsFinite (j ≫ r) := MorphismProperty.of_isPullback sqK inferInstance
  have := (j ≫ r).noetherian_dom
  have hdZ : Order.krullDim ↥(pullback i q) ≤ 0 := by
    have hdisc : DiscreteTopology ↥(pullback i q) := by
      have := (j ≫ r).isDiscrete_preimage_singleton (IsLocalRing.closedPoint K)
      have hu : (j ≫ r) ⁻¹' {IsLocalRing.closedPoint K} = Set.univ :=
        Set.eq_univ_of_forall fun _ ↦ Subsingleton.elim (α := PrimeSpectrum K) _ _
      exact isDiscrete_univ_iff.mp (hu ▸ this)
    exact Order.krullDim_nonpos_iff_forall_isMin.mpr fun a b hab ↦
      (show a ⤳ b from hab).eq ▸ le_rfl
  have hreg (a : X) : IsRegular (q.rawMap σ a) := by
    refine (hM.pull q).isRegular (fun h0 ↦ ?_) a
    have hs : Function.Surjective j := fun a ↦ (hj.mem_range_iff a).mpr (by simp [h0])
    have := (j.isClosedEmbedding.toHomeomorphOfSurjective hs).isHomeomorph.topologicalKrullDim_eq
    rw [Scheme.topologicalKrullDim_eq, Scheme.topologicalKrullDim_eq, hd] at this
    rw [this] at hdZ
    exact absurd hdZ (by decide)
  rw [hj.degree_eq_euler (hM.pull q) hreg r hd.le, LineBundle.euler, LineBundle.toMod_one,
    ModSh.euler_dim_zero _ _ hdZ]
  congr 1
  -- the fibre of `Z` at `x` is the base change of the fibre at the image point
  let t := x (IsLocalRing.closedPoint K)
  let φ : T.residueField t →+* K := (T.descResidueField (Scheme.stalkClosedPointTo x)).hom
  have hφ : Sp.map φ ≫ T.fromSpecResidueField t = x :=
    Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField ..
  let r₀ : (i ≫ π).fiber t ⟶ Sp (T.residueField t) := (i ≫ π).fiberToSpecResidueField t
  have sq₀ : IsPullback ((i ≫ π).fiberι t) r₀ (i ≫ π) (T.fromSpecResidueField t) :=
    IsPullback.of_hasPullback ..
  have : IsFinite r₀ := MorphismProperty.of_isPullback sq₀ inferInstance
  have := r₀.noetherian_dom
  let u := sq₀.lift (pullback.fst i q) ((j ≫ r) ≫ Sp.map φ)
    (sqK.w.trans ((congrArg ((j ≫ r) ≫ ·) hφ.symm).trans (Category.assoc _ _ _).symm))
  have squ : IsPullback u (j ≫ r) r₀ (Sp.map φ) :=
    IsPullback.of_right (h₁₂ := (i ≫ π).fiberι t) (h₂₂ := T.fromSpecResidueField t)
      (v₁₃ := i ≫ π) ((sq₀.lift_fst ..).symm ▸ hφ.symm ▸ sqK) (sq₀.lift_snd ..) sq₀
  rw [← hg, Standard.ReducedCurveH1.h_free_unit]
  have := (u.map𝒪.isBC_mapLine 1).h_eq squ (LineBundle.qc _) 0
  rwa [map_one, LineBundle.toMod_one, LineBundle.toMod_one] at this

end SectionConjecture.NeutralLocus
