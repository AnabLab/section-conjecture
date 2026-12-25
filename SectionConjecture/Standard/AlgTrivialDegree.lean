import SectionConjecture.Standard.EulerConstancy
import OAI.AlgebraicGeometry.FunctionFieldBSD.IntersectionTheory.Base
import OAI.AlgebraicGeometry.FunctionFieldBSD.IntersectionTheory.Basic
import OAI.AlgebraicGeometry.FunctionFieldBSD.PicardSchemes.Neutral
import OAI.NumberTheory.Transcendence.Geo.Proj.LineBC
import OAI.NumberTheory.Transcendence.Geo.Proj.TwistQC
import OAI.NumberTheory.Transcendence.Geo.Smooth.Dimension
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension

/-!
# Algebraically trivial line bundles on a proper curve have degree zero (#2306)

The Euler characteristic of a line bundle is constant in a flat proper family of schemes of
dimension at most one over a Noetherian domain (`exists_lineEuler_fibre_eq`: D. Mumford,
*Abelian varieties*, §5, Corollary (b)). So for a proper scheme `X` of dimension at most one over a
field `k` and a line bundle on `X × T`, the degrees of its restrictions to the fibres over the
points of `T` do not change under specialization, and are constant if `T` is connected
(`fibreDegree_eq`). In particular a line bundle on `X` that is algebraically trivial
(openai/math's `PicCore.AlgTrivial`) has degree `0` (`AlgTrivial.degree_eq_zero`). No smoothness or
irreducibility is assumed; openai/math has this for smooth curves
(`PicCore.RepresentsZero.range_iff_degree`).
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry OAI.NumberTheory.Transcendence
open OAI.AlgebraicGeometry.FunctionFieldBSD Topology

namespace SectionConjecture.AlgTrivialDegree

/-- The dimension of a scheme locally of finite type over a field does not change under extension
of the field. -/
theorem krullDim_eq_of_isPullback {k K : Type} [Field k] [Field K] {σ : k →+* K} {X Z : Scheme.{0}}
    {f : X ⟶ Sp k} [LocallyOfFiniteType f] {q : Z ⟶ X} {r : Z ⟶ Sp K}
    (sq : IsPullback q r f (Sp.map σ)) : Order.krullDim Z = Order.krullDim X := by
  let := σ.toAlgebra
  rw [← Scheme.topologicalKrullDim_eq, ← Scheme.topologicalKrullDim_eq,
    ← TauCeti.AlgebraicGeometry.topologicalKrullDim_pullback_Spec_map_of_field (L := K) f]
  exact sq.isoPullback.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq

open ModSh in
/-- **The Euler characteristic of a line bundle is constant in a flat proper family** of schemes of
dimension at most one over a Noetherian domain (D. Mumford, *Abelian varieties*, §5,
Corollary (b)). -/
theorem exists_lineEuler_fibre_eq {A : Type} [CommRing A] [IsNoetherianRing A] [IsDomain A]
    {Y : Scheme.{0}} (g : Y ⟶ Sp A) [IsProper g] [Flat g]
    (hd : ∀ (k : Type) [Field k] (σ : A →+* k), Order.krullDim ↥(pullback g (Sp.map σ)) ≤ 1)
    (L : Y.Line) :
    ∃ c : ℤ, ∀ (k : Type) [Field k] (σ : A →+* k) (Z : Scheme.{0}) (q : Z ⟶ Y) (r : Z ⟶ Sp k),
      IsPullback q r g (Sp.map σ) → (q.lineMap L).euler r = c := by
  have := g.noetherian_dom
  let M := L.toMod
  have hfp : M.FP := L.vb.fp
  have flat : M.FlatOver g := L.vb.flatOver g
  let := M.scalar g.spSections
  have fin := OAI.NumberTheory.Transcendence.PeriodRelations.Proper.finite_proper g hfp
  have high (j : ℤ) (hj : 1 < j) : Subsingleton (M.H j) := by
    refine FiberDim.vanish (f := g) (fun k _ σ ↦ ?_) hfp flat
    have := (pullback.snd g (Sp.map σ)).noetherian_dom
    exact ModSh.h_vanish _ _ (d := 1) (hd k σ) (by exact_mod_cast hj)
  have low : Cx.FiberDim A (M.ab.single 0).Rsections (-1) 0 := by
    intro k _ σ _
    let := (M.pb (pullback.fst g (Sp.map σ))).scalar (Scheme.Hom.spSections (pullback.snd _ _))
    exact ⟨_, _, _, (M.isBC_unit _).rbc (IsPullback.of_hasPullback g (Sp.map σ)) hfp.qc flat,
      ModSh.h_neg (pullback.snd g (Sp.map σ)) (M.pb (pullback.fst g (Sp.map σ))) (by omega)⟩
  obtain ⟨c, hc⟩ := EulerConstancy.exists_euler_eq fin high low
  refine ⟨c, fun k _ σ Z q r sq ↦ ?_⟩
  have hZ : Order.krullDim Z ≤ 1 := by
    rw [← Scheme.topologicalKrullDim_eq,
      sq.isoPullback.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq,
      Scheme.topologicalKrullDim_eq]
    exact hd k σ
  have : IsProper r := MorphismProperty.of_isPullback sq inferInstance
  have := r.noetherian_dom
  rw [LineBundle.euler, ModSh.euler_dim_one _ _ hZ]
  let := (q.lineMap L).toMod.scalar r.spSections
  exact hc k σ _ _ ((q.map𝒪.isBC_mapLine L).rbc sq hfp.qc flat)

/-- The degree of a line bundle is constant in a flat proper family of schemes of dimension at most
one over a Noetherian domain. -/
theorem exists_degree_fibre_eq {A : Type} [CommRing A] [IsNoetherianRing A] [IsDomain A]
    {Y : Scheme.{0}} (g : Y ⟶ Sp A) [IsProper g] [Flat g]
    (hd : ∀ (k : Type) [Field k] (σ : A →+* k), Order.krullDim ↥(pullback g (Sp.map σ)) ≤ 1)
    (L : Y.Line) :
    ∃ c : ℤ, ∀ (k : Type) [Field k] (σ : A →+* k) (Z : Scheme.{0}) (q : Z ⟶ Y) (r : Z ⟶ Sp k),
      IsPullback q r g (Sp.map σ) → (q.lineMap L).degree r = c := by
  obtain ⟨c, hc⟩ := exists_lineEuler_fibre_eq g hd L
  obtain ⟨d, hd⟩ := exists_lineEuler_fibre_eq g hd 1
  refine ⟨c - d, fun k _ σ Z q r sq ↦ ?_⟩
  rw [LineBundle.degree, hc k σ Z q r sq, ← hd k σ Z q r sq, map_one]

/-- A function on a connected Noetherian sober space that does not change under specialization is
constant: its fibres are finite unions of irreducible components. -/
theorem eq_of_specializes {T α : Type*} [TopologicalSpace T] [TopologicalSpace.NoetherianSpace T]
    [QuasiSober T] [PreconnectedSpace T] (d : T → α) (h : ∀ x y, x ⤳ y → d x = d y)
    (x y : T) : d x = d y := by
  have key (S : Set α) : IsClosed (d ⁻¹' S) := by
    have e : d ⁻¹' S = ⋃₀ {Z ∈ irreducibleComponents T | Z ⊆ d ⁻¹' S} := by
      refine Set.Subset.antisymm (fun z hz ↦ ?_) (Set.sUnion_subset fun Z hZ ↦ hZ.2)
      refine ⟨irreducibleComponent z, ⟨irreducibleComponent_mem_irreducibleComponents z, ?_⟩,
        mem_irreducibleComponent⟩
      obtain ⟨η, hη⟩ := QuasiSober.sober (isIrreducible_irreducibleComponent (x := z))
        isClosed_irreducibleComponent
      intro w hw
      have h₁ := h η w (hη.specializes hw)
      have h₂ := h η z (hη.specializes mem_irreducibleComponent)
      show d w ∈ S
      rw [← h₁, h₂]
      exact hz
    rw [e]
    exact (TopologicalSpace.NoetherianSpace.finite_irreducibleComponents.subset
      fun _ hZ ↦ hZ.1).isClosed_sUnion fun Z hZ ↦ isClosed_of_mem_irreducibleComponents Z hZ.1
  have hclopen : IsClopen (d ⁻¹' {d x}) := ⟨key _, by
    rw [← isClosed_compl_iff, ← Set.preimage_compl]
    exact key _⟩
  have := hclopen.eq_univ ⟨x, rfl⟩
  exact (this ▸ Set.mem_univ y : y ∈ d ⁻¹' {d x}).symm

section Family

variable {k : Type} [Field k] {X : Scheme.{0}} (f : X ⟶ Sp k) [IsProper f]
  (hd : Order.krullDim X ≤ 1) {T : Scheme.{0}} (g : T ⟶ Sp k) (L : (pullback f g).Line)

/-- The degree of the restriction of a line bundle on `X × T` to the fibre over a point of `T`. -/
def fibreDegree (t : T) : ℤ :=
  ((pullback.fst (pullback.snd f g) (T.fromSpecResidueField t)).lineMap L).degree
    (k := T.residueField t) (pullback.snd (pullback.snd f g) (T.fromSpecResidueField t))

/-- The degree of the restriction of `L` along a point `a : Spec K → T` is the degree over the
image point. -/
theorem degree_eq_fibreDegree {K : Type} [Field K] (a : Sp K ⟶ T) {t : T}
    (ha : a (IsLocalRing.closedPoint K) = t) {Z : Scheme.{0}} {q : Z ⟶ pullback f g}
    {r : Z ⟶ Sp K} (sq : IsPullback q r (pullback.snd f g) a) :
    (q.lineMap L).degree r = fibreDegree f g L t := by
  subst ha
  let t := a (IsLocalRing.closedPoint K)
  let φ : T.residueField t →+* K := (T.descResidueField (Scheme.stalkClosedPointTo a)).hom
  have hφ : Sp.map φ ≫ T.fromSpecResidueField t = a :=
    Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField ..
  let p := pullback.fst (pullback.snd f g) (T.fromSpecResidueField t)
  let r₀ : pullback (pullback.snd f g) (T.fromSpecResidueField t) ⟶ Sp (T.residueField t) :=
    pullback.snd _ _
  have sq₀ : IsPullback p r₀ (pullback.snd f g) (T.fromSpecResidueField t) :=
    IsPullback.of_hasPullback ..
  have : IsProper r₀ := MorphismProperty.of_isPullback sq₀ inferInstance
  have := r₀.noetherian_dom
  let u := sq₀.lift q (r ≫ Sp.map φ) (by rw [Category.assoc, hφ]; exact sq.w)
  have hu : u ≫ p = q := sq₀.lift_fst ..
  have squ : IsPullback u r r₀ (Sp.map φ) :=
    IsPullback.of_right (by rw [hu, hφ]; exact sq) (sq₀.lift_snd ..) sq₀
  have e : q.lineMap L = u.lineMap (p.lineMap L) := by
    rw [← hu, Scheme.Hom.comp_lineMap]
    rfl
  rw [e]
  exact LineBundle.degree_baseChange squ _

include hd in
/-- The degree on the fibres does not change under specialization. -/
theorem fibreDegree_eq_of_specializes [IsLocallyNoetherian T] {x y : T} (h : x ⤳ y) :
    fibreDegree f g L x = fibreDegree f g L y := by
  let S := T.presheaf.stalk y
  obtain ⟨P, hP⟩ : ∃ P, T.fromSpecStalk y P = x := by
    have : x ∈ Set.range (T.fromSpecStalk y) := by
      rw [Scheme.range_fromSpecStalk]
      exact h
    exact this
  let P' : PrimeSpectrum S := P
  let A := S ⧸ P'.asIdeal
  have : IsLocalRing A := .of_surjective' _ Ideal.Quotient.mk_surjective
  have : IsNoetherianRing A := inferInstance
  let j : Sp A ⟶ T := Sp.map (Ideal.Quotient.mk P'.asIdeal) ≫ T.fromSpecStalk y
  let G : pullback (pullback.snd f g) j ⟶ Sp A := pullback.snd _ _
  have : Flat f := inferInstance
  have hdim (K : Type) [Field K] (σ : A →+* K) :
      Order.krullDim ↥(pullback G (Sp.map σ)) ≤ 1 := by
    obtain ⟨τ, hτ⟩ : ∃ τ : k →+* K, Sp.map τ = Sp.map σ ≫ j ≫ g :=
      ⟨(Spec.preimage (Sp.map σ ≫ j ≫ g)).hom, Spec.map_preimage _⟩
    have sq := ((IsPullback.of_hasPullback G (Sp.map σ)).paste_horiz
      (IsPullback.of_hasPullback (pullback.snd f g) j)).paste_horiz (IsPullback.of_hasPullback f g)
    rw [Category.assoc (Sp.map σ), ← hτ] at sq
    exact (krullDim_eq_of_isPullback sq).trans_le hd
  obtain ⟨c, hc⟩ := exists_degree_fibre_eq G hdim ((pullback.fst (pullback.snd f g) j).lineMap L)
  have key (K : Type) [Field K] (σ : A →+* K) {t : T}
      (ht : (Sp.map σ ≫ j) (IsLocalRing.closedPoint K) = t) : fibreDegree f g L t = c := by
    have sq := IsPullback.of_hasPullback G (Sp.map σ)
    rw [← degree_eq_fibreDegree f g L (Sp.map σ ≫ j) ht
      (sq.paste_horiz (IsPullback.of_hasPullback (pullback.snd f g) j)),
      ← hc K σ _ _ _ sq, Scheme.Hom.comp_lineMap]
    rfl
  rw [key (FractionRing A) (algebraMap A _) (t := x), key (IsLocalRing.ResidueField A)
    (IsLocalRing.residue A) (t := y)]
  · refine Eq.trans ?_ (Scheme.fromSpecStalk_closedPoint (X := T) (x := y))
    refine congrArg (T.fromSpecStalk y) (PrimeSpectrum.ext ?_)
    change ((IsLocalRing.maximalIdeal _).comap (IsLocalRing.residue A)).comap
      (Ideal.Quotient.mk P'.asIdeal) = IsLocalRing.maximalIdeal S
    have : IsLocalHom (Ideal.Quotient.mk P'.asIdeal) :=
      .of_surjective _ Ideal.Quotient.mk_surjective
    rw [IsLocalRing.maximalIdeal_comap, IsLocalRing.maximalIdeal_comap]
  · refine Eq.trans ?_ hP
    refine congrArg (T.fromSpecStalk y) (PrimeSpectrum.ext ?_)
    change ((IsLocalRing.maximalIdeal _).comap (algebraMap A (FractionRing A))).comap
      (Ideal.Quotient.mk P'.asIdeal) = P'.asIdeal
    rw [IsLocalRing.maximalIdeal_eq_bot, Ideal.comap_bot_of_injective _
      (IsFractionRing.injective A (FractionRing A)), ← RingHom.ker_eq_comap_bot, Ideal.mk_ker]

include hd in
/-- **The degree of a line bundle on the fibres of `X × T → T` is constant** if `T` is connected and
of finite type over the field `k`, and `X` is proper of dimension at most one. -/
theorem fibreDegree_eq [LocallyOfFiniteType g] [QuasiCompact g] [PreconnectedSpace T] (x y : T) :
    fibreDegree f g L x = fibreDegree f g L y := by
  have := g.noetherian_dom
  exact eq_of_specializes _ (fun _ _ h ↦ fibreDegree_eq_of_specializes f hd g L h) x y

end Family

open PicCore in
/-- **An algebraically trivial line bundle on a proper scheme of dimension at most one has
degree `0`.** -/
theorem _root_.OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore.AlgTrivial.degree_eq_zero
    {k : Type} [Field k] {X : SchFT k} [IsProper X.π] (hd : Order.krullDim X.X ≤ 1) {p : X.X.Pic}
    (hp : AlgTrivial X p) : p.degree X.π = 0 := by
  obtain ⟨T, _, F, s, t, rfl, ht⟩ := hp
  obtain ⟨L, rfl⟩ := Scheme.pic_surjective _ F
  have key (a : star k ⟶ T) : ((slice X a).hom.picMap (Scheme.pic _ L)).degree X.π =
      fibreDegree X.π T.π L (a.hom (IsLocalRing.closedPoint k)) := by
    rw [Scheme.Hom.picMap_pic, Scheme.Pic.degree_pic]
    refine degree_eq_fibreDegree X.π T.π L a.hom rfl ?_
    let i : X.X ⟶ pullback X.π T.π := (slice X a).hom
    have h₁ : i ≫ pullback.fst X.π T.π = 𝟙 _ :=
      congrArg SFT.Hom.hom (SFT.pair_fst (𝟙 X) (X.toBase ≫ a))
    have h₂ : i ≫ pullback.snd X.π T.π = X.π ≫ a.hom :=
      congrArg SFT.Hom.hom (SFT.pair_snd (𝟙 X) (X.toBase ≫ a))
    refine IsPullback.of_right (h₁₂ := pullback.fst X.π T.π) (v₁₃ := X.π) (h₂₂ := T.π) ?_ h₂
      (IsPullback.of_hasPullback X.π T.π)
    rw [h₁, a.over]
    exact IsPullback.of_id_fst
  rw [key s, fibreDegree_eq X.π hd T.π L _ (t.hom (IsLocalRing.closedPoint k)), ← key t, ht,
    ← Scheme.pic_one, Scheme.Pic.degree_pic, LineBundle.degree_one]

end SectionConjecture.AlgTrivialDegree
