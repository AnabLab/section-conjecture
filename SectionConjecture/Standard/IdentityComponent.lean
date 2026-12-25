import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.FlatDescent
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import Mathlib.RingTheory.Henselian
import OAI.Algebra.LocalRing.HenselianLifting
import OAI.AlgebraicGeometry.AbelianScheme.CartierDuality.FiniteImages
import OAI.AlgebraicGeometry.Quotients.FiniteDescent.AbelianQuotient

/-!
# The connected–étale sequence of a finite flat group scheme

Draft §4, `splitlocal.tex` l.14–20 and l.22–26: over the henselian ring `O_k`, the finite flat
group scheme `G = 𝒜[p^n]` has the connected–étale sequence `0 → G⁰ → G → G^ét → 0`, and the
finite étale cover `𝒴_n → 𝒳` is the push-out of the division torsor by `G → G^ét`
(`SplitLocal.exists_finiteEtaleCover` in `PartI/SplitNear/EtaleTower.lean`, through
`AV.exists_etaleFactor_pow` in `PartI/SplitNear/EtaleFactor.lean`).

* `Standard.IdentityComponent.exists_grpObj_of_mono`: a subobject of a group object that is
  closed under the group operations is a group object;
* `Standard.IdentityComponent.exists_isClosed_fibre_eq`: over a henselian local ring, a point of
  the closed fibre of a finite scheme has an open and closed neighbourhood that meets the closed
  fibre only in that point;
* `Standard.exists_identityComponent`: the identity component `G⁰` of a finite group scheme over
  a henselian local ring is an open and closed subgroup scheme;
* `Standard.isPullback_one_of_kernel`: the unit section of a quotient `q : A → E` is a base change
  of a subgroup that represents the kernel of `q`;
* `Standard.exists_connected_etale_sequence`: `G → G^ét = G/G⁰`, from openai/math's quotients
  by finite locally free group actions.
-/

open CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory.MonObj

namespace SectionConjecture.Standard

open AlgebraicGeometry

universe u

noncomputable section

namespace IdentityComponent

section SubgroupObject

open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory

variable {C : Type*} [Category C] [CartesianMonoidalCategory C] {G K : C} [GrpObj G]
  (i : K ⟶ G) [Mono i] (h1 : ∃ e : 𝟙_ C ⟶ K, e ≫ i = η[G])
  (h2 : ∃ m : K ⊗ K ⟶ K, m ≫ i = (i ⊗ₘ i) ≫ μ[G]) (h3 : ∃ v : K ⟶ K, v ≫ i = i ≫ ι[G])

include h1 h2 h3 in
/-- The morphisms `T → G` that factor through `i`, if the group operations of `G` restrict to
`K`. -/
def factorSubgroup (T : C) : Subgroup (T ⟶ G) where
  carrier := {a | ∃ h : T ⟶ K, h ≫ i = a}
  one_mem' := by
    obtain ⟨e, he⟩ := h1
    exact ⟨toUnit T ≫ e, by rw [Category.assoc, he, Hom.one_def]⟩
  mul_mem' := by
    rintro _ _ ⟨h, rfl⟩ ⟨h', rfl⟩
    obtain ⟨m, hm⟩ := h2
    exact ⟨lift h h' ≫ m, by rw [Category.assoc, hm, Hom.mul_def, ← Category.assoc, lift_map]⟩
  inv_mem' := by
    rintro _ ⟨h, rfl⟩
    obtain ⟨v, hv⟩ := h3
    exact ⟨h ≫ v, by rw [Category.assoc, hv, Hom.inv_def, Category.assoc]⟩

/-- The presheaf of groups of morphisms that factor through `i`. -/
def factorFunctor : Cᵒᵖ ⥤ GrpCat where
  obj T := GrpCat.of (factorSubgroup i h1 h2 h3 T.unop)
  map {T U} a := GrpCat.ofHom {
    toFun x := ⟨a.unop ≫ x.1, by
      obtain ⟨h, hh⟩ := x.2
      exact ⟨a.unop ≫ h, by rw [Category.assoc, hh]⟩⟩
    map_one' := Subtype.ext (MonObj.comp_one a.unop)
    map_mul' x y := Subtype.ext (MonObj.comp_mul a.unop x.1 y.1) }
  map_id T := by
    ext x
    exact Category.id_comp x.1
  map_comp a b := by
    ext x
    exact Category.assoc b.unop a.unop x.1

/-- `K` represents the morphisms that factor through `i`. -/
def factorRepresentableBy : (factorFunctor i h1 h2 h3 ⋙ forget GrpCat).RepresentableBy K where
  homEquiv :=
    { toFun h := ⟨h ≫ i, h, rfl⟩
      invFun a := a.2.choose
      left_inv h := (cancel_mono i).mp (Exists.choose_spec (p := fun h' => h' ≫ i = h ≫ i) _)
      right_inv a := Subtype.ext a.2.choose_spec }
  homEquiv_comp a x := Subtype.ext (Category.assoc a x i)

include h1 h2 h3 in
/-- A monomorphism `i : K → G` into a group object through which the unit, the multiplication
of `K × K` and the inversion of `K` factor makes `K` a group object and `i` a homomorphism. -/
theorem exists_grpObj_of_mono : ∃ _ : GrpObj K, IsMonHom i := by
  let F := factorFunctor i h1 h2 h3
  let α := factorRepresentableBy i h1 h2 h3
  let g := GrpObj.ofRepresentableBy K F α
  refine ⟨g, ?_⟩
  let incl : F ⟶ yonedaGrpObj G :=
    { app T := GrpCat.ofHom (factorSubgroup i h1 h2 h3 T.unop).subtype
      naturality _ _ _ := rfl }
  let φ : Grp.mk K ⟶ Grp.mk G :=
    yonedaGrpFullyFaithful.preimage ((yonedaGrpObjIsoOfRepresentableBy K F α).hom ≫ incl)
  have hφ : φ.hom.hom = i := by
    change 𝟙 K ≫ i = i
    exact Category.id_comp i
  rw [← hφ]
  infer_instance

end SubgroupObject

section Points

variable {R : Type u} [CommRing R] [IsLocalRing R]

/-- Under a closed map to the spectrum of a local ring, every point specializes to a point over
the closed point. -/
theorem exists_specializes_of_isClosedMap {Y : Scheme.{u}} (g : Y ⟶ Spec (.of R))
    (hg : IsClosedMap g.base) (y : Y) :
    ∃ y', y ⤳ y' ∧ g y' = IsLocalRing.closedPoint R := by
  have hZ : IsClosed (g.base '' closure {y}) := hg _ isClosed_closure
  obtain ⟨y', hy', e⟩ := (IsLocalRing.specializes_closedPoint (g y)).mem_closed hZ
    ⟨y, subset_closure rfl, rfl⟩
  exact ⟨y', specializes_iff_mem_closure.mpr hy', e⟩

/-- If `f` has a section through `x`, then `κ(f x) → κ(x)` is an isomorphism. -/
theorem isIso_residueFieldMap_of_section {X S : Scheme.{u}} (f : X ⟶ S) (σ : S ⟶ X)
    (hσ : σ ≫ f = 𝟙 S) (s : S) : IsIso (f.residueFieldMap (σ s)) := by
  have key : ∀ {g : S ⟶ S}, g = 𝟙 S → Function.Bijective (g.residueFieldMap s).hom := by
    rintro _ rfl
    rw [Scheme.residueFieldMap_id]
    exact Function.bijective_id
  have hc := key hσ
  rw [Scheme.residueFieldMap_comp] at hc
  change Function.Bijective
    (fun y => (σ.residueFieldMap s).hom ((f.residueFieldMap (σ s)).hom y)) at hc
  have hbinj : Function.Injective (σ.residueFieldMap s).hom := RingHom.injective _
  rw [ConcreteCategory.isIso_iff_bijective]
  refine ⟨RingHom.injective _, fun y => ?_⟩
  obtain ⟨x, hx⟩ := hc.2 ((σ.residueFieldMap s).hom y)
  exact ⟨x, hbinj hx⟩

/-- If `κ(f x) → κ(x)` is an isomorphism, then `X ×_S X` has only one point over `(x, x)`. -/
theorem pullback_point_eq {X S : Scheme.{u}} (f : X ⟶ S) (x : X)
    [IsIso (f.residueFieldMap x)] {w w' : ↑(pullback f f)}
    (h1 : pullback.fst f f w = x) (h2 : pullback.snd f f w = x)
    (h1' : pullback.fst f f w' = x) (h2' : pullback.snd f f w' = x) : w = w' := by
  apply Scheme.Pullback.carrierEquiv.injective
  apply Scheme.Pullback.carrierEquiv_eq_iff.mpr
  have e : Scheme.Pullback.Triplet.ofPoint w = Scheme.Pullback.Triplet.ofPoint w' := by
    ext
    · exact h1.trans h1'.symm
    · exact h2.trans h2'.symm
  refine ⟨e, ?_⟩
  -- The tensor product `κ(x) ⊗_{κ(s)} κ(x)` is a field, so its spectrum is a point.
  let T := Scheme.Pullback.Triplet.ofPoint w'
  have hx : T.x = x := h1'
  have : IsIso ((S.residueFieldCongr T.hx).inv ≫ f.residueFieldMap T.x) := by
    have : IsIso (f.residueFieldMap T.x) := by
      rw [show T.x = x from hx]
      infer_instance
    infer_instance
  have : IsIso (Spec.map (pushout.inr ((S.residueFieldCongr T.hx).inv ≫ f.residueFieldMap T.x)
      ((S.residueFieldCongr T.hy).inv ≫ f.residueFieldMap T.y))) := inferInstance
  have hinj := (Spec.map (pushout.inr ((S.residueFieldCongr T.hx).inv ≫ f.residueFieldMap T.x)
      ((S.residueFieldCongr T.hy).inv ≫ f.residueFieldMap T.y))).homeomorph.injective
  exact hinj (Subsingleton.elim _ _)

end Points


section Henselian

variable {R : Type u} [CommRing R] [HenselianLocalRing R]

/-- Over a henselian local ring, a point `x₀` of the closed fibre of a finite scheme has an open
and closed neighbourhood that meets the closed fibre only in `x₀`. It is the basic open set of an
idempotent that lifts the idempotent of `B ⧸ 𝔪 B` cutting out `x₀`, `B = Γ(X, ⊤)`
(openai/math's `exists_idempotent_lift`). -/
theorem exists_isClosed_fibre_eq {X : Scheme.{u}} (f : X ⟶ Spec (.of R)) [IsFinite f] (x₀ : X)
    (hx₀ : f x₀ = IsLocalRing.closedPoint R) :
    ∃ U : X.Opens, IsClosed (U : Set X) ∧ x₀ ∈ U ∧
      ∀ x ∈ U, f x = IsLocalRing.closedPoint R → x = x₀ := by
  -- The finite `R`-algebra `B = Γ(X, ⊤)`, and the prime `P x` of `B` at a point `x`.
  have : IsAffine X := isAffine_of_isAffineHom f
  let B := Γ(X, ⊤)
  let φ : R →+* B := ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop).hom
  let : Algebra R B := φ.toAlgebra
  have : Module.Finite R B := by
    have h1 : (f.appTop).hom.Finite := f.finite_app ⊤ (isAffineOpen_top _)
    have h2 : ((Scheme.ΓSpecIso (.of R)).inv).hom.Finite :=
      RingHom.Finite.of_surjective _ fun b => ⟨(Scheme.ΓSpecIso (.of R)).hom b, by simp⟩
    exact h1.comp h2
  let P : X → PrimeSpectrum B := fun x => X.toSpecΓ x
  have hPinj : Function.Injective P := X.toSpecΓ.isOpenEmbedding.injective
  have hmem (x : X) (b : B) : x ∈ X.basicOpen b ↔ b ∉ (P x).asIdeal := by
    rw [← Scheme.toSpecΓ_preimage_basicOpen]
    rfl
  -- `x` lies over the closed point exactly when `P x` contains `𝔪 B`.
  let I := (IsLocalRing.maximalIdeal R).map (algebraMap R B)
  have hfib (x : X) : f x = IsLocalRing.closedPoint R ↔ I ≤ (P x).asIdeal := by
    have key (r : R) : r ∈ (f x).asIdeal ↔ φ r ∈ (P x).asIdeal := by
      have h := congrArg (x ∈ ·) (Scheme.preimage_basicOpen_top f ((Scheme.ΓSpecIso (.of R)).inv r))
      rw [basicOpen_eq_of_affine] at h
      have h' : f x ∈ PrimeSpectrum.basicOpen r ↔ x ∈ X.basicOpen (f.appTop
          ((Scheme.ΓSpecIso (.of R)).inv r)) := Iff.of_eq h
      have h'' : r ∉ (f x).asIdeal ↔ φ r ∉ (P x).asIdeal := by
        rw [hmem] at h'
        exact h'
      exact not_iff_not.mp h''
    rw [Ideal.map_le_iff_le_comap]
    constructor
    · intro h r hr
      exact (key r).mp (by rw [h]; exact hr)
    · intro h
      apply PrimeSpectrum.ext
      refine le_antisymm (IsLocalRing.le_maximalIdeal (f x).2.ne_top) fun r hr => ?_
      exact (key r).mpr (h hr)
  -- The idempotent of `B ⧸ I` cutting out `x₀`, and its lift `e` to `B`.
  let Bbar := B ⧸ I
  let : Algebra (IsLocalRing.ResidueField R) Bbar :=
    Ideal.Quotient.algebraQuotientOfLEComap Ideal.le_comap_map
  have : IsScalarTower R (IsLocalRing.ResidueField R) Bbar :=
    IsScalarTower.of_algebraMap_eq' rfl
  have : Module.Finite R Bbar :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ R I).toLinearMap Ideal.Quotient.mk_surjective
  have : Module.Finite (IsLocalRing.ResidueField R) Bbar :=
    Module.Finite.of_restrictScalars_finite R _ _
  have : IsArtinianRing Bbar := IsArtinianRing.of_finite (IsLocalRing.ResidueField R) Bbar
  have hcomap (x : X) (hx : I ≤ (P x).asIdeal) :
      ∃ q : PrimeSpectrum Bbar, PrimeSpectrum.comap (Ideal.Quotient.mk I) q = P x := by
    have hr := range_comap_of_surjective _ (Ideal.Quotient.mk I)
      (Ideal.Quotient.mk_surjective (I := I))
    rw [Ideal.mk_ker] at hr
    have : P x ∈ PrimeSpectrum.zeroLocus (I : Set B) := hx
    rw [← hr] at this
    exact this
  obtain ⟨p₀, hp₀⟩ := hcomap x₀ ((hfib x₀).mp hx₀)
  obtain ⟨ē, hē, hēU⟩ := PrimeSpectrum.isClopen_iff.mp (isClopen_discrete ({p₀} : Set _))
  obtain ⟨e, he, hred⟩ :=
    OAI.Algebra.LocalRing.HenselianLifting.Construction.exists_idempotent_lift R B ē hē
  have hcomap_mem (q : PrimeSpectrum Bbar) :
      e ∈ (PrimeSpectrum.comap (Ideal.Quotient.mk I) q).asIdeal ↔ q ≠ p₀ := by
    rw [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, hred, ← not_iff_not, not_not,
      ← PrimeSpectrum.mem_basicOpen, ← Set.mem_singleton_iff (a := q) (b := p₀), hēU]
    rfl
  refine ⟨X.basicOpen e, ?_, ?_, ?_⟩
  · -- `X.basicOpen e` is the complement of `X.basicOpen (1 - e)`.
    have : (X.basicOpen e : Set X) = (X.basicOpen (1 - e) : Set X)ᶜ := by
      ext x
      simp only [SetLike.mem_coe, Set.mem_compl_iff, hmem, not_not]
      constructor
      · intro h
        have h0 : e * (1 - e) ∈ (P x).asIdeal := by rw [he.mul_one_sub_self]; exact zero_mem _
        exact ((P x).2.mem_or_mem h0).resolve_left h
      · intro h h'
        exact (P x).2.ne_top ((Ideal.eq_top_iff_one _).mpr (by
          simpa using add_mem h' h))
    rw [this, isClosed_compl_iff]
    exact (X.basicOpen (1 - e)).isOpen
  · rw [hmem, ← hp₀, hcomap_mem]
    exact fun h => h rfl
  · intro x hx hxf
    obtain ⟨q, hq⟩ := hcomap x ((hfib x).mp hxf)
    rw [hmem, ← hq, hcomap_mem, not_not] at hx
    apply hPinj
    rw [← hq, ← hp₀, hx]

end Henselian

end IdentityComponent

end

open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory IdentityComponent in
/-- **Standard result.** (The identity component of a finite group scheme over a henselian
local ring.) Let `R` be a henselian local ring and `G` a finite, flat group scheme of finite
presentation over `R`. Then `G` has a connected, open and closed subgroup scheme `G⁰`: the
connected component of `G` through the unit section.

J. Tate, *p-divisible groups*, in Proc. Conf. Local Fields (Driebergen, 1966), Springer 1967,
§1.4. A finite algebra over a henselian local ring is a finite product of local rings (Stacks
Project, Lemma 10.153.3, Tag 04GG; J. S. Milne, *Étale cohomology*, Princeton 1980, Ch. I, §4).
So `G = Spec B` is the disjoint union of finitely many open and closed connected components
`Spec B_j`, with `B_j` local, and `G⁰` is the one that contains the image of the closed point
under the unit section.

Searched Mathlib, TauCeti and openai/math. openai/math lifts idempotents of finite algebras
over henselian local rings (`OAI.Algebra.LocalRing.HenselianLifting`,
`OAI.AlgebraicGeometry.Isogenies.NeighborCounting.ComponentLifts`) but does not build the
identity component of a group scheme from them.

Proof. Only finiteness is used. Let `x₀` be the image of the closed point `s₀` under the unit
section. Lifting the idempotent of `Γ(G, 𝒪) ⧸ 𝔪 Γ(G, 𝒪)` that cuts out `x₀`
(openai/math's `exists_idempotent_lift`) gives an open and closed `U ∋ x₀` that meets the closed
fibre only in `x₀` (`IdentityComponent.exists_isClosed_fibre_eq`). As `G → Spec R` is closed,
every point of `U` specializes to `x₀`, so `U` is connected, and an open set that contains `x₀`
contains `U`. The unit section maps `Spec R` into `U`, and inversion maps `U` into `U`, as it
fixes `x₀`. A point of `U ×_R U` specializes to one over `s₀`, which lies over `(x₀, x₀)`; since
`κ(x₀) = κ(s₀)`, it is the image of `s₀` under `(1, 1)`, which multiplication maps to `x₀`. So
multiplication maps `U ×_R U` into `U`, and `U` is a subgroup scheme
(`IdentityComponent.exists_grpObj_of_mono`). -/
theorem exists_identityComponent {R : Type u} [CommRing R] [HenselianLocalRing R]
    (G : Over (Spec (.of R))) [GrpObj G] [IsFinite G.hom] [Flat G.hom]
    [LocallyOfFinitePresentation G.hom] :
    ∃ (K : Over (Spec (.of R))) (_ : GrpObj K) (i : K ⟶ G), IsMonHom i ∧
      IsOpenImmersion i.left ∧ IsClosedImmersion i.left ∧ ConnectedSpace K.left := by
  let s₀ : Spec (.of R) := IsLocalRing.closedPoint R
  let x₀ : G.left := η[G].left s₀
  have hηf : η[G].left ≫ G.hom = 𝟙 (Spec (.of R)) := η[G].w
  have hx₀ : G.hom x₀ = s₀ := by
    change (η[G].left ≫ G.hom) s₀ = s₀
    rw [hηf]
    rfl
  obtain ⟨U, hUc, hx₀U, hU⟩ := exists_isClosed_fibre_eq G.hom x₀ hx₀
  -- Every point of `U` specializes to `x₀`.
  have hsp (x : G.left) (hx : x ∈ U) : x ⤳ x₀ := by
    obtain ⟨y, hxy, hy⟩ := exists_specializes_of_isClosedMap G.hom G.hom.isClosedMap x
    rwa [← hU y (hxy.mem_closed hUc hx) hy]
  have hUι : IsClosedImmersion U.ι :=
    IsClosedImmersion.of_isPreimmersion U.ι (by rw [Scheme.Opens.range_ι]; exact hUc)
  let K : Over (Spec (.of R)) := Over.mk (U.ι ≫ G.hom)
  let i : K ⟶ G := Over.homMk U.ι rfl
  have : Mono i := Over.mono_of_mono_left i
  have hUmem (t : K.left) : U.ι t ∈ U := by
    rw [← SetLike.mem_coe, ← Scheme.Opens.range_ι]
    exact ⟨t, rfl⟩
  -- Morphisms to `G` whose points lie in `U` factor through `i`.
  have hlift {T : Over (Spec (.of R))} (a : T ⟶ G) (ha : ∀ t, a.left t ∈ U) :
      ∃ h : T ⟶ K, h ≫ i = a := by
    have hr : Set.range a.left.base ⊆ Set.range U.ι.base := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨t, rfl⟩
      exact ha t
    refine ⟨Over.homMk (IsOpenImmersion.lift U.ι a.left hr) ?_, ?_⟩
    · change IsOpenImmersion.lift U.ι a.left hr ≫ U.ι ≫ G.hom = T.hom
      rw [← Category.assoc, IsOpenImmersion.lift_fac, Over.w a]
    · ext1
      exact IsOpenImmersion.lift_fac _ _ _
  have h1 : ∃ e : 𝟙_ (Over (Spec (.of R))) ⟶ K, e ≫ i = η[G] := hlift η[G] fun t =>
    ((IsLocalRing.specializes_closedPoint t).map η[G].left.continuous).mem_open U.isOpen hx₀U
  have hι : ι[G].left x₀ = x₀ := by
    change (η[G].left ≫ ι[G].left) s₀ = x₀
    rw [← Over.comp_left, GrpObj.one_inv]
  have h3 : ∃ v : K ⟶ K, v ≫ i = i ≫ ι[G] := hlift (i ≫ ι[G]) fun t => by
    have h := (hsp _ (hUmem t)).map ι[G].left.continuous
    rw [hι] at h
    exact h.mem_open U.isOpen hx₀U
  have h2 : ∃ m : K ⊗ K ⟶ K, m ≫ i = (i ⊗ₘ i) ≫ μ[G] := hlift _ fun z => by
    have : IsFinite K.hom := inferInstanceAs (IsFinite (U.ι ≫ G.hom))
    have : IsFinite (fst K K).left := inferInstanceAs (IsFinite (pullback.fst K.hom K.hom))
    obtain ⟨y, hzy, hy⟩ := exists_specializes_of_isClosedMap ((fst K K).left ≫ K.hom)
      ((fst K K).left ≫ K.hom).isClosedMap z
    have hw : (fst K K).left ≫ K.hom = (snd K K).left ≫ K.hom :=
      (Over.w (fst K K)).trans (Over.w (snd K K)).symm
    have hp : U.ι ((fst K K).left y) = x₀ := hU _ (hUmem _) hy
    have hq : U.ι ((snd K K).left y) = x₀ := by
      refine hU _ (hUmem _) ?_
      change ((snd K K).left ≫ K.hom) y = s₀
      rw [← hw]
      exact hy
    have hfst : (fst G G).left ((i ⊗ₘ i).left y) = x₀ := by
      rw [← Scheme.Hom.comp_apply, ← Over.comp_left, tensorHom_fst, Over.comp_left,
        Scheme.Hom.comp_apply]
      exact hp
    have hsnd : (snd G G).left ((i ⊗ₘ i).left y) = x₀ := by
      rw [← Scheme.Hom.comp_apply, ← Over.comp_left, tensorHom_snd, Over.comp_left,
        Scheme.Hom.comp_apply]
      exact hq
    have hfst₀ : (fst G G).left ((lift η[G] η[G]).left s₀) = x₀ := by
      rw [← Scheme.Hom.comp_apply, ← Over.comp_left, lift_fst]
    have hsnd₀ : (snd G G).left ((lift η[G] η[G]).left s₀) = x₀ := by
      rw [← Scheme.Hom.comp_apply, ← Over.comp_left, lift_snd]
    have : IsIso (G.hom.residueFieldMap x₀) :=
      isIso_residueFieldMap_of_section G.hom η[G].left hηf s₀
    have hw₀ : (i ⊗ₘ i).left y = (lift η[G] η[G]).left s₀ :=
      pullback_point_eq G.hom x₀ hfst hsnd hfst₀ hsnd₀
    have hμ : lift η[G] η[G] ≫ μ[G] = η[G] := by
      have h : (η[G] : 𝟙_ _ ⟶ G) = 1 := by
        rw [Hom.one_def, toUnit_unique (toUnit _) (𝟙 _), Category.id_comp]
      rw [← Hom.mul_def, h, mul_one]
    have hμ₀ : μ[G].left ((i ⊗ₘ i).left y) = x₀ := by
      rw [hw₀, ← Scheme.Hom.comp_apply, ← Over.comp_left, hμ]
    have h := (hzy.map ((i ⊗ₘ i).left ≫ μ[G].left).continuous)
    rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hμ₀] at h
    rw [Over.comp_left, Scheme.Hom.comp_apply]
    exact h.mem_open U.isOpen hx₀U
  obtain ⟨g, hg⟩ := exists_grpObj_of_mono i h1 h2 h3
  refine ⟨K, g, i, hg, inferInstanceAs (IsOpenImmersion U.ι), hUι, ?_⟩
  -- `U` is connected: a closed set that contains `x₀` contains all of `U`.
  have hconn : _root_.IsConnected (U : Set G.left) := by
    refine ⟨⟨x₀, hx₀U⟩, (isPreconnected_iff_subset_of_fully_disjoint_closed hUc).mpr ?_⟩
    intro u v hu hv hsub hdisj
    rcases hsub hx₀U with h | h
    · refine Or.inl fun x hx => (hsub hx).resolve_right fun h' => ?_
      exact hdisj.ne_of_mem h ((hsp x hx).mem_closed hv h') rfl
    · refine Or.inr fun x hx => (hsub hx).resolve_left fun h' => ?_
      exact hdisj.ne_of_mem ((hsp x hx).mem_closed hu h') h rfl
  exact isConnected_iff_connectedSpace.mp hconn

open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory in
/-- **The unit section of a quotient is a base change of its kernel.** Let `q : A → E` be a
homomorphism of group objects over `S`, and `i : K → A` a monomorphism such that a point `a` of
`A` is killed by `q` exactly when it factors through `i`. Then `K` is the pullback of the unit
section of `E` along `q`. -/
theorem isPullback_one_of_kernel {S : Scheme.{u}} {A E K : Over S} [GrpObj A] [GrpObj E]
    (q : A ⟶ E) [IsMonHom q] (i : K ⟶ A) [Mono i]
    (hker : ∀ (T : Over S) (a : T ⟶ A), a ≫ q = 1 ↔ ∃! h : T ⟶ K, h ≫ i = a) :
    IsPullback i (toUnit K) q η[E] := by
  have hw : i ≫ q = toUnit K ≫ η[E] := by
    obtain ⟨-, h⟩ := hker K i
    exact (h ⟨𝟙 K, Category.id_comp i,
      fun c hc => (cancel_mono i).mp (hc.trans (Category.id_comp i).symm)⟩).trans Hom.one_def
  have hc (c : PullbackCone q η[E]) : c.fst ≫ q = 1 := by
    rw [c.condition, Hom.one_def]
    congr 1
    exact toUnit_unique _ _
  refine ⟨⟨hw⟩, ⟨PullbackCone.IsLimit.mk _ (fun c => ((hker _ c.fst).mp (hc c)).choose)
    (fun c => ((hker _ c.fst).mp (hc c)).choose_spec.1) (fun c => toUnit_unique _ _)
    (fun c m hm _ => ((hker _ c.fst).mp (hc c)).choose_spec.2 m hm)⟩⟩

open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory in
open OAI.AlgebraicGeometry.Quotients.FiniteDescent
  OAI.AlgebraicGeometry.AbelianScheme.CartierDuality.FiniteImages.Construction.Schemes in
/-- **Standard result.** (The connected–étale sequence.) Let `R` be a henselian local ring and
`G` a finite locally free commutative group scheme over `R`. The connected component `G⁰` of the
identity of `G` is the kernel of a surjective homomorphism `G → G^ét` onto a finite étale group
scheme over `R`: there is an exact sequence `0 → G⁰ → G → G^ét → 0`. Here the kernel is the
scheme-theoretic kernel `G ×_{G^ét} Spec R` of `G → G^ét` along the unit section.

J. Tate, *p-divisible groups*, in Proc. Conf. Local Fields (Driebergen, 1966), Springer 1967,
§1.4. A finite algebra over a henselian local ring is a finite product of local rings (Stacks
Project, Lemma 10.153.3, Tag 04GG; J. S. Milne, *Étale cohomology*, Princeton 1980, Ch. I, §4).
So `G` is the disjoint union of finitely many open and closed connected components, each the
spectrum of a local ring. The component `G⁰` through the unit section is an open and closed
subgroup scheme, finite locally free over `R`, and the quotient `G^ét = G/G⁰` is finite étale
over `R`, with `G → G^ét` faithfully flat of kernel `G⁰`.

Proof. `G⁰` is `exists_identityComponent`. openai/math's quotient by the finite locally free
translation action of `G⁰` (`OrbitQuotientExists`, all of `G` being affine) gives a finite,
flat, surjective `q : G → E` with the translation relation as kernel pair. By openai/math's
group descent `E` is a commutative group scheme, `q` is a homomorphism and its kernel is `G⁰`.
`E` is proper, hence finite (`proper_of_finite_quotient`, `finite_of_proper_of_surjective_comp`),
and flat and locally of finite presentation (`SchemeFinitenessDescent`), as `G` is. The unit
section of `E` pulls back along `q` to the open immersion `G⁰ → G`
(`isPullback_one_of_kernel`), so it is an open immersion by fpqc descent. So is the diagonal of
`E`, a base change of the unit section (`diagonal_isPullback`). Hence `E` is unramified, and
étale. -/
theorem exists_connected_etale_sequence {R : Type u} [CommRing R] [HenselianLocalRing R]
    (G : Over (Spec (.of R))) [GrpObj G] [IsCommMonObj G] [IsFinite G.hom] [Flat G.hom]
    [LocallyOfFinitePresentation G.hom] :
    ∃ (E : Over (Spec (.of R))) (_ : GrpObj E) (π : G ⟶ E), IsMonHom π ∧ IsFinite E.hom ∧
      Etale E.hom ∧ Surjective π.left ∧ ConnectedSpace (pullback π η[E]).left := by
  obtain ⟨K, _, i, _, _, _, _⟩ := exists_identityComponent G
  have : Mono i := Over.mono_of_mono_left i
  -- `K` is finite locally free over `Spec R`: it is open and closed in `G`.
  have : IsFinite K.hom := by rw [← Over.w i]; infer_instance
  have : Flat K.hom := by rw [← Over.w i]; infer_instance
  have : LocallyOfFinitePresentation K.hom := by rw [← Over.w i]; infer_instance
  -- The quotient `q : G → E = G/K` by the translation action of `K`.
  have hs : IsPullback (fst K G).left (snd K G).left K.hom G.hom :=
    IsPullback.of_hasPullback K.hom G.hom
  have ha : (snd K G).left ≫ G.hom = (Epi.Construction.translation i).left ≫ G.hom :=
    (snd K G).w.trans (Epi.Construction.translation i).w.symm
  have : IsAffine G.left := isAffine_of_isAffineHom G.hom
  obtain ⟨Q, π, hfin, hflat, hfp, hsurj, hk, hu⟩ :=
    OrbitQuotientExists.Construction.OrbitQuotient.exists_quotient K.hom G.hom (fst K G).left
      (snd K G).left (Epi.Construction.translation i).left hs
      (AbelianQuotient.Construction.translationSchemeEquivalenceRelation i) ha
      fun _ => ⟨⊤, isAffineOpen_top G.left, fun _ _ => trivial⟩
  obtain ⟨b, hb, -⟩ := hu (Spec (.of R)) G.hom ha
  let E : Over (Spec (.of R)) := Over.mk b
  let q : G ⟶ E := Over.homMk π hb
  have : IsFinite q.left := hfin
  have : Flat q.left := hflat
  have : LocallyOfFinitePresentation q.left := hfp
  have : Surjective q.left := hsurj
  obtain ⟨g, _, hmon, hker⟩ := Epi.Construction.commutativeGroup_of_translation_kernelPair i q hk
  let := g
  -- `E` is finite over `Spec R`.
  have : IsProper E.hom := GroupOf.Construction.GroupGeometry.proper_of_finite_quotient q
  have : IsFinite (q.left ≫ E.hom) := by rw [Over.w q]; infer_instance
  have : IsFinite E.hom := finite_of_proper_of_surjective_comp q.left E.hom
  -- `E` is flat and locally of finite presentation over `Spec R`.
  have : Flat (q.left ≫ E.hom) := by rw [Over.w q]; infer_instance
  have : LocallyOfFinitePresentation (q.left ≫ E.hom) := by rw [Over.w q]; infer_instance
  have : Flat E.hom := SchemeFiniteness.Construction.SchemeFinitenessDescent.flat q.left E.hom
  have : LocallyOfFinitePresentation E.hom :=
    SchemeFiniteness.Construction.SchemeFinitenessDescent.locallyOfFinitePresentation q.left E.hom
  -- The unit section of `E` is an open immersion: its base change along `q` is `i`.
  have hK : IsPullback i (toUnit K) q η[E] := isPullback_one_of_kernel q i hker
  have : IsOpenImmersion η[E].left :=
    MorphismProperty.of_isPullback_of_descendsAlong (P := @IsOpenImmersion)
      (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) (hK.map (Over.forget (Spec (.of R))))
      ⟨⟨hsurj, hflat⟩, inferInstanceAs (QuasiCompact q.left)⟩ ‹IsOpenImmersion i.left›
  -- Hence so is the diagonal of `E`, a base change of the unit section, and `E` is étale.
  have : IsOpenImmersion (pullback.diagonal E.hom) :=
    MorphismProperty.of_isPullback
      ((GroupOf.Construction.GroupGeometry.diagonal_isPullback E).map
        (Over.forget (Spec (.of R)))).flip
      ‹IsOpenImmersion η[E].left›
  have : Etale E.hom := Etale.of_formallyUnramified_of_flat E.hom
  refine ⟨E, g, q, hmon, inferInstance, this, hsurj, ?_⟩
  -- The kernel of `q` is `K`, which is connected.
  have e := hK.isoPullback
  have : IsIso e.hom.left := inferInstanceAs (IsIso ((Over.forget _).map e.hom))
  exact Function.Surjective.connectedSpace (Scheme.Hom.surjective e.hom.left)
    (Scheme.Hom.continuous _)

end SectionConjecture.Standard
