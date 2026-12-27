import Mathlib.AlgebraicGeometry.Sites.Representability

/-!
# Gluing representing schemes over a base

Mathlib represents Zariski sheaves on the category of all schemes that are covered by representable
open subfunctors (`AlgebraicGeometry.Scheme.LocalRepresentability`, The Stacks Project, Tag 01JJ).
This file gives the version over a base scheme `S`, for a presheaf `F` on `Over S` and with the
hypotheses in terms of elements of `F`: if elements of `F` glue along open covers and `F` has
charts (`OverGluing.IsChart`) that cover it, then `F` has a universal element
(`OverGluing.exists_universal`), and the representing scheme is covered by the charts.
-/

noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry

namespace SectionConjecture.OverGluing

universe u

variable {S : Scheme.{u}}

/-- An open subscheme `V ⊆ T` as a scheme over `S`. -/
abbrev res (T : Over S) (V : T.left.Opens) : Over S := Over.mk (V.ι ≫ T.hom)

/-- The inclusion of an open subscheme `V ⊆ T`, over `S`. -/
abbrev resι (T : Over S) (V : T.left.Opens) : res T V ⟶ T := Over.homMk V.ι

variable (F : (Over S)ᵒᵖ ⥤ Type u)

/-- Elements of `F` glue along open covers. -/
def Glues : Prop :=
  ∀ (T : Over S) (𝒰 : Scheme.OpenCover.{u} T.left) (x : ∀ i, F.obj (op (Over.mk (𝒰.f i ≫ T.hom)))),
    (∀ (i j : 𝒰.I₀) (Z : Over S) (a : Z ⟶ Over.mk (𝒰.f i ≫ T.hom))
      (b : Z ⟶ Over.mk (𝒰.f j ≫ T.hom)), a.left ≫ 𝒰.f i = b.left ≫ 𝒰.f j →
        F.map a.op (x i) = F.map b.op (x j)) →
    ∃! y : F.obj (op T), ∀ i,
      F.map (Over.homMk (𝒰.f i) rfl : Over.mk (𝒰.f i ≫ T.hom) ⟶ T).op y = x i

variable {F} in
/-- An open chart: the map `W → F` given by `q` is an open immersion of functors. -/
structure IsChart {W : Over S} (q : F.obj (op W)) : Prop where
  injective {T : Over S} (g g' : T ⟶ W) : F.map g.op q = F.map g'.op q → g = g'
  locus {T : Over S} (y : F.obj (op T)) : ∃ V : T.left.Opens, ∀ {T' : Over S} (f : T' ⟶ T),
    (∃ g : T' ⟶ W, F.map g.op q = F.map f.op y) ↔ Set.range f.left ⊆ (V : Set T.left)

/-- The presheaf on all schemes of pairs of a map to `S` and an element of `F`. -/
abbrev Tot (Y : Scheme.{u}) := Σ f : Y ⟶ S, F.obj (op (Over.mk f))

variable {F}

/-- An element of `F` over `T`, as an element of `Tot`. -/
def Tot.mk {T : Over S} (y : F.obj (op T)) : Tot F T.left := ⟨T.hom, y⟩

lemma Tot.mk_injective {T : Over S} {y y' : F.obj (op T)} (h : Tot.mk y = Tot.mk y') : y = y' :=
  eq_of_heq (Sigma.mk.inj h).2

lemma Tot.mk_map_congr {Y : Scheme.{u}} {f₁ f₂ : Y ⟶ S} {U : Over S} (a₁ : Over.mk f₁ ⟶ U)
    (a₂ : Over.mk f₂ ⟶ U) (h : a₁.left = a₂.left) (y : F.obj (op U)) :
    Tot.mk (F.map a₁.op y) = Tot.mk (F.map a₂.op y) := by
  have hf : f₁ = f₂ := (Over.w a₁).symm.trans (h ▸ Over.w a₂)
  subst hf
  rw [Over.OverMorphism.ext h]

/-- Pull an element of `Tot` back along `g : Y' → Y`. -/
def Tot.pull {Y Y' : Scheme.{u}} (g : Y' ⟶ Y) (p : Tot F Y) : Tot F Y' :=
  Tot.mk (T := Over.mk (g ≫ p.1))
    (F.map (Over.homMk g rfl : Over.mk (g ≫ p.1) ⟶ Over.mk p.1).op p.2)

lemma Tot.pull_mk {T U : Over S} (a : T ⟶ U) (y : F.obj (op U)) :
    (Tot.mk y).pull a.left = Tot.mk (F.map a.op y) :=
  Tot.mk_map_congr (f₁ := a.left ≫ U.hom) (f₂ := T.hom) (U := U)
    (Over.homMk a.left rfl) (a : Over.mk T.hom ⟶ U) rfl y

lemma Tot.pull_id {Y : Scheme.{u}} (p : Tot F Y) : p.pull (𝟙 Y) = p := by
  obtain ⟨f, y⟩ := p
  refine (Tot.mk_map_congr (U := Over.mk f) (Over.homMk (𝟙 Y) rfl) (𝟙 _) rfl y).trans ?_
  rw [op_id, F.map_id]
  rfl

lemma Tot.pull_pull {Y Y' Y'' : Scheme.{u}} (g : Y' ⟶ Y) (g' : Y'' ⟶ Y') (p : Tot F Y) :
    (p.pull g).pull g' = p.pull (g' ≫ g) := by
  obtain ⟨f, y⟩ := p
  change Tot.mk (F.map (Over.homMk g' rfl : Over.mk (g' ≫ g ≫ f) ⟶ Over.mk (g ≫ f)).op
      (F.map (Over.homMk g rfl : Over.mk (g ≫ f) ⟶ Over.mk f).op y)) =
    Tot.mk (F.map (Over.homMk (g' ≫ g) rfl : Over.mk ((g' ≫ g) ≫ f) ⟶ Over.mk f).op y)
  rw [← Functor.map_comp_apply, ← op_comp]
  exact Tot.mk_map_congr _ _ (by simp) y

variable (F) in
/-- `Tot` as a presheaf on all schemes. -/
def totFunctor : Scheme.{u}ᵒᵖ ⥤ Type u where
  obj Y := Tot F Y.unop
  map g := ↾Tot.pull g.unop
  map_id _ := ConcreteCategory.hom_ext _ _ fun p ↦ Tot.pull_id p
  map_comp _ _ := ConcreteCategory.hom_ext _ _ fun p ↦ (Tot.pull_pull _ _ p).symm

/-- If elements of `F` glue, `totFunctor F` is a Zariski sheaf. -/
theorem isSheaf_totFunctor (hF : Glues F) :
    Presieve.IsSheaf Scheme.zariskiTopology (totFunctor F) := by
  rw [Precoverage.isSheaf_toGrothendieck_iff_of_isStableUnderBaseChange_of_small.{u}]
  intro T 𝒰
  rw [PreZeroHypercover.presieve₀, Presieve.isSheafFor_arrows_iff]
  intro (x : ∀ i, Tot F (𝒰.X i)) hx
  have hx' (i j : 𝒰.I₀) {Z : Scheme.{u}} (gi : Z ⟶ 𝒰.X i) (gj : Z ⟶ 𝒰.X j)
      (h : gi ≫ 𝒰.f i = gj ≫ 𝒰.f j) : (x i).pull gi = (x j).pull gj := hx i j Z gi gj h
  let φ : T ⟶ S := Scheme.Cover.glueMorphisms 𝒰 (fun i ↦ (x i).1) fun i j ↦
    congrArg Sigma.fst (hx' i j _ _ pullback.condition)
  have hφ (i : 𝒰.I₀) : 𝒰.f i ≫ φ = (x i).1 := Scheme.Cover.ι_glueMorphisms 𝒰 _ _ i
  let T' : Over S := Over.mk φ
  let L (i : 𝒰.I₀) : F.obj (op (Over.mk (𝒰.f i ≫ φ))) :=
    F.map (Over.homMk (𝟙 _) (by simp [hφ i]) : Over.mk (𝒰.f i ≫ φ) ⟶ Over.mk (x i).1).op (x i).2
  have hL (i : 𝒰.I₀) : Tot.mk (L i) = x i := (Tot.pull_mk _ (x i).2).symm.trans (Tot.pull_id _)
  obtain ⟨M, hM, huniq⟩ := hF T' 𝒰 L fun i j Z a b hab ↦ Tot.mk_injective
    ((Tot.pull_mk a (L i)).symm.trans (((congrArg (Tot.pull a.left) (hL i)).trans
      ((hx' i j _ _ hab).trans (congrArg (Tot.pull b.left) (hL j)).symm)).trans
        (Tot.pull_mk b (L j))))
  refine ⟨Tot.mk M, fun i ↦ ?_, fun (t : Tot F T) ht ↦ ?_⟩
  · refine (Tot.pull_mk (Over.homMk (𝒰.f i) rfl : Over.mk (𝒰.f i ≫ φ) ⟶ T') M).trans ?_
    rw [hM i, hL i]
  · have ht' (i : 𝒰.I₀) : t.pull (𝒰.f i) = x i := ht i
    have h1 : t.1 = φ := Scheme.Cover.hom_ext 𝒰 _ _ fun i ↦
      (congrArg Sigma.fst (ht' i)).trans (hφ i).symm
    let N : F.obj (op T') := F.map (Over.homMk (𝟙 T) (by simp [T', h1]) : T' ⟶ Over.mk t.1).op t.2
    have hN : Tot.mk N = t := (Tot.pull_mk _ t.2).symm.trans (Tot.pull_id t)
    rw [← hN]
    refine congrArg Tot.mk (huniq N fun i ↦ Tot.mk_injective ?_)
    rw [← Tot.pull_mk, hN, hL i]
    exact ht' i

/-- The map of presheaves `W → totFunctor F` given by an element over `W`. -/
abbrev chartMap {W : Over S} (q : F.obj (op W)) : yoneda.obj W.left ⟶ totFunctor F :=
  (yonedaEquiv (X := W.left) (F := totFunctor F)).symm (Tot.mk q)

theorem IsChart.isOpenImmersion_chartMap {W : Over S} {q : F.obj (op W)} (hc : IsChart q) :
    IsOpenImmersion.presheaf (chartMap q) := by
  apply MorphismProperty.relative.of_exists
  intro a g
  obtain ⟨p, rfl⟩ := yonedaEquiv.symm.surjective g
  change Tot F a at p
  obtain ⟨V, hV⟩ := hc.locus p.2
  obtain ⟨g₀, hg₀⟩ := (hV (resι (Over.mk p.1) V)).mpr (by simp)
  have key : (Tot.mk q).pull g₀.left = p.pull V.ι :=
    (Tot.pull_mk g₀ q).trans ((congrArg Tot.mk hg₀).trans
      (Tot.pull_mk (resι (Over.mk p.1) V) p.2).symm)
  refine ⟨V, yoneda.map g₀.left, V.ι, ?_, inferInstance⟩
  refine IsPullback.of_forall_isPullback_app fun Y ↦ ?_
  rw [Types.isPullback_iff]
  refine ⟨?_, ?_, ?_⟩
  · ext z
    change (Tot.mk q).pull (z ≫ g₀.left) = p.pull (z ≫ V.ι)
    rw [← Tot.pull_pull, ← Tot.pull_pull, key]
  · rintro z₁ z₂ ⟨-, h⟩
    exact (cancel_mono V.ι).mp h
  · intro (w : Y.unop ⟶ W.left) (y : Y.unop ⟶ a) (hwy : (Tot.mk q).pull w = p.pull y)
    have h1 : w ≫ W.hom = y ≫ p.1 := congrArg Sigma.fst hwy
    let hT : Over.mk (y ≫ p.1) ⟶ Over.mk p.1 := Over.homMk y rfl
    let g' : Over.mk (y ≫ p.1) ⟶ W := Over.homMk w h1
    have hg' : F.map g'.op q = F.map hT.op p.2 :=
      Tot.mk_injective ((Tot.pull_mk g' q).symm.trans (hwy.trans (Tot.pull_mk hT p.2)))
    have hrange := (hV hT).mp ⟨g', hg'⟩
    let z : Y.unop ⟶ V := IsOpenImmersion.lift V.ι y (by simpa [hT] using hrange)
    have hz : z ≫ V.ι = y := IsOpenImmersion.lift_fac _ _ _
    have hzw : (z ≫ g₀.left) ≫ W.hom = y ≫ p.1 := by
      have := Over.w g₀
      simp only [Over.mk_hom, res] at this
      rw [Category.assoc, this, ← Category.assoc, hz]
    let g'' : Over.mk (y ≫ p.1) ⟶ W := Over.homMk (z ≫ g₀.left) hzw
    have hg'' : F.map g''.op q = F.map g'.op q := by
      refine Tot.mk_injective ?_
      rw [← Tot.pull_mk g'' q, ← Tot.pull_mk g' q]
      change (Tot.mk q).pull (z ≫ g₀.left) = (Tot.mk q).pull w
      rw [← Tot.pull_pull, key, Tot.pull_pull, hz, hwy]
    refine ⟨z, ?_, hz⟩
    exact congrArg CommaMorphism.left (hc.injective g'' g' hg'')

theorem isLocallySurjective_sigmaDesc_chartMap {I : Type u} (W : I → Over S)
    (q : ∀ i, F.obj (op (W i)))
    (hcov : ∀ {T : Over S} (y : F.obj (op T)) (t : T.left), ∃ (i : I) (V : T.left.Opens)
      (g : res T V ⟶ W i), t ∈ V ∧ F.map g.op (q i) = F.map (resι T V).op y) :
    Presheaf.IsLocallySurjective Scheme.zariskiTopology
      (Sigma.desc fun i ↦ chartMap (q i)) := by
  constructor
  intro U (p : Tot F U)
  choose j V g ht hg using fun t : U ↦ hcov p.2 t
  let 𝒱 : U.OpenCover := Scheme.Cover.mkOfCovers U (fun t ↦ V t) (fun t ↦ (V t).ι)
    fun t ↦ ⟨t, ⟨t, ht t⟩, rfl⟩
  refine GrothendieckTopology.superset_covering _ ?_ 𝒱.mem_grothendieckTopology
  rw [Sieve.ofArrows, Sieve.generate_le_iff]
  rintro _ _ ⟨t⟩
  change U at t
  refine ⟨(Sigma.ι (fun i ↦ yoneda.obj (W i).left) (j t)).app _ (g t).left, ?_⟩
  change ((Sigma.ι (fun i ↦ yoneda.obj (W i).left) (j t)).app (op (V t : Scheme)) ≫
    (Sigma.desc fun i ↦ chartMap (q i)).app (op (V t : Scheme))) (g t).left = _
  rw [← NatTrans.comp_app, Sigma.ι_comp_desc]
  change (Tot.mk (q (j t))).pull (g t).left = p.pull (V t).ι
  exact (Tot.pull_mk (g t) _).trans ((congrArg Tot.mk (hg t)).trans
    (Tot.pull_mk (resι (Over.mk p.1) (V t)) p.2).symm)

/-- **Gluing over a base.** Let `F` be a presheaf on `Over S` whose elements glue along open
covers, with open charts `q i` over `W i` such that every element of `F` comes locally from a
chart. Then `F` has a universal element, over a scheme that is covered by the `W i`
(The Stacks Project, Tag 01JJ). -/
theorem exists_universal (hF : Glues F) {I : Type u} (W : I → Over S) (q : ∀ i, F.obj (op (W i)))
    (hq : ∀ i, IsChart (q i))
    (hcov : ∀ {T : Over S} (y : F.obj (op T)) (t : T.left), ∃ (i : I) (V : T.left.Opens)
      (g : res T V ⟶ W i), t ∈ V ∧ F.map g.op (q i) = F.map (resι T V).op y) :
    ∃ (H : Over S) (v : F.obj (op H)),
      (∀ {T : Over S} (y : F.obj (op T)), ∃! f : T ⟶ H, F.map f.op v = y) ∧
      ∃ j : ∀ i, W i ⟶ H, (∀ i, IsOpenImmersion (j i).left) ∧
        ∀ h : H.left, ∃ i, h ∈ Set.range (j i).left := by
  let G : Sheaf Scheme.zariskiTopology (Type u) :=
    ⟨totFunctor F, (isSheaf_iff_isSheaf_of_type _ _).mpr (isSheaf_totFunctor hF)⟩
  have hf (i : I) : IsOpenImmersion.presheaf (Y := G.obj) (chartMap (q i)) :=
    (hq i).isOpenImmersion_chartMap
  have : Presheaf.IsLocallySurjective Scheme.zariskiTopology
      (Sigma.desc fun i ↦ chartMap (q i) : _ ⟶ G.obj) :=
    isLocallySurjective_sigmaDesc_chartMap W q hcov
  let J := (Scheme.LocalRepresentability.glueData hf).glued
  let e : (totFunctor F).RepresentableBy J :=
    Scheme.LocalRepresentability.representableBy (F := G) hf
  let v : Tot F J := e.homEquiv (𝟙 J)
  have he {Y : Scheme.{u}} (x : Y ⟶ J) : e.homEquiv x = v.pull x := by
    have := e.homEquiv_comp x (𝟙 J)
    simp only [Category.comp_id] at this
    exact this
  have hπ (i : I) : Scheme.LocalRepresentability.toGlued hf i ≫ v.1 = (W i).hom := by
    have h1 : e.homEquiv (Scheme.LocalRepresentability.toGlued hf i) = Tot.mk (q i) := by
      change (Scheme.LocalRepresentability.yonedaGluedToSheaf hf).hom.app (Opposite.op (W i).left)
        (Scheme.LocalRepresentability.toGlued hf i) = _
      exact (Scheme.LocalRepresentability.yonedaGluedToSheaf_app_toGlued hf).trans
        (yonedaEquiv.apply_symm_apply _)
    exact congrArg Sigma.fst ((he _).symm.trans h1)
  refine ⟨Over.mk v.1, v.2, fun {T} y ↦ ?_,
    fun i ↦ Over.homMk (Scheme.LocalRepresentability.toGlued hf i) (hπ i), fun i ↦ ?_, fun h ↦ ?_⟩
  · have key (f : T ⟶ Over.mk v.1) : e.homEquiv f.left = Tot.mk (F.map f.op v.2) := by
      rw [← Tot.pull_mk, he]
      rfl
    obtain ⟨x, hx⟩ := e.homEquiv.surjective (Tot.mk y)
    have hxT : x ≫ v.1 = T.hom := by
      change (v.pull x).1 = _
      rw [← he, hx]
      rfl
    refine ⟨Over.homMk x hxT, Tot.mk_injective ((key _).symm.trans hx), fun f hf ↦ ?_⟩
    ext
    exact e.homEquiv.injective ((key f).trans ((congrArg Tot.mk hf).trans hx.symm))
  · exact inferInstanceAs (IsOpenImmersion (Scheme.LocalRepresentability.toGlued hf i))
  · obtain ⟨i, y, hy⟩ := (Scheme.LocalRepresentability.glueData hf).openCover.exists_eq h
    exact ⟨i, y, hy⟩

lemma map_comp_op {T U V : Over S} (a : T ⟶ U) (b : U ⟶ V) (y : F.obj (op V)) :
    F.map (a ≫ b).op y = F.map a.op (F.map b.op y) := by
  rw [op_comp, Functor.map_comp_apply]

/-- Elements of `F` that agree on an open cover are equal. -/
theorem Glues.ext (hF : Glues F) {T : Over S} (𝒰 : Scheme.OpenCover.{u} T.left)
    {y y' : F.obj (op T)} (h : ∀ i,
      F.map (Over.homMk (𝒰.f i) rfl : Over.mk (𝒰.f i ≫ T.hom) ⟶ T).op y =
        F.map (Over.homMk (𝒰.f i) rfl : Over.mk (𝒰.f i ≫ T.hom) ⟶ T).op y') : y = y' :=
  (hF T 𝒰 (fun i ↦ F.map (Over.homMk (𝒰.f i) rfl : Over.mk (𝒰.f i ≫ T.hom) ⟶ T).op y)
    fun i j Z a b hab ↦ by
      rw [← map_comp_op, ← map_comp_op]
      exact congrArg (fun k : Z ⟶ T ↦ F.map k.op y) (Over.OverMorphism.ext hab)).unique
    (fun _ ↦ rfl) fun i ↦ (h i).symm

/-- A criterion for open charts: an element of `F` over `T` that comes from the chart after a base
change `T' → T` comes from the chart near every point in the image of `T'`. -/
theorem IsChart.of_spread (hF : Glues F) {W : Over S} {q : F.obj (op W)}
    (inj : ∀ {T : Over S} (g g' : T ⟶ W), F.map g.op q = F.map g'.op q → g = g')
    (spread : ∀ {T T' : Over S} (y : F.obj (op T)) (f : T' ⟶ T) (g : T' ⟶ W),
      F.map g.op q = F.map f.op y → ∀ t : T'.left, ∃ (V : T.left.Opens) (φ : res T V ⟶ W),
        f.left t ∈ V ∧ F.map φ.op q = F.map (resι T V).op y) : IsChart q where
  injective := inj
  locus {T} y := by
    let V : T.left.Opens := ⨆ v : {v : T.left.Opens //
      ∃ φ : res T v ⟶ W, F.map φ.op q = F.map (resι T v).op y}, v.1
    refine ⟨V, fun {T'} f ↦ ⟨?_, fun hr ↦ ?_⟩⟩
    · rintro ⟨g, hg⟩ _ ⟨t, rfl⟩
      obtain ⟨v, φ, hv, h⟩ := spread y f g hg t
      exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨v, φ, h⟩, hv⟩
    · have h (t : T'.left) : ∃ (v : T.left.Opens) (φ : res T v ⟶ W), f.left t ∈ v ∧
          F.map φ.op q = F.map (resι T v).op y := by
        obtain ⟨⟨v, φ, h⟩, hv⟩ := TopologicalSpace.Opens.mem_iSup.mp (hr ⟨t, rfl⟩)
        exact ⟨v, φ, hv, h⟩
      choose v φ hv hφ using h
      let 𝒱 : T'.left.OpenCover := Scheme.Cover.mkOfCovers T'.left (fun t ↦ f.left ⁻¹ᵁ v t)
        (fun t ↦ (f.left ⁻¹ᵁ v t).ι) fun t ↦ ⟨t, ⟨t, hv t⟩, rfl⟩
      let m (t : T'.left) : res T' (f.left ⁻¹ᵁ v t) ⟶ W :=
        (Over.homMk (f.left ∣_ v t) (by
          change _ ≫ (v t).ι ≫ T.hom = (f.left ⁻¹ᵁ v t).ι ≫ T'.hom
          rw [← Category.assoc, morphismRestrict_ι, Category.assoc, Over.w]) :
          res T' (f.left ⁻¹ᵁ v t) ⟶ res T (v t)) ≫ φ t
      have hm (t : T'.left) : F.map (m t).op q = F.map (resι T' _ ≫ f).op y := by
        rw [map_comp_op, hφ, ← map_comp_op]
        exact congrArg (fun a : res T' (f.left ⁻¹ᵁ v t) ⟶ T ↦ F.map a.op y)
          (Over.OverMorphism.ext (morphismRestrict_ι _ _))
      let g : T'.left ⟶ W.left := Scheme.Cover.glueMorphisms 𝒱 (fun t ↦ (m t).left) fun t t' ↦ by
        let P : Over S := Over.mk (pullback.fst (𝒱.f t) (𝒱.f t') ≫ 𝒱.f t ≫ T'.hom)
        let a : P ⟶ res T' (f.left ⁻¹ᵁ v t) := Over.homMk (pullback.fst (𝒱.f t) (𝒱.f t')) rfl
        let b : P ⟶ res T' (f.left ⁻¹ᵁ v t') := Over.homMk (pullback.snd (𝒱.f t) (𝒱.f t')) (by
          change pullback.snd (𝒱.f t) (𝒱.f t') ≫ 𝒱.f t' ≫ T'.hom = _
          rw [← pullback.condition_assoc]
          rfl)
        have hab : a ≫ resι T' _ = b ≫ resι T' _ := Over.OverMorphism.ext pullback.condition
        refine congrArg (fun k : P ⟶ W ↦ k.left) (inj (a ≫ m t) (b ≫ m t') ?_)
        refine (map_comp_op a (m t) q).trans (Eq.trans ?_ (map_comp_op b (m t') q).symm)
        refine (congrArg _ (hm t)).trans (Eq.trans ?_ (congrArg _ (hm t')).symm)
        refine (map_comp_op _ _ y).symm.trans (Eq.trans ?_ (map_comp_op _ _ y))
        rw [← Category.assoc, hab, Category.assoc]
      have hg (t : T'.left) : (f.left ⁻¹ᵁ v t).ι ≫ g = (m t).left :=
        Scheme.Cover.ι_glueMorphisms 𝒱 _ _ t
      let g' : T' ⟶ W := Over.homMk g (Scheme.Cover.hom_ext 𝒱 _ _ fun t ↦ by
        change (f.left ⁻¹ᵁ v t).ι ≫ g ≫ W.hom = (f.left ⁻¹ᵁ v t).ι ≫ T'.hom
        exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ W.hom) (hg t)).trans
          (Over.w (m t))))
      refine ⟨g', hF.ext 𝒱 fun t ↦ ?_⟩
      have e : (Over.homMk (𝒱.f t) rfl : Over.mk (𝒱.f t ≫ T'.hom) ⟶ T') ≫ g' = m t :=
        Over.OverMorphism.ext (hg t)
      refine (map_comp_op _ g' q).symm.trans (Eq.trans ?_ (map_comp_op _ f y))
      rw [e]
      exact hm t

end SectionConjecture.OverGluing
