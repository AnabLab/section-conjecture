import SectionConjecture.Standard.PicZeroConnected
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth

/-!
# Translates of an open chart cover `Pic⁰` over an algebraically closed field

Let `k` be an algebraically closed field, `X` a `k`-scheme with a point `x`, and `D` with `P` a
representing object of the rigidified `Pic⁰` of `X` (openai/math's `PicCore.RepresentsZero`). An
*open chart* is a `k`-scheme `W` with a neutral based family `Q` on `X × W` whose classifying map
`W → Pic⁰` is an open immersion of functors (`PicZeroTranslates.IsChart`).

* `PicZeroTranslates.IsChart.smooth`: if a non-empty chart is smooth, then `D` is smooth: `D` is
  covered by the opens `W + c`, for `c ∈ D(k)`, each isomorphic to `W`.
* `PicZeroTranslates.IsChart.irreducibleSpace`: then `D` is irreducible, being connected
  (`PicZeroConnected.connectedSpace`).
* `PicZeroTranslates.IsChart.exists_finite_cover`: if `A` is a set of `k`-points of a smooth chart
  `W` that meets every non-empty open subset of `W`, then finitely many translates `W + Q_w`, for
  `w ∈ A`, cover `Pic⁰`.

The last statement is the covering step of the classical construction of the Jacobian by translates
of an open part of a symmetric power (J. S. Milne, *Jacobian Varieties*, in *Arithmetic Geometry*,
Springer 1986, §4, pp. 179–182).
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry OAI.NumberTheory.Transcendence
open OAI.AlgebraicGeometry.FunctionFieldBSD

namespace SectionConjecture.PicZeroTranslates

open PicCore

variable {k : Type} [Field k] {X : SchFT k} {x : star k ⟶ X} {D : AGp (Sp k)}
  {P : Lines X (PicCore.over D.alg)} {T U : Over (Sp k)}

/-! ### Change of the base point -/

/-- A scheme representing the `Pic⁰` of `X` rigidified at `x` also represents the `Pic⁰`
rigidified at any other point `y`, with the universal family normalized at `y`. -/
theorem _root_.OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore.RepresentsZero.rebase
    (r : RepresentsZero X x D P) (y : star k ⟶ X) :
    RepresentsZero X y D (normalize y P) where
  neutral := (neutral_normalize y P).mpr r.neutral
  based := based_normalize y P
  universal {T} L hL hy := by
    have key (f : T ⟶ PicCore.over D.alg) : specializeLine X f (normalize y P) = L ↔
        specializeLine X f P = normalize x L := by
      have hf : Based X x (specializeLine X f P) := r.based.specialize f
      rw [specialize_normalize]
      constructor
      · rintro rfl
        rw [normalize_apply y, map_sub, normalize_twist, sub_zero, hf.normalize_eq]
      · intro h
        rw [h, normalize_apply x, map_sub, normalize_twist, sub_zero, hy.normalize_eq]
    simp only [key]
    exact r.universal _ ((neutral_normalize x L).mpr hL) (based_normalize x L)
  add := by simp only [specialize_normalize, r.add, map_add]

/-! ### Constant families -/

/-- The structure map of a parameter scheme, as a map to the one-point parameter scheme. -/
abbrev toStar (T : Over (Sp k)) : T ⟶ PicCore.over (star k) :=
  Over.homMk T.hom (Category.comp_id _)

lemma comp_toStar (f : T ⟶ U) : f ≫ toStar U = toStar T := by
  ext
  exact (congrArg (f.left ≫ ·) rfl).trans (Over.w f)

/-- The constant family with value `c`. -/
def cst (X : SchFT k) (T : Over (Sp k)) : Lines X (PicCore.over (star k)) →+ Lines X T :=
  specializeLine X (toStar T)

@[simp] lemma specialize_cst (f : T ⟶ U) (c : Lines X (PicCore.over (star k))) :
    specializeLine X f (cst X U c) = cst X T c := by
  rw [cst, specializeLine_specializeLine, comp_toStar, cst]

@[simp] lemma cst_star (c : Lines X (PicCore.over (star k))) :
    cst X (PicCore.over (star k)) c = c := by
  rw [cst, show toStar (PicCore.over (star k)) = 𝟙 _ by ext; rfl, specializeLine_id]

lemma based_star (c : Lines X (PicCore.over (star k))) : Based X x c :=
  have : Unique (PicCore.over (star k)).left := inferInstanceAs (Unique (Sp k))
  based_of_unique _

lemma specialize_mem {L : Lines X U} (h : L ∈ picZero X x U) (f : T ⟶ U) :
    specializeLine X f L ∈ picZero X x T :=
  ⟨Neutral.specialize h.1 f, h.2.specialize f⟩

lemma cst_mem {c : Lines X (PicCore.over (star k))} (h : c ∈ picZero X x _) :
    cst X T c ∈ picZero X x T :=
  specialize_mem h _

/-! ### Open charts -/

/-- An open chart of the rigidified `Pic⁰` of `X`: a neutral based family `Q` on `X × W` whose
classifying map is an open immersion of functors. This is `RelPic.IsOpenChart` over a field. -/
structure IsChart (x : star k ⟶ X) (W : SchFT k) (Q : Lines X (PicCore.over W)) : Prop where
  mem : Q ∈ picZero X x _
  injective {T : Over (Sp k)} (g g' : T ⟶ PicCore.over W) :
    specializeLine X g Q = specializeLine X g' Q → g = g'
  locus {T : Over (Sp k)} (L : Lines X T) : L ∈ picZero X x T →
    ∃ V : T.left.Opens, ∀ {T' : Over (Sp k)} (f : T' ⟶ T),
      (∃ g : T' ⟶ PicCore.over W, specializeLine X g Q = specializeLine X f L) ↔
        Set.range f.left ⊆ (V : Set T.left)

variable [IsAlgClosed k] {W : SchFT k} {Q : Lines X (PicCore.over W)}

/-- A closed point of a `k`-scheme of finite type is a rational point. -/
lemma exists_star_of_isClosed (Y : SchFT k) (y : Y.X) (hy : IsClosed {y}) :
    ∃ d : star k ⟶ Y, ∀ z, d.hom z = y :=
  ⟨⟨pointOfClosedPoint Y.π y hy, pointOfClosedPoint_comp Y.π y hy⟩,
    pointOfClosedPoint_apply Y.π y hy⟩

/-- An open subset of a `k`-scheme of finite type that contains every rational point is
everything. -/
lemma opens_eq_top (Y : SchFT k) (V : Y.X.Opens)
    (h : ∀ d : star k ⟶ Y, Set.range d.hom ⊆ (V : Set Y.X)) : V = ⊤ := by
  have : JacobsonSpace Y.X := LocallyOfFiniteType.jacobsonSpace Y.π
  by_contra hV
  obtain ⟨y, hy, hc⟩ : ((V : Set Y.X)ᶜ ∩ closedPoints Y.X).Nonempty := by
    apply nonempty_inter_closedPoints
    · rw [Set.nonempty_compl]
      exact fun h' ↦ hV (TopologicalSpace.Opens.ext h')
    · exact V.isOpen.isClosed_compl.isLocallyClosed
  obtain ⟨d, hd⟩ := exists_star_of_isClosed Y y hc
  exact hy (h d ⟨(⊥ : PrimeSpectrum k), hd _⟩)

/-- A non-empty open subset of a `k`-scheme of finite type contains a rational point. -/
lemma exists_star_mem (Y : SchFT k) (V : Y.X.Opens) (h : (V : Set Y.X).Nonempty) :
    ∃ d : star k ⟶ Y, Set.range d.hom ⊆ (V : Set Y.X) := by
  have : JacobsonSpace Y.X := LocallyOfFiniteType.jacobsonSpace Y.π
  obtain ⟨y, hy, hc⟩ := nonempty_inter_closedPoints h V.isOpen.isLocallyClosed
  obtain ⟨d, hd⟩ := exists_star_of_isClosed Y y hc
  refine ⟨d, ?_⟩
  rintro _ ⟨z, rfl⟩
  exact (hd z).symm ▸ hy

namespace IsChart

variable (hc : IsChart x W Q) (r : RepresentsZero X x D P)
include hc r

omit [IsAlgClosed k] in
/-- For `c ∈ Pic⁰(X)`, the map `W → D` that classifies `Q + c` is an open immersion, and its
image is the locus where `P - c` comes from `W`. -/
theorem exists_openImmersion {c : Lines X (PicCore.over (star k))} (h : c ∈ picZero X x _) :
    ∃ q : PicCore.over W ⟶ PicCore.over D.alg, IsOpenImmersion q.left ∧
      specializeLine X q P = Q + cst X _ c ∧
      ∀ {T : Over (Sp k)} (f : T ⟶ PicCore.over D.alg),
        (∃ g : T ⟶ PicCore.over W, specializeLine X g Q = specializeLine X f P - cst X T c) ↔
          Set.range f.left ⊆ Set.range q.left := by
  have hP : P ∈ picZero X x _ := ⟨r.neutral, r.based⟩
  obtain ⟨V, hV⟩ := hc.locus (P - cst X _ c) (sub_mem hP (cst_mem h))
  simp only [map_sub, specialize_cst] at hV
  -- the open subscheme and its map to `W`
  let V' : Over (Sp k) := Over.mk (V.ι ≫ D.alg.π)
  let j : V' ⟶ PicCore.over D.alg := Over.homMk V.ι
  obtain ⟨g, hg⟩ := (hV j).mpr (by
    show Set.range V.ι ⊆ _
    rw [Scheme.Opens.range_ι])
  -- the map from `W` that classifies `Q + c`
  have hQc : Q + cst X _ c ∈ picZero X x (PicCore.over W) := add_mem hc.mem (cst_mem h)
  obtain ⟨q, hq, -⟩ := r.universal _ hQc.1 hQc.2
  have hqV : Set.range q.left ⊆ Set.range V.ι := by
    rw [Scheme.Opens.range_ι]
    exact (hV q).mp ⟨𝟙 _, by rw [specializeLine_id, hq, add_sub_cancel_right]⟩
  let q' : PicCore.over W ⟶ V' := Over.homMk (IsOpenImmersion.lift V.ι q.left hqV) (by
    show _ ≫ V.ι ≫ D.alg.π = _
    rw [IsOpenImmersion.lift_fac_assoc]
    exact Over.w q)
  have hq' : q' ≫ j = q := by
    ext : 1
    exact IsOpenImmersion.lift_fac V.ι q.left hqV
  have h₁ : q' ≫ g = 𝟙 _ := by
    apply hc.injective
    rw [← specializeLine_specializeLine, hg, map_sub, specialize_cst,
      specializeLine_specializeLine, hq', hq, add_sub_cancel_right, specializeLine_id]
  have h₂ : g ≫ q' = 𝟙 _ := by
    have hj : g ≫ q = j := by
      have hm : specializeLine X j P ∈ picZero X x V' := specialize_mem hP _
      refine (r.universal _ hm.1 hm.2).unique ?_ rfl
      rw [← specializeLine_specializeLine, hq, map_add, hg, specialize_cst, sub_add_cancel]
    have e : (g ≫ q') ≫ j = 𝟙 _ ≫ j := by rw [Category.assoc, hq', hj, Category.id_comp]
    ext : 1
    exact (cancel_mono V.ι).mp (congrArg CommaMorphism.left e)
  have : IsIso q'.left := ⟨g.left, congrArg CommaMorphism.left h₁, congrArg CommaMorphism.left h₂⟩
  have hql : q'.left ≫ V.ι = q.left := congrArg CommaMorphism.left hq'
  have hr : Set.range q.left = (V : Set (PicCore.over D.alg).left) := by
    refine (hqV.trans (Scheme.Opens.range_ι V).le).antisymm fun y hy ↦ ?_
    refine ⟨g.left ⟨y, hy⟩, ?_⟩
    have e : g.left ≫ q.left = V.ι := by
      rw [← hql, ← Category.assoc]
      exact (congrArg (· ≫ V.ι) (congrArg CommaMorphism.left h₂)).trans (Category.id_comp _)
    exact (Scheme.Hom.comp_apply _ _ _).symm.trans (congrArg (fun a : V.toScheme ⟶ _ ↦ a ⟨y, hy⟩) e)
  refine ⟨q, ?_, hq, fun f ↦ ?_⟩
  · rw [← hql]
    infer_instance
  · rw [hr]
    exact hV f

omit [IsAlgClosed k] in
/-- The difference of the classes of a point of `D` and a point of `W`. -/
lemma sub_mem_star (d : star k ⟶ D.alg) (w : star k ⟶ W) :
    specializeLine X (toOver d) P - specializeLine X (toOver w) Q ∈ picZero X x _ :=
  sub_mem (specialize_mem ⟨r.neutral, r.based⟩ _) (specialize_mem hc.mem _)

/-- **`Pic⁰` is smooth if it has a non-empty smooth open chart.** -/
theorem smooth [Smooth W.π] [Nonempty W.X] : Smooth D.alg.π := by
  obtain ⟨w₀, -⟩ := exists_star_mem W ⊤ (by simp)
  let G : D.alg.X.Opens := ⟨{d | D.alg.π.SmoothAt d}, isOpen_iff_mem_nhds.mpr
    fun d hd ↦ Scheme.Hom.SmoothAt.eventually hd⟩
  have hG : G = ⊤ := opens_eq_top D.alg G fun d ↦ by
    -- translate the chart so that it contains `d`
    obtain ⟨q, hqo, -, hq⟩ := hc.exists_openImmersion r (hc.sub_mem_star r d w₀)
    have hd := (hq (toOver d)).mp ⟨toOver w₀, by simp⟩
    refine hd.trans ?_
    rintro _ ⟨w, rfl⟩
    have hw : q.left ≫ D.alg.π = W.π := Over.w q
    exact Scheme.Hom.SmoothAt.of_open (hw.symm ▸ W.π.smoothAt w)
  rw [Scheme.Hom.smooth_iff_forall_smoothAt]
  intro d
  exact hG.ge (Set.mem_univ d)

/-- **`Pic⁰` is integral if it has a non-empty smooth open chart**: it is smooth and
connected. -/
theorem isIntegral [Smooth W.π] [Nonempty W.X] : IsIntegral D.alg.X := by
  have := hc.smooth r
  have := PicZeroConnected.connectedSpace r
  exact D.alg.π.isIntegral_of_smooth

/-- A non-empty smooth open chart is integral. -/
theorem isIntegral_chart [Smooth W.π] [Nonempty W.X] : IsIntegral W.X := by
  have : AlgebraicGeometry.IsIntegral (PicCore.over D.alg).left := hc.isIntegral r
  obtain ⟨q, hq, -⟩ := hc.exists_openImmersion r (zero_mem _)
  have : Nonempty (PicCore.over W).left := ‹Nonempty W.X›
  exact isIntegral_of_isOpenImmersion q.left

/-- Every point of `D` lies in a translate of `W` by a point of `A`: for `d ∈ D(k)` there is a
`w ∈ A` such that `P_d - Q_w` comes from `W`. -/
theorem exists_mem_translate [Smooth W.π] [Nonempty W.X] {A : Set (star k ⟶ W)}
    (hA : ∀ O : W.X.Opens, (O : Set W.X).Nonempty →
      ∃ w ∈ A, Set.range w.hom ⊆ (O : Set W.X)) (d : star k ⟶ D.alg) :
    ∃ w ∈ A, ∃ g : PicCore.over (star k) ⟶ PicCore.over W, specializeLine X g Q =
      specializeLine X (toOver d) P - specializeLine X (toOver w) Q := by
  have hP : P ∈ picZero X x _ := ⟨r.neutral, r.based⟩
  have : AlgebraicGeometry.IsIntegral (PicCore.over D.alg).left := hc.isIntegral r
  obtain ⟨w₀, -⟩ := exists_star_mem W ⊤ (by simp)
  -- the locus `F` of the `a ∈ D` such that `d - a` comes from `W`
  obtain ⟨F, hF⟩ := hc.locus (cst X _ (specializeLine X (toOver d) P) - P)
    (sub_mem (cst_mem (specialize_mem hP _)) hP)
  simp only [map_sub, specialize_cst] at hF
  -- it is not empty
  have hFne : (F : Set (PicCore.over D.alg).left).Nonempty := by
    have hm := hc.sub_mem_star r d w₀
    obtain ⟨a, ha, -⟩ := r.universal _ hm.1 hm.2
    have h := (hF a).mp ⟨toOver w₀, by rw [ha, cst_star, sub_sub_cancel]⟩
    exact ⟨_, h ⟨(⊥ : PrimeSpectrum k), rfl⟩⟩
  -- so it meets the image of `W`, as `D` is irreducible
  obtain ⟨q, hqo, hqP, -⟩ := hc.exists_openImmersion r (zero_mem _)
  rw [map_zero, add_zero] at hqP
  have hne : ((q.left ⁻¹ᵁ F : W.X.Opens) : Set W.X).Nonempty := by
    have hU : (Set.range q.left).Nonempty := ⟨_, ⟨(‹Nonempty W.X›.some : W.X), rfl⟩⟩
    obtain ⟨_, ⟨w, rfl⟩, hw⟩ := nonempty_preirreducible_inter
      (IsOpenImmersion.isOpen_range q.left) F.isOpen hU hFne
    exact ⟨w, hw⟩
  obtain ⟨w, hwA, hw⟩ := hA _ hne
  refine ⟨w, hwA, ?_⟩
  obtain ⟨g, hg⟩ := (hF (toOver w ≫ q)).mpr (by
    rintro _ ⟨z, rfl⟩
    exact hw ⟨z, rfl⟩)
  exact ⟨g, by rw [hg, cst_star, ← specializeLine_specializeLine, hqP]⟩

/-- **Finitely many translates of an open chart cover `Pic⁰`.** Let `W` be a non-empty smooth open
chart of `Pic⁰` and `A` a set of rational points of `W` that meets every non-empty open subset of
`W`. Then there are finitely many `w ∈ A` such that for every neutral based family `L` on `X × T`
and every `t ∈ T`, the restriction of `L - Q_w` to `t` comes from `W` for one of them. -/
theorem exists_finite_cover [Smooth W.π] [Nonempty W.X] {A : Set (star k ⟶ W)}
    (hA : ∀ O : W.X.Opens, (O : Set W.X).Nonempty →
      ∃ w ∈ A, Set.range w.hom ⊆ (O : Set W.X)) :
    ∃ F : Set (star k ⟶ W), F.Finite ∧ F ⊆ A ∧
      ∀ {T : Over (Sp k)} (L : Lines X T), L ∈ picZero X x T → ∀ t : T.left, ∃ w ∈ F,
        ∀ {T' : Over (Sp k)} (f : T' ⟶ T), Set.range f.left ⊆ {t} →
          ∃ g : T' ⟶ PicCore.over W, specializeLine X g Q =
            specializeLine X f (L - cst X T (specializeLine X (toOver w) Q)) := by
  -- the open subset of `D` covered by the translate by `w`
  choose q hqo hqP hq using fun w : A ↦
    hc.exists_openImmersion r (specialize_mem hc.mem (toOver w.1))
  let E (w : A) : D.alg.X.Opens := (q w).left.opensRange
  have hE : ⨆ w, E w = ⊤ := opens_eq_top _ _ fun d ↦ by
    obtain ⟨w, hwA, g, hg⟩ := hc.exists_mem_translate r hA d
    refine ((hq ⟨w, hwA⟩ (toOver d)).mp ⟨g, by rw [hg, cst_star]⟩).trans ?_
    exact le_iSup E ⟨w, hwA⟩
  have : CompactSpace D.alg.X := QuasiCompact.compactSpace_of_compactSpace D.alg.π
  obtain ⟨I, hI⟩ := isCompact_univ.elim_finite_subcover
    (fun w ↦ (E w : Set D.alg.X))
    (fun w ↦ (E w).isOpen) (by
      rw [← TopologicalSpace.Opens.coe_iSup, hE]
      rfl)
  refine ⟨Subtype.val '' (I : Set A), I.finite_toSet.image _, by simp, fun {T} L hL t ↦ ?_⟩
  obtain ⟨a, ha, -⟩ := r.universal L hL.1 hL.2
  obtain ⟨w, hwI, hw⟩ := Set.mem_iUnion₂.mp (hI (Set.mem_univ (a.left t)))
  refine ⟨w.1, ⟨w, hwI, rfl⟩, fun f hf ↦ ?_⟩
  obtain ⟨g, hg⟩ := (hq w (f ≫ a)).mpr (by
    rintro _ ⟨z, rfl⟩
    have hz : f.left z = t := hf ⟨z, rfl⟩
    rw [Over.comp_left, Scheme.Hom.comp_apply, hz]
    exact hw)
  exact ⟨g, by rw [hg, map_sub, specialize_cst, ← specializeLine_specializeLine, ha]⟩

end IsChart

end SectionConjecture.PicZeroTranslates
