import Mathlib.AlgebraicGeometry.Sites.Representability
import SectionConjecture.Standard.GenericFibreDimension
import SectionConjecture.Standard.NoetherianValuativeCriterion
import SectionConjecture.Standard.PicSeparated
import SectionConjecture.Standard.RelativePicTranslates
import SectionConjecture.Standard.RelativePicChart
import SectionConjecture.Standard.RelativePic.Functions
import SectionConjecture.Standard.RelativePicYoneda
import OAI.NumberTheory.Transcendence.PeriodRelations.Picard.Moduli.Families

/-!
# The relative `Pic⁰` of a curve whose special fibre has abelian `Pic⁰`

This file reduces the representability of the relative rigidified `Pic⁰` (P1 of #1937) for a
curve `𝒳` over a strictly henselian discrete valuation ring `R` whose special fibre `X_s` is
reduced and satisfies `h¹(𝒪_{X_s}) = Σ_v h¹(𝒪_{C_v})`, where `C_v` are the normalizations of its
components (`RelPic.exists_representsZero_of_h1_eq`). This is the case S1 (#1977) needs, and
a smooth special fibre is the case of #1937.

Under this hypothesis `Pic⁰(X_s)` is an abelian variety, and the construction of S. Bosch,
W. Lütkebohmert, M. Raynaud, *Néron Models*, Springer 1990, §9.3, needs no birational group law:
`Pic⁰` is glued from translates of one open subfunctor. The pieces:

* (a) `RelPic.isZariskiSheaf`: families glue along open covers of the parameter scheme;
* (b) `RelPic.exists_isOpenChart`: an open part `W` of the symmetric power of the smooth locus
  maps by an open immersion of functors to `Pic⁰` (`RelPic.IsOpenChart`), proved from the pieces
  in `RelativePicChart.lean`;
* (c) `RelPic.IsOpenChart.exists_translate`: translates of such a chart by finitely many of its
  own `R`-points cover `Pic⁰`;
* (d) `RelPic.isSeparatedFunctor`: the functor is separated;
* (e) `ReducedCurve.exists_representsZero`: `Pic⁰(X_s)` is represented, over the residue field;
* the gluing, `RelPic.exists_representsZero_of_isCoveredBy`: a Zariski sheaf covered by finitely
  many open charts and separated is represented (Mathlib's
  `AlgebraicGeometry.Scheme.LocalRepresentability.isRepresentable`, The Stacks Project, Tag 01JJ,
  for sheaves on all schemes).

Over the generic fibre `Pic⁰` is represented by openai/math's `PicCore.Picard.exists_rep`.
`RelPic.exists_representsZero_of_h1_eq` is proved from these.
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry OAI.NumberTheory.Transcendence
open OAI.AlgebraicGeometry.FunctionFieldBSD

namespace SectionConjecture.ReducedCurve

variable {κ : Type} [Field κ] {X : SchFT κ} {V : Type} [Fintype V] {C : V → SmoothProjCurve κ}

/-- **Standard result.** (Piece (e) of `RelPic.exists_representsZero_of_h1_eq`.) Let `X` be a
reduced connected proper curve over an algebraically closed field `κ`, with normalizations
`ν_v : C_v → X` of its components, such that `h¹(𝒪_X) = Σ_v h¹(𝒪_{C_v})`, and `x` a point of
`X`. Then the rigidified `Pic⁰` of `X` is represented (`PicCore.RepresentsZero`); with
`ReducedCurve.exists_picZero_splitting` the representing group is `∏_v Pic⁰(C_v)`.

Proof in the literature. Let `D_v` with `P_v` represent `Pic⁰(C_v)`, rigidified at a point `y_v`
(openai/math's `PicCore.Picard.exists_rep`), and `ν = ⊔_v ν_v`. Since
`h¹(𝒪_X) − Σ_v h¹(𝒪_{C_v}) = Σ_p δ_p − (#V − 1)`, the equality means that each singular point `p`
has `δ_p = r_p − 1` for its number `r_p` of branches, with the branches on different components,
and that the graph of components and singular points is a tree. Then `ν_* 𝒪^× / 𝒪^×` is
`𝔾_m^{r_p} / 𝔾_m` at `p`, and the sequence `1 → 𝒪^× → ν_* 𝒪^× → ν_* 𝒪^× / 𝒪^× → 1` on `X × T`
shows that pullback along the `ν_v` identifies neutral based families on `X × T` with tuples of
neutral based families on the `C_v × T`. So `∏_v D_v` represents `Pic⁰(X)`, with the universal
family glued from the `P_v` at the singular points. S. Bosch, W. Lütkebohmert, M. Raynaud,
*Néron Models*, Springer 1990, §9.2, Proposition 9 and Corollary 11 (over a field, for the sheaf
`Pic⁰`); roed-math on #1937. The statement holds without the hypothesis on `h¹`:
`Pic_{X/κ}` is represented by a scheme locally of finite type (BLR 8.2/3, p. 211, Murre and
Oort), which is the rigidified functor since `X(κ) ≠ ∅` and `H⁰(𝒪_X) = κ` (BLR 8.1/4, p. 204), and
its identity component `Pic⁰_{X/κ}`, whose points are the algebraically trivial classes, is an
open and closed group subscheme of finite type (S. L. Kleiman, *The Picard scheme*, in
*Fundamental Algebraic Geometry*, AMS 2005, Proposition 9.5.3).
Searched Mathlib, TauCeti and openai/math: openai/math represents `Pic⁰` of geometrically
integral projective curves only (`PicCore.Picard.exists_rep`). -/
theorem exists_representsZero [IsAlgClosed κ] [IsProper X.π] [IsReduced X.X] [ConnectedSpace X.X]
    (hd : topologicalKrullDim X.X = 1) (ν : ∀ v, (C v).toSFT ⟶ X) (hν : IsNormalization ν)
    (hh : h1 X = ∑ v, h1 (C v).toSFT) (x : PicCore.star κ ⟶ X) :
    ∃ (D : AGp (Sp κ)) (P : PicCore.Lines X (PicCore.over D.alg)),
      PicCore.RepresentsZero X x D P := by
  exact (isTree hd hν hh).exists_representsZero x (fun v ↦ (exists_star (C v)).some)

end SectionConjecture.ReducedCurve

namespace SectionConjecture.RelPic

section Charts

variable {S : Scheme.{0}} (𝒳 : SFT S) (s : SFT.base S ⟶ 𝒳)

/-- The inclusion `V ⊓ V' ⊆ V` of open subschemes of a parameter scheme. -/
abbrev restrictToInfLeft (T : Over S) (V V' : T.left.Opens) :
    restrictTo T (V ⊓ V') ⟶ restrictTo T V :=
  Over.homMk (T.left.homOfLE inf_le_left) (by simp)

/-- The inclusion `V ⊓ V' ⊆ V'` of open subschemes of a parameter scheme. -/
abbrev restrictToInfRight (T : Over S) (V V' : T.left.Opens) :
    restrictTo T (V ⊓ V') ⟶ restrictTo T V' :=
  Over.homMk (T.left.homOfLE inf_le_right) (by simp)

/-- **The rigidified `Pic⁰` is a Zariski sheaf**: neutral based families on the members of an open
cover of a parameter scheme that agree on the overlaps come from a unique neutral based family. -/
def IsZariskiSheaf : Prop :=
  ∀ {T : Over S} {ι : Type} (U : ι → T.left.Opens), ⨆ i, U i = ⊤ →
    ∀ L : ∀ i, Lines 𝒳 (restrictTo T (U i)), (∀ i, Neutral 𝒳 (L i)) → (∀ i, Based 𝒳 s (L i)) →
    (∀ i j, specializeLine 𝒳 (restrictToInfLeft T (U i) (U j)) (L i) =
      specializeLine 𝒳 (restrictToInfRight T (U i) (U j)) (L j)) →
    ∃! M : Lines 𝒳 T, Neutral 𝒳 M ∧ Based 𝒳 s M ∧
      ∀ i, specializeLine 𝒳 (restrictToι T (U i)) M = L i

/-- The generic point `Spec Frac(V) → Spec V` of a discrete valuation ring `V` over `S`, as a map
of parameter schemes. -/
abbrev genericOver {V : Type} [CommRing V] [IsDomain V] (f : Spec (.of V) ⟶ S) :
    Over.mk (Spec.map (CommRingCat.ofHom (algebraMap V (FractionRing V))) ≫ f) ⟶ Over.mk f :=
  Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap V (FractionRing V)))) rfl

/-- **The valuative criterion of separatedness** for the rigidified `Pic⁰`: two neutral based
families over a discrete valuation ring that agree over its fraction field are equal. -/
def IsSeparatedFunctor : Prop :=
  ∀ {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] (f : Spec (.of V) ⟶ S)
    {L M : Lines 𝒳 (Over.mk f)}, Neutral 𝒳 L → Neutral 𝒳 M → Based 𝒳 s L → Based 𝒳 s M →
    specializeLine 𝒳 (genericOver f) L = specializeLine 𝒳 (genericOver f) M → L = M

/-- **Charts that cover the rigidified `Pic⁰`**: near every point of the parameter scheme, every
neutral based family is the pullback of one of the families `Q i` on `𝒳 ×_S W i`. -/
def IsCoveredBy {I : Type} (W : I → SFT S) (Q : ∀ i, Lines 𝒳 (RelPic.over (W i))) : Prop :=
  ∀ {T : Over S} (L : Lines 𝒳 T), Neutral 𝒳 L → Based 𝒳 s L → ∀ t : T.left,
    ∃ (i : I) (V : T.left.Opens) (g : restrictTo T V ⟶ RelPic.over (W i)),
      t ∈ V ∧ specializeLine 𝒳 g (Q i) = specializeLine 𝒳 (restrictToι T V) L

variable {𝒳 s}

@[reassoc (attr := simp)] lemma comp_toBaseOver {T T' : Over S} (f : T ⟶ T') :
    f ≫ toBaseOver T' = toBaseOver T := by
  ext
  simp

lemma Neutral.add {T : Over S} {L M : Lines 𝒳 T} (hL : Neutral 𝒳 L) (hM : Neutral 𝒳 M) :
    Neutral 𝒳 (L + M) := by
  intro K _ _ i t
  rw [map_add]
  exact (hL i t).add (hM i t)

lemma Neutral.neg {T : Over S} {L : Lines 𝒳 T} (hL : Neutral 𝒳 L) : Neutral 𝒳 (-L) := by
  intro K _ _ i t
  rw [map_neg]
  exact (hL i t).neg

lemma Neutral.sub {T : Over S} {L M : Lines 𝒳 T} (hL : Neutral 𝒳 L) (hM : Neutral 𝒳 M) :
    Neutral 𝒳 (L - M) := by
  rw [sub_eq_add_neg]
  exact Neutral.add hL (Neutral.neg hM)

/-- The translate of an open chart by a neutral based family on the base is an open chart. -/
lemma IsOpenChart.translate {W : SFT S} {Q : Lines 𝒳 (RelPic.over W)} (hc : IsOpenChart 𝒳 s W Q)
    {a : Lines 𝒳 (RelPic.over (SFT.base S))} (ha : Neutral 𝒳 a) (has : Based 𝒳 s a) :
    IsOpenChart 𝒳 s W (Q + specializeLine 𝒳 (toBaseOver _) a) where
  neutral := Neutral.add hc.neutral (Neutral.specialize _ ha _)
  based := by
    have h₁ : atBase 𝒳 s Q = 0 := hc.based
    have h₂ : atBase 𝒳 s (specializeLine 𝒳 (toBaseOver (RelPic.over W)) a) = 0 :=
      Based.specialize _ _ _ has
    show atBase 𝒳 s _ = 0
    rw [map_add, h₁, h₂, add_zero]
  injective g g' h := hc.injective g g' (by
    simpa only [map_add, specializeLine_specializeLine, comp_toBaseOver, add_left_inj] using h)
  locus {T} L hL hLs := by
    have h₂ : atBase 𝒳 s (specializeLine 𝒳 (toBaseOver T) a) = 0 := Based.specialize _ _ _ has
    obtain ⟨V, hV⟩ := hc.locus (L - specializeLine 𝒳 (toBaseOver T) a)
      (Neutral.sub hL (Neutral.specialize _ ha _)) (by
        show atBase 𝒳 s _ = 0
        rw [map_sub, h₂, sub_zero]
        exact hLs)
    refine ⟨V, fun {T'} f ↦ ?_⟩
    rw [← hV f]
    simp only [map_add, map_sub, specializeLine_specializeLine, comp_toBaseOver,
      eq_sub_iff_add_eq]

end Charts

section Descent

/- The normalized transition maps follow the argument of openai/math’s
`PeriodRelations.Picard.Moduli.Families`. Here the family is over an arbitrary scheme.
Universal constancy of functions replaces the argument for a fixed curve over a field. -/

open OAI.NumberTheory.Transcendence.PeriodRelations.Picard.Moduli

/-- Neutrality is detected by restrictions, since each geometric point factors
through a member of the cover. -/
theorem neutral_of_cover {S : Scheme.{0}} (𝒳 : SFT S) {T : Over S} {ι : Type}
    (U : ι → T.left.Opens) (hU : ⨆ i, U i = ⊤) (M : Lines 𝒳 T)
    (hM : ∀ i, Neutral 𝒳 (specializeLine 𝒳 (restrictToι T (U i)) M)) : Neutral 𝒳 M := by
  intro K _ _ i t
  let x : Sp K := IsLocalRing.closedPoint K
  obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.mp
    (show t.left x ∈ ⨆ i, U i from hU.symm ▸ show t.left x ∈ (⊤ : T.left.Opens) from trivial)
  have hr : Set.range t.left ⊆ Set.range (U j).ι := by
    rw [(U j).range_ι]
    rintro _ ⟨z, rfl⟩
    rwa [show z = x from Subsingleton.elim (α := Sp K) z x]
  let g : Over.mk i ⟶ restrictTo T (U j) :=
    Over.homMk (IsOpenImmersion.lift (U j).ι t.left hr)
      (by change _ ≫ (U j).ι ≫ T.hom = _; rw [← Category.assoc, IsOpenImmersion.lift_fac, Over.w])
  have hg : g ≫ restrictToι T (U j) = t := by
    ext1
    exact IsOpenImmersion.lift_fac _ _ _
  have hn := hM j i g
  rwa [specializeLine_specializeLine, hg] at hn

variable {S : Scheme.{0}} (𝒳 : SFT S) (s : SFT.base S ⟶ 𝒳)

private abbrev Total (T : Over S) := pullback 𝒳.π T.hom

private theorem changeParam_pullback {T U : Over S} (f : T ⟶ U) :
    IsPullback (changeParam 𝒳 f) (pullback.snd 𝒳.π T.hom)
      (pullback.snd 𝒳.π U.hom) f.left := by
  refine IsPullback.of_right ?_ (changeParam_snd 𝒳 f) (IsPullback.of_hasPullback 𝒳.π U.hom)
  simpa only [changeParam_fst, Over.w] using IsPullback.of_hasPullback 𝒳.π T.hom

private instance changeParam_open {T U : Over S} (f : T ⟶ U)
    [IsOpenImmersion f.left] : IsOpenImmersion (changeParam 𝒳 f) :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion) (changeParam_pullback 𝒳 f).flip
    inferInstance

private theorem changeParam_mem_range {T U : Over S} (f : T ⟶ U) (x : Total 𝒳 U) :
    x ∈ Set.range (changeParam 𝒳 f) ↔ pullback.snd 𝒳.π U.hom x ∈ Set.range f.left := by
  constructor
  · rintro ⟨y, rfl⟩
    rw [← Scheme.Hom.comp_apply, changeParam_snd]
    exact ⟨_, rfl⟩
  · rintro ⟨y, hy⟩
    obtain ⟨z, rfl, -⟩ := Scheme.exists_preimage_of_isPullback (changeParam_pullback 𝒳 f)
      x y hy.symm
    exact ⟨z, rfl⟩

private theorem changeParam_comp {T U V : Over S} (f : T ⟶ U) (g : U ⟶ V) :
    changeParam 𝒳 (f ≫ g) = changeParam 𝒳 f ≫ changeParam 𝒳 g :=
  pullback.hom_ext (by simp) (by simp [Category.assoc])

private theorem sliceLeft_changeParam {T U : Over S} (f : T ⟶ U) :
    sliceLeft 𝒳 s T ≫ changeParam 𝒳 f = f.left ≫ sliceLeft 𝒳 s U :=
  pullback.hom_ext (by simp) (by simp)

private theorem based_line_rep {T : Over S} (p : Lines 𝒳 T) (hp : Based 𝒳 s p) :
    ∃ L : (Total 𝒳 T).Line, (Total 𝒳 T).pic L = p ∧ (sliceLeft 𝒳 s T).lineMap L = 1 := by
  obtain ⟨L, rfl⟩ := (Total 𝒳 T).pic_surjective p
  let D := (sliceLeft 𝒳 s T).lineMap L
  have hD : T.left.pic D = 0 := hp
  refine ⟨L / (pullback.snd 𝒳.π T.hom).lineMap D, ?_, ?_⟩
  · rw [Scheme.pic_div, ← Scheme.Hom.picMap_pic, hD, map_zero, sub_zero]
  · rw [map_div, ← line_comp, sliceLeft_snd, line_id]
    exact div_self' D

private structure NormalizedArrow {T : Over S} (L M : (Total 𝒳 T).Line)
    (u : (Total 𝒳 T).Rawˣ) : Prop where
  eqn : (Total 𝒳 T).principalLine u * L = M
  norm : unit (sliceLeft 𝒳 s T) u = 1

variable {𝒳 s}

private theorem normalizedArrow_exists {T : Over S} {L M : (Total 𝒳 T).Line}
    (hL : (sliceLeft 𝒳 s T).lineMap L = 1) (hM : (sliceLeft 𝒳 s T).lineMap M = 1)
    (he : (Total 𝒳 T).pic L = (Total 𝒳 T).pic M) :
    ∃ u, NormalizedArrow 𝒳 s L M u := by
  obtain ⟨u, hu⟩ := LineBundle.isomorphic_iff.mp ((Scheme.pic_eq _).mp he)
  have heq := congrArg ((sliceLeft 𝒳 s T).lineMap) hu
  rw [map_mul, hL, hM, mul_one] at heq
  have hbase := (principal_unit (sliceLeft 𝒳 s T) u).trans heq
  let v := unit (pullback.snd 𝒳.π T.hom) (unit (sliceLeft 𝒳 s T) u)
  have hv : (Total 𝒳 T).principalLine v = 1 := by
    rw [show (Total 𝒳 T).principalLine v =
      (pullback.snd 𝒳.π T.hom).lineMap
        (T.left.principalLine (unit (sliceLeft 𝒳 s T) u)) from principal_unit _ _,
      hbase, map_one]
  have hσ : unit (sliceLeft 𝒳 s T) v = unit (sliceLeft 𝒳 s T) u := by
    change unit (sliceLeft 𝒳 s T) (unit (pullback.snd 𝒳.π T.hom) _) = _
    rw [← unit_comp, sliceLeft_snd, unit_id]
  exact ⟨u / v, ⟨by rw [map_div, hv, div_one, hu], by rw [map_div, hσ, div_self']⟩⟩

private theorem NormalizedArrow.trans {T : Over S} {L M N : (Total 𝒳 T).Line} {u v}
    (h : NormalizedArrow 𝒳 s L M u) (h' : NormalizedArrow 𝒳 s M N v) :
    NormalizedArrow 𝒳 s L N (v * u) :=
  ⟨by rw [map_mul, mul_assoc, h.eqn, h'.eqn], by rw [map_mul, h.norm, h'.norm, one_mul]⟩

private theorem NormalizedArrow.pull {T U : Over S} {L M : (Total 𝒳 U).Line} {u}
    (h : NormalizedArrow 𝒳 s L M u) (f : T ⟶ U) :
    NormalizedArrow 𝒳 s ((changeParam 𝒳 f).lineMap L) ((changeParam 𝒳 f).lineMap M)
      (unit (changeParam 𝒳 f) u) :=
  ⟨by rw [principal_unit, ← map_mul, h.eqn],
    by rw [← unit_comp, sliceLeft_changeParam, unit_comp, h.norm, map_one]⟩

private theorem exists_raw_pull_of_reg {T Y : Scheme.{0}} (π : Y ⟶ T) [IsIso π.appTop]
    (w : Y.Raw) (hw : Y.RegOn Set.univ w) : ∃ v : T.Raw, π.rawMap v = w := by
  obtain ⟨b, hb⟩ := Y.globalRawEquiv.surjective (⟨w, hw⟩ : Y.regOnSubring Set.univ)
  obtain ⟨a, ha⟩ := (ConcreteCategory.bijective_of_isIso π.appTop).surjective b
  refine ⟨T.toSpecΓ.spCoord a, ?_⟩
  rw [← Scheme.Hom.comp_spCoord, Scheme.toSpecΓ_naturality]
  change (Y.toSpecΓ ≫ Sp.map π.appTop.hom).spCoord a = w
  rw [Scheme.Hom.spCoord_comp_map]
  exact (congrArg (fun r ↦ Y.toSpecΓ.spCoord r) ha).trans (congrArg Subtype.val hb)

private theorem NormalizedArrow.uniq {T : Over S} [IsIso (pullback.snd 𝒳.π T.hom).appTop]
    {L M : (Total 𝒳 T).Line} {u v}
    (h : NormalizedArrow 𝒳 s L M u) (h' : NormalizedArrow 𝒳 s L M v) : u = v := by
  have heq := mul_right_cancel (h.eqn.trans h'.eqn.symm)
  let w := u / v
  have hw : (Total 𝒳 T).principalLine w = 1 := by
    change (Total 𝒳 T).principalLine (u / v) = 1
    rw [map_div, heq, div_self']
  have hrw : (1 : (Total 𝒳 T).Line).Reg w.val := hw ▸ Scheme.reg_principalLine _ w
  obtain ⟨a, ha⟩ := exists_raw_pull_of_reg (pullback.snd 𝒳.π T.hom) w.val
    (fun x _ ↦ (hrw x).scheme)
  have hunit : unit (sliceLeft 𝒳 s T) w = 1 := by
    change unit (sliceLeft 𝒳 s T) (u / v) = 1
    rw [map_div, h.norm, h'.norm, div_self']
  have ha' := congrArg (sliceLeft 𝒳 s T).rawMap ha
  rw [← raw_comp, sliceLeft_snd, Scheme.Hom.id_rawMap, ← unit_val, hunit] at ha'
  apply div_eq_one.mp
  apply Units.ext
  change a = 1 at ha'
  rw [← ha, ha', map_one]
  rfl

private abbrev openInclusion {T : Over S} {V W : T.left.Opens} (h : V ≤ W) :
    restrictTo T V ⟶ restrictTo T W :=
  Over.homMk (T.left.homOfLE h) (by simp)

private instance changeParam_restrictTo_open {T : Over S} (V : T.left.Opens) :
    IsOpenImmersion (changeParam 𝒳 (restrictToι T V)) := by
  let : IsOpenImmersion (restrictToι T V).left := by
    change IsOpenImmersion V.ι
    infer_instance
  exact changeParam_open 𝒳 _

private theorem openInclusion_comp {T : Over S} {U V W : T.left.Opens} (h : U ≤ V) (h' : V ≤ W) :
    openInclusion (T := T) h ≫ openInclusion h' = openInclusion (h.trans h') := by
  ext : 1
  simp

private theorem openInclusion_comp_ι {T : Over S} {V W : T.left.Opens} (h : V ≤ W) :
    openInclusion (T := T) h ≫ restrictToι T W = restrictToι T V := by
  ext : 1
  simp

private theorem changeParam_mem_open {T : Over S} (V : T.left.Opens) (x : Total 𝒳 T) :
    x ∈ Set.range (changeParam 𝒳 (restrictToι T V)) ↔ pullback.snd 𝒳.π T.hom x ∈ V := by
  rw [changeParam_mem_range, show Set.range (restrictToι T V).left = V from V.range_ι]
  rfl

private theorem pull_overlap_arrow {T : Over S} {U V W : T.left.Opens}
    {L : (Total 𝒳 (restrictTo T U)).Line} {M : (Total 𝒳 (restrictTo T V)).Line} {u}
    (h : NormalizedArrow 𝒳 s
      ((changeParam 𝒳 (restrictToInfLeft T U V)).lineMap L)
      ((changeParam 𝒳 (restrictToInfRight T U V)).lineMap M)
      (unit (changeParam 𝒳 (restrictToι T (U ⊓ V))) u))
    (hU : W ≤ U) (hV : W ≤ V) :
    NormalizedArrow 𝒳 s ((changeParam 𝒳 (openInclusion (T := T) hU)).lineMap L)
      ((changeParam 𝒳 (openInclusion (T := T) hV)).lineMap M)
      (unit (changeParam 𝒳 (restrictToι T W)) u) := by
  have hh := h.pull (openInclusion (T := T) (le_inf hU hV))
  change NormalizedArrow 𝒳 s
    ((changeParam 𝒳 (openInclusion (T := T) (le_inf hU hV))).lineMap
      ((changeParam 𝒳 (openInclusion (T := T) inf_le_left)).lineMap L))
    ((changeParam 𝒳 (openInclusion (T := T) (le_inf hU hV))).lineMap
      ((changeParam 𝒳 (openInclusion (T := T) inf_le_right)).lineMap M))
    (unit (changeParam 𝒳 (openInclusion (T := T) (le_inf hU hV)))
      (unit (changeParam 𝒳 (restrictToι T (U ⊓ V))) u)) at hh
  simpa only [← line_comp, ← unit_comp, ← changeParam_comp,
    openInclusion_comp, openInclusion_comp_ι] using hh

set_option maxHeartbeats 400000 in
private theorem glue_lines {T : Over S} {ι : Type} (U : ι → T.left.Opens)
    (cov : ∀ t : T.left, ∃ i, t ∈ U i)
    (L : ∀ i, (Total 𝒳 (restrictTo T (U i))).Line)
    (fit : ∀ i j, (changeParam 𝒳 (restrictToInfLeft T (U i) (U j))).lineMap (L i) =
      (changeParam 𝒳 (restrictToInfRight T (U i) (U j))).lineMap (L j)) :
    ∃ M : (Total 𝒳 T).Line, ∀ i, (changeParam 𝒳 (restrictToι T (U i))).lineMap M = L i := by
  let a i := changeParam 𝒳 (restrictToι T (U i))
  let : ∀ i, IsOpenImmersion (a i) := fun i => changeParam_restrictTo_open (U i)
  let Frame (x : Total 𝒳 T) (u : (Total 𝒳 T).Rawˣ) :=
    ∃ i y, a i y = x ∧ (L i).RegAt y (unit (a i) u).val
  have ev {x u} : Frame x u → ∀ᶠ y in nhds x, Frame y u := by
    rintro ⟨i, y, rfl, h⟩
    rw [← (changeParam 𝒳 (restrictToι T (U i))).isOpenEmbedding.map_nhds_eq,
      Filter.eventually_map]
    exact h.eventually.mono (fun _ hx ↦ ⟨i, _, rfl, hx⟩)
  have coverFrame (x) : ∃ u, Frame x u := by
    obtain ⟨i, hi⟩ := cov (pullback.snd 𝒳.π T.hom x)
    obtain ⟨y, rfl⟩ := (changeParam_mem_open (𝒳 := 𝒳) (U i) x).mpr hi
    obtain ⟨v, hv⟩ := (L i).exists_frame y
    obtain ⟨u, rfl⟩ := unit_surjective (a i) v
    exact ⟨u, i, y, rfl, hv⟩
  have compat {x u v} (h : Frame x u) (h' : Frame x v) :
      (1 : (Total 𝒳 T).Line).RegAt x ((u⁻¹).val * v.val) := by
    obtain ⟨i, y, hy, hu⟩ := h
    obtain ⟨j, z, hz, hv⟩ := h'
    let W := U i ⊓ U j
    let aW := changeParam 𝒳 (restrictToι T W)
    let : IsOpenImmersion aW := changeParam_restrictTo_open W
    obtain ⟨w, hw⟩ := (changeParam_mem_open (𝒳 := 𝒳) W x).mpr
      ⟨(changeParam_mem_open (𝒳 := 𝒳) (U i) x).mp ⟨y, hy⟩,
       (changeParam_mem_open (𝒳 := 𝒳) (U j) x).mp ⟨z, hz⟩⟩
    have aux (l : ι) (y' : Total 𝒳 (restrictTo T (U l))) (hy' : a l y' = x)
        (b : (Total 𝒳 T).Rawˣ) (hb : (L l).RegAt y' (unit (a l) b).val) (hle : W ≤ U l) :
        ((changeParam 𝒳 (openInclusion (T := T) hle)).lineMap (L l)).RegAt
          w (unit aW b).val := by
      let g := changeParam 𝒳 (openInclusion (T := T) hle)
      have hep : g ≫ a l = aW := by
        change changeParam 𝒳 (openInclusion (T := T) hle) ≫
          changeParam 𝒳 (restrictToι T (U l)) = _
        rw [← changeParam_comp, openInclusion_comp_ι]
      have hgy : g w = y' := (a l).isOpenEmbedding.injective (by
        rw [← Scheme.Hom.comp_apply, hep, hw, hy'])
      rw [← hgy] at hb
      have hh := hb.pull g w
      change ((g).lineMap (L l)).RegAt w (unit g (unit (a l) b)).val at hh
      rw [← unit_comp, hep] at hh
      exact hh
    have r := aux i y hy u hu inf_le_left
    have t := aux j z hz v hv inf_le_right
    change ((changeParam 𝒳 (restrictToInfLeft T (U i) (U j))).lineMap (L i)).RegAt
      w (unit aW u).val at r
    rw [fit i j] at r
    rw [← hw, ← LineBundle.regAt_pull_iff, map_one, map_mul, ← unit_val, map_inv]
    exact (r.frame_iff).mp t
  let F : LineBundle.Atlas (Total 𝒳 T).𝒪 := ⟨Frame, ev, coverFrame, compat⟩
  refine ⟨F.line, fun i ↦ LineBundle.ext_frame fun y ↦ ?_⟩
  obtain ⟨v, hv⟩ := (L i).exists_frame y
  obtain ⟨u, rfl⟩ := unit_surjective (a i) v
  exact ⟨_, (F.regAt_line ⟨i, y, rfl, hv⟩).pull _ _, hv⟩

private theorem sliceLeft_pull_normalized {T U : Over S} (g : T ⟶ U) {L : (Total 𝒳 U).Line}
    (hL : (sliceLeft 𝒳 s U).lineMap L = 1) :
    (sliceLeft 𝒳 s T).lineMap ((changeParam 𝒳 g).lineMap L) = 1 := by
  rw [← line_comp, sliceLeft_changeParam, line_comp, hL, map_one]

private theorem openInclusion_changeParam_comp {T : Over S} {V W : T.left.Opens} (h : V ≤ W) :
    changeParam 𝒳 (openInclusion (T := T) h) ≫ changeParam 𝒳 (restrictToι T W) =
      changeParam 𝒳 (restrictToι T V) := by
  rw [← changeParam_comp, openInclusion_comp_ι]

set_option maxHeartbeats 400000 in
private theorem glue_based_family {T : Over S} {ι : Type} (U : ι → T.left.Opens)
    (cov : ∀ t : T.left, ∃ i, t ∈ U i)
    (hΓ : ∀ Q : Over S, IsIso (pullback.snd 𝒳.π Q.hom).appTop)
    (P : ∀ i, Lines 𝒳 (restrictTo T (U i))) (hP : ∀ i, Based 𝒳 s (P i))
    (fitPic : ∀ i j, specializeLine 𝒳 (restrictToInfLeft T (U i) (U j)) (P i) =
      specializeLine 𝒳 (restrictToInfRight T (U i) (U j)) (P j)) :
    ∃ M : Lines 𝒳 T, ∀ i, specializeLine 𝒳 (restrictToι T (U i)) M = P i := by
  choose L hL hLbase using fun i => based_line_rep 𝒳 s (P i) (hP i)
  have htrans (i j) : ∃ u : (Total 𝒳 T).Rawˣ,
      NormalizedArrow 𝒳 s
        ((changeParam 𝒳 (restrictToInfLeft T (U i) (U j))).lineMap (L i))
        ((changeParam 𝒳 (restrictToInfRight T (U i) (U j))).lineMap (L j))
        (unit (changeParam 𝒳 (restrictToι T (U i ⊓ U j))) u) := by
    have hclass : (Total 𝒳 (restrictTo T (U i ⊓ U j))).pic
          ((changeParam 𝒳 (restrictToInfLeft T (U i) (U j))).lineMap (L i)) =
        (Total 𝒳 (restrictTo T (U i ⊓ U j))).pic
          ((changeParam 𝒳 (restrictToInfRight T (U i) (U j))).lineMap (L j)) := by
      rw [← Scheme.Hom.picMap_pic, ← Scheme.Hom.picMap_pic, hL i, hL j]
      exact fitPic i j
    obtain ⟨v, hv⟩ := normalizedArrow_exists
      (sliceLeft_pull_normalized _ (hLbase i)) (sliceLeft_pull_normalized _ (hLbase j)) hclass
    obtain ⟨u, rfl⟩ := unit_surjective (changeParam 𝒳 (restrictToι T (U i ⊓ U j))) v
    exact ⟨u, hv⟩
  choose u hu using htrans
  let index (x : Total 𝒳 T) := (cov (pullback.snd 𝒳.π T.hom x)).choose
  -- Adjust each local representative using its transition to the chosen chart at each point.
  let v i := patch (u i) index
  have cocycle (i j) (x : Total 𝒳 T) (hi : pullback.snd 𝒳.π T.hom x ∈ U i)
      (hj : pullback.snd 𝒳.π T.hom x ∈ U j) : (v i).val x = (v j * u i j).val x := by
    let k := index x
    have hk : pullback.snd 𝒳.π T.hom x ∈ U k := (cov _).choose_spec
    let W := (U i ⊓ U j) ⊓ U k
    let : IsIso (pullback.snd 𝒳.π (restrictTo T W).hom).appTop := hΓ (restrictTo T W)
    have hiW : W ≤ U i := inf_le_left.trans inf_le_left
    have hjW : W ≤ U j := inf_le_left.trans inf_le_right
    have hkW : W ≤ U k := inf_le_right
    have eq := (pull_overlap_arrow (hu i k) hiW hkW).uniq
      ((pull_overlap_arrow (hu i j) hiW hjW).trans (pull_overlap_arrow (hu j k) hjW hkW))
    rw [← map_mul, unit_eq] at eq
    exact eq x ((changeParam_mem_open W x).mpr ⟨⟨hi, hj⟩, hk⟩)
  let R i := (Total 𝒳 (restrictTo T (U i))).principalLine
    (unit (changeParam 𝒳 (restrictToι T (U i))) (v i)) * L i
  have hR (i j) : (changeParam 𝒳 (restrictToInfLeft T (U i) (U j))).lineMap (R i) =
      (changeParam 𝒳 (restrictToInfRight T (U i) (U j))).lineMap (R j) := by
    let W := U i ⊓ U j
    have un : unit (changeParam 𝒳 (restrictToι T W)) (v i) =
        unit (changeParam 𝒳 (restrictToι T W)) (v j * u i j) := by
      rw [unit_eq]
      intro x hx
      obtain ⟨hi, hj⟩ := (changeParam_mem_open W x).mp hx
      exact cocycle i j x hi hj
    have compLeft : changeParam 𝒳 (restrictToInfLeft T (U i) (U j)) ≫
        changeParam 𝒳 (restrictToι T (U i)) = changeParam 𝒳 (restrictToι T W) :=
      openInclusion_changeParam_comp inf_le_left
    have compRight : changeParam 𝒳 (restrictToInfRight T (U i) (U j)) ≫
        changeParam 𝒳 (restrictToι T (U j)) = changeParam 𝒳 (restrictToι T W) :=
      openInclusion_changeParam_comp inf_le_right
    dsimp only [R]
    rw [map_mul, map_mul, ← principal_unit, ← principal_unit, ← unit_comp, ← unit_comp,
      compLeft, compRight, un, map_mul, map_mul, mul_assoc, (hu i j).eqn]
  obtain ⟨M, hM⟩ := glue_lines U cov R hR
  refine ⟨(Total 𝒳 T).pic M, fun i => ?_⟩
  change (changeParam 𝒳 (restrictToι T (U i))).picMap ((Total 𝒳 T).pic M) = P i
  rw [Scheme.Hom.picMap_pic, hM, ← hL i]
  exact ((Scheme.pic_eq _).mpr (LineBundle.isomorphic_iff.mpr ⟨_, rfl⟩)).symm

set_option maxHeartbeats 400000 in
private theorem based_family_ext {T : Over S} {ι : Type} (U : ι → T.left.Opens)
    (cov : ∀ t : T.left, ∃ i, t ∈ U i)
    (hΓ : ∀ Q : Over S, IsIso (pullback.snd 𝒳.π Q.hom).appTop)
    {P Q : Lines 𝒳 T} (hP : Based 𝒳 s P) (hQ : Based 𝒳 s Q)
    (fit : ∀ i, specializeLine 𝒳 (restrictToι T (U i)) P =
      specializeLine 𝒳 (restrictToι T (U i)) Q) : P = Q := by
  obtain ⟨M, rfl, hM⟩ := based_line_rep 𝒳 s P hP
  obtain ⟨N, rfl, hN⟩ := based_line_rep 𝒳 s Q hQ
  let a i := changeParam 𝒳 (restrictToι T (U i))
  let : ∀ i, IsOpenImmersion (a i) := fun i => changeParam_restrictTo_open (U i)
  have htrans (i) : ∃ u : (Total 𝒳 T).Rawˣ,
      NormalizedArrow 𝒳 s ((a i).lineMap M) ((a i).lineMap N) (unit (a i) u) := by
    have hclass : (Total 𝒳 (restrictTo T (U i))).pic ((a i).lineMap M) =
        (Total 𝒳 (restrictTo T (U i))).pic ((a i).lineMap N) := by
      rw [← Scheme.Hom.picMap_pic, ← Scheme.Hom.picMap_pic]
      exact fit i
    obtain ⟨v, hv⟩ := normalizedArrow_exists
      (sliceLeft_pull_normalized _ hM) (sliceLeft_pull_normalized _ hN) hclass
    obtain ⟨u, rfl⟩ := unit_surjective (a i) v
    exact ⟨u, hv⟩
  choose u hu using htrans
  let index (x : Total 𝒳 T) := (cov (pullback.snd 𝒳.π T.hom x)).choose
  let v := patch u index
  have localArrow (i) (W : T.left.Opens) (h : W ≤ U i) :
      NormalizedArrow 𝒳 s ((changeParam 𝒳 (restrictToι T W)).lineMap M)
        ((changeParam 𝒳 (restrictToι T W)).lineMap N)
        (unit (changeParam 𝒳 (restrictToι T W)) (u i)) := by
    simpa only [a, ← line_comp, ← unit_comp, openInclusion_changeParam_comp] using
      (hu i).pull (openInclusion (T := T) h)
  have hunit (i) : unit (a i) v = unit (a i) (u i) := by
    rw [unit_eq]
    intro x hx
    let j := index x
    have hi := (changeParam_mem_open (U i) x).mp hx
    have hj : pullback.snd 𝒳.π T.hom x ∈ U j := (cov _).choose_spec
    let W := U i ⊓ U j
    let : IsIso (pullback.snd 𝒳.π (restrictTo T W).hom).appTop := hΓ (restrictTo T W)
    have e := (localArrow j W inf_le_right).uniq (localArrow i W inf_le_left)
    rw [unit_eq] at e
    exact e x ((changeParam_mem_open W x).mpr ⟨hi, hj⟩)
  apply (Scheme.pic_eq _).mpr (LineBundle.isomorphic_iff.mpr ⟨v, ?_⟩)
  apply LineBundle.ext_pull
  intro x
  obtain ⟨i, hi⟩ := cov (pullback.snd 𝒳.π T.hom x)
  refine ⟨_, a i, inferInstance, (changeParam_mem_open (U i) x).mpr hi, ?_⟩
  rw [map_mul, ← principal_unit, hunit i, (hu i).eqn]

/-- The neutral based Picard functor is a Zariski sheaf if the structure map
universally induces an isomorphism on global sections. The section rigidifies
the transition maps, so they satisfy the cocycle condition by uniqueness.
See Bosch, Lütkebohmert and Raynaud, *Néron Models*, §8.1, Proposition 4. -/
theorem isZariskiSheaf_of_isIso (𝒳 : SFT S) (s : SFT.base S ⟶ 𝒳)
    (hΓ : ∀ T : Over S, IsIso (pullback.snd 𝒳.π T.hom).appTop) : IsZariskiSheaf 𝒳 s := by
  intro T ι U cover L hne hb fit
  have cov (t : T.left) : ∃ i, t ∈ U i := by
    have ht : t ∈ ⨆ i, U i := by rw [cover]; trivial
    exact TopologicalSpace.Opens.mem_iSup.mp ht
  obtain ⟨M, hM⟩ := glue_based_family U cov hΓ L hb fit
  let N := normalize 𝒳 s M
  have hN (i) : specializeLine 𝒳 (restrictToι T (U i)) N = L i := by
    change specializeLine 𝒳 (restrictToι T (U i)) (normalize 𝒳 s M) = _
    rw [normalize_apply, map_sub, hM, specialize_twist, ← atBase_specialize, hM, hb i,
      map_zero, sub_zero]
  have hneutral : Neutral 𝒳 N := neutral_of_cover 𝒳 U cover N (fun i => (hN i).symm ▸ hne i)
  refine ⟨N, ⟨hneutral, based_normalize 𝒳 s M, hN⟩, fun M' hM' => ?_⟩
  exact based_family_ext U cov hΓ hM'.2.1 (based_normalize 𝒳 s M)
    (fun i => (hM'.2.2 i).trans (hN i).symm)

end Descent

/-- **Standard result.** (Piece (a) of `RelPic.exists_representsZero_of_h1_eq`.) Let `𝒳` be a
proper flat curve over a discrete valuation ring `R` with geometrically reduced and connected
fibres, and `s` a section. Neutral based families on `𝒳 ×_R U_i`, for an open cover `(U_i)` of a
parameter scheme `T`, that agree on the overlaps come from a unique neutral based family on
`𝒳 ×_R T` (`RelPic.IsZariskiSheaf`).

Proof in the literature. Since the fibres are geometrically reduced and connected,
`f_* 𝒪_{𝒳_T} = 𝒪_T` for every `T` (The Stacks Project, Tag 0E0L; A. Grothendieck,
J. Dieudonné, EGA III₂, 7.8.6). So an automorphism of a line bundle on `𝒳_T` is a unit on `T`,
and an isomorphism of line bundles that respects trivializations along `s` is unique. The
isomorphisms on the overlaps that respect the trivializations along `s` then satisfy the cocycle
condition, and the bundles glue. Neutrality is a condition on the geometric fibres, hence local
on `T`. S. Bosch, W. Lütkebohmert, M. Raynaud, *Néron Models*, Springer 1990, 8.1/4, p. 204 (the
rigidified Picard functor is a Zariski sheaf); S. L. Kleiman, *The Picard scheme*, in
*Fundamental Algebraic Geometry*, AMS 2005 (arXiv:math/0504020), Lemma 9.2.10.
Searched Mathlib, TauCeti and openai/math: openai/math proves the statement over a field
(`PicCore`), not over a base. -/
theorem isZariskiSheaf {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (𝒳 : SFT (Spec (.of R))) [IsProper 𝒳.π] [Flat 𝒳.π] [GeometricallyConnected 𝒳.π]
    [GeometricallyReduced 𝒳.π] (s : SFT.base _ ⟶ 𝒳) : IsZariskiSheaf 𝒳 s := by
  apply isZariskiSheaf_of_isIso 𝒳 s
  exact fun T => isIso_appTop_baseChange 𝒳.π s.hom s.over T.left T.hom

/-- (Piece (b) of `RelPic.exists_representsZero_of_h1_eq`.) Under the
hypotheses of `RelPic.exists_representsZero_of_h1_eq`, there is a smooth `R`-scheme `W` of finite
type, surjective onto `Spec R`, with an open chart `(W, Q)` of the rigidified `Pic⁰`
(`RelPic.IsOpenChart`).

Proof: the chart construction of S. Bosch, W. Lütkebohmert, M. Raynaud, *Néron Models*, Springer
1990, §9.3, pp. 254–257, adapted to reducible special fibres; no source states this version.
With `X′` the smooth locus and `g = h¹(𝒪_{X_s})`, `W` is the open part of `Div^g(X′/R)` where
`h¹(𝒪(D)) = 0` and `𝒪(D − D₀)` has multidegree `0`, for a divisor `D₀` over `R`. Proved from the
pieces (b1)–(b8) in `RelativePicChart.lean`. -/
theorem exists_isOpenChart {R : Type} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [HenselianLocalRing R]
    [IsAlgClosed (IsLocalRing.ResidueField R)] (𝒳 : SFT (Spec (.of R))) [IsProjective 𝒳.π]
    [Flat 𝒳.π] [GeometricallyConnected 𝒳.π] [GeometricallyReduced 𝒳.π]
    [Smooth (genericFibre 𝒳).π] (hd : topologicalKrullDim (specialFibre 𝒳).X = 1)
    (s : SFT.base _ ⟶ 𝒳) {V : Type} [Fintype V]
    {C : V → SmoothProjCurve (IsLocalRing.ResidueField R)} (ν : ∀ v, (C v).toSFT ⟶ specialFibre 𝒳)
    (hν : ReducedCurve.IsNormalization ν)
    (hh : ReducedCurve.h1 (specialFibre 𝒳) = ∑ v, ReducedCurve.h1 (C v).toSFT) :
    ∃ (W : SFT (Spec (.of R))) (Q : Lines 𝒳 (RelPic.over W)),
      IsOpenChart 𝒳 s W Q ∧ Smooth W.π ∧ Surjective W.π := by
  obtain ⟨H, Z, 𝒟, h𝒟⟩ := exists_isUniversalDivisor 𝒳 hd (ReducedCurve.h1 (specialFibre 𝒳))
  have := IsUniversalDivisor.smooth 𝒳 hd h𝒟
  obtain ⟨Z₀, i₀, hi₀, h1⟩ := exists_isRelDivisor_hasFibreH 𝒳 hd ν hν hh
  obtain ⟨W, j, -, -, hc, hW, hW'⟩ := exists_isOpenChart_of_isUniversalDivisor 𝒳 hd s ν hν hh h𝒟
    hi₀ h1
  exact ⟨W, _, hc, hW, hW'⟩

/-- (Piece (c) of `RelPic.exists_representsZero_of_h1_eq`.) Let `R` be a
strictly henselian discrete valuation ring with algebraically closed residue field, and `𝒳` a
proper flat curve over `R` with geometrically reduced and connected fibres and a section `s`,
such that the rigidified `Pic⁰` of the special and of the generic fibre are represented over the
residue field and the fraction field. Let `(W, Q)` be an open chart (`RelPic.IsOpenChart`) with
`W` smooth and surjective onto `Spec R`. Then translates of the chart by finitely many points of
`W(R)` cover `Pic⁰`: there are `w_1, …, w_n ∈ W(R)` such that for a neutral based family `L` on
`𝒳 ×_R T` and a point `t ∈ T` there are an `i` and an open neighbourhood `V` of `t` on which
`L − Q_{w_i}` comes from `W`.

Proof (no source states this relative covering theorem; the steps are standard).
Let `t` lie over `x ∈ Spec R` and let `D_x` represent `Pic⁰` of the
fibre `𝒳_x`; it is a smooth connected group, and `W_x` is a non-empty open subscheme of it, so
`W_x` is dense. The `a ∈ D_x ⊗ κ(t)` with `L_t − a ∈ W` form a non-empty open set, whose image
`O ⊆ D_x` is open, as the projection is universally open. The points of `W(R)` are dense in
`W_x`: `W(R) → W_s(κ_s)` is onto by Hensel's lemma (S. Bosch, W. Lütkebohmert, M. Raynaud,
*Néron Models*, Springer 1990, 2.3/5), the `κ_s`-points are dense in `W_s`, and for the generic
fibre see `HenselianSections.exists_section_mem`: a function `g ≠ 0` on an affine open of `W` that
meets `W_s` is a power of a uniformizer times a function that is not zero on `W_s`, hence at some
`κ_s`-point, which lifts to `W(R)`. So some
`w ∈ W(R)` has `w_x ∈ O`. The fibre of `D_x ⊗ κ(t) → D_x` over the rational point `Q_w` is a
single point, so `L_t − Q_w ∈ W`. The `V` of `RelPic.IsOpenChart.locus` for `L − Q_w` contains
`t`. Each `D_x` is quasi-compact and covered by the translates `W_x + Q_w`, so finitely many of
them cover the two fibres. This replaces BLR's birational group law (§5.2–5.3) for the curves of
`RelPic.exists_representsZero_of_h1_eq`; it is the covering step of the classical construction
of the Jacobian by translates of open parts of the symmetric power (J. S. Milne, *Jacobian
Varieties*, in *Arithmetic Geometry*, Springer 1986, §4, pp. 179–182).
The Lean proof tests the covering over the geometric points `Spec κ_s` and `Spec K̄` of `Spec R`
(`RelPic.exists_finite_translates`), where `D_x` has enough rational points. -/
theorem IsOpenChart.exists_translate {R : Type} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [HenselianLocalRing R]
    [IsAlgClosed (IsLocalRing.ResidueField R)] {𝒳 : SFT (Spec (.of R))} [IsProper 𝒳.π]
    [Flat 𝒳.π] [GeometricallyConnected 𝒳.π] [GeometricallyReduced 𝒳.π]
    (hd : topologicalKrullDim (specialFibre 𝒳).X = 1) {s : SFT.base _ ⟶ 𝒳}
    (hs : ∃ (y : PicCore.star _ ⟶ specialFibre 𝒳) (D : AGp (Sp (IsLocalRing.ResidueField R)))
      (P : PicCore.Lines (specialFibre 𝒳) (PicCore.over D.alg)),
      PicCore.RepresentsZero (specialFibre 𝒳) y D P)
    (hη : ∃ (y : PicCore.star _ ⟶ genericFibre 𝒳) (D : AGp (Sp (FractionRing R)))
      (P : PicCore.Lines (genericFibre 𝒳) (PicCore.over D.alg)),
      PicCore.RepresentsZero (genericFibre 𝒳) y D P)
    {W : SFT (Spec (.of R))} {Q : Lines 𝒳 (RelPic.over W)} (hc : IsOpenChart 𝒳 s W Q)
    [Smooth W.π] [Surjective W.π] :
    ∃ (n : ℕ) (w : Fin n → (RelPic.over (SFT.base _) ⟶ RelPic.over W)),
      ∀ {T : Over (Spec (.of R))} (L : Lines 𝒳 T), Neutral 𝒳 L → Based 𝒳 s L → ∀ t : T.left,
        ∃ (i : Fin n) (V : T.left.Opens) (g : restrictTo T V ⟶ RelPic.over W),
          t ∈ V ∧ specializeLine 𝒳 g Q = specializeLine 𝒳 (restrictToι T V)
            (L - specializeLine 𝒳 (toBaseOver T) (specializeLine 𝒳 (w i) Q)) := by
  obtain ⟨n, w, hw⟩ := exists_finite_translates rfl rfl hs hη hc.neutral hc.based hc.injective
    hc.locus
  refine ⟨n, fun i ↦ toOver (w i), fun {T} L hL hLs t ↦ ?_⟩
  obtain ⟨i, T', f, g, ⟨t', rfl⟩, hg⟩ := hw L hL hLs t
  -- the open locus where `L - Q_{w_i}` comes from `W` contains the point
  obtain ⟨V, hV⟩ := hc.locus
    (L - specializeLine 𝒳 (toBaseOver T) (specializeLine 𝒳 (toOver (w i)) Q))
    (Neutral.sub hL (Neutral.specialize _ (Neutral.specialize _ hc.neutral _) _))
    (by
      show atBase 𝒳 s _ = 0
      rw [map_sub, show atBase 𝒳 s L = 0 from hLs, zero_sub, neg_eq_zero]
      exact Based.specialize _ _ _ (Based.specialize _ _ _ hc.based))
  obtain ⟨g', hg'⟩ := (hV (restrictToι T V)).mpr (Scheme.Opens.range_ι V).le
  exact ⟨i, V, g', (hV f).mp ⟨g, hg⟩ ⟨t', rfl⟩, hg'⟩

/-- **Standard result.** (Piece (d) of `RelPic.exists_representsZero_of_h1_eq`.) Let `𝒳` be a
proper flat curve over a discrete valuation ring `R` with geometrically reduced and connected
fibres, smooth generic fibre and a section `s`. Two neutral based families on `𝒳 ×_R Spec V`, for
a discrete valuation ring `V` over `R`, that agree over the fraction field of `V` are equal
(`RelPic.IsSeparatedFunctor`). This is the valuative criterion for the separatedness of the
representing object.

Proof. The difference `N` of the two families is trivial on the generic fibre of `𝒳_V`, so by flat
base change a generator of `N` there, times a nonzero element of `V`, extends to a section of `N`.
Divide this section by the largest possible power of the uniformizer `π`. The result `σ` still
generates `N` on the generic fibre, and it does not vanish on the fibre `Z` over the algebraic
closure of the residue field of `V`, as otherwise `σ` would be divisible by `π`
(`PicSeparated.exists_eq_mul_of_rawMap_eq_zero`). Now `Z` is a proper, reduced and connected curve
and `N` is algebraically trivial on it, so a nonzero section of `N` on `Z` vanishes nowhere: it has
degree `0` on each component (`AlgTrivialDegree.isUnit_of_algTrivial`). Hence `σ` generates `N`
everywhere, and `N` is trivial (`PicSeparated.pic_eq_zero_of_genericFibre`). The points of `Spec V`
may map to any points of `Spec R`, so `Z` may lie over the generic point of `R`; its dimension is
at most `1` in this case too (`GenericFibreDimension.krullDim_fibre_le_one`). The proof does not
use that the families are based or that the generic fibre is smooth.

The statement itself is S. Bosch, W. Lütkebohmert, M. Raynaud, *Néron Models*, Springer 1990,
9.4/2, pp. 259–260 (Raynaud: for normal `𝒳` with `f_* 𝒪_𝒳 = 𝒪_R`, `Pic⁰` is represented by a
separated scheme when the geometric multiplicities of the components of the special fibre have
greatest common divisor `1`), with the valuative criterion of separatedness (EGA II, 7.2.3). -/
theorem isSeparatedFunctor {R : Type} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] (𝒳 : SFT (Spec (.of R))) [IsProper 𝒳.π] [Flat 𝒳.π]
    [GeometricallyConnected 𝒳.π] [GeometricallyReduced 𝒳.π] [Smooth (genericFibre 𝒳).π]
    (hd : topologicalKrullDim (specialFibre 𝒳).X = 1) (s : SFT.base _ ⟶ 𝒳) :
    IsSeparatedFunctor 𝒳 s := by
  intro V _ _ _ f L M hL hM _ _ h
  rw [← sub_eq_zero]
  obtain ⟨N, hN⟩ := Scheme.pic_surjective (X := pullback 𝒳.π f) (L - M)
  -- the fibre over the algebraic closure of the residue field of `V`
  let K := AlgebraicClosure (IsLocalRing.ResidueField V)
  let φ : V →+* K := (algebraMap (IsLocalRing.ResidueField V) K).comp (IsLocalRing.residue V)
  have hφ : RingHom.ker φ = IsLocalRing.maximalIdeal V := by
    rw [← RingHom.comap_ker, (RingHom.injective_iff_ker_eq_bot _).mp
      (algebraMap (IsLocalRing.ResidueField V) K).injective, ← RingHom.ker_eq_comap_bot,
      IsLocalRing.ker_residue]
  let i : Sp K ⟶ Spec (.of R) := Sp.map φ ≫ f
  let t : Over.mk i ⟶ Over.mk f := Over.homMk (Sp.map φ) rfl
  let Z := 𝒳.baseChange i
  have hconn {k : Type} [Field k] (a : Sp k ⟶ Spec (.of R)) : ConnectedSpace ↥(pullback 𝒳.π a) :=
    GeometricallyConnected.geometrically_connectedSpace a _ _ (IsPullback.of_hasPullback ..)
  have : ConnectedSpace Z.X := hconn i
  have : IsReduced Z.X :=
    GeometricallyReduced.geometrically_isReduced i _ _ (IsPullback.of_hasPullback ..)
  have : IsProper Z.π := inferInstanceAs (IsProper (pullback.snd 𝒳.π i))
  -- its dimension is at most one
  have hZ : Order.krullDim Z.X ≤ 1 := by
    obtain ⟨ψ, hψ⟩ : ∃ ψ : R →+* K, Sp.map ψ = i := ⟨(Spec.preimage i).hom, Spec.map_preimage i⟩
    change Order.krullDim ↥(pullback 𝒳.π i) ≤ 1
    rw [← hψ]
    refine GenericFibreDimension.krullDim_fibre_le_one 𝒳.π ?_ ψ
    rw [← Scheme.topologicalKrullDim_eq]
    exact hd.le
  have hcart {T : Over (Spec (.of R))} (a : T ⟶ Over.mk f) :
      IsPullback (changeParam 𝒳 a) (pullback.snd 𝒳.π T.hom) (pullback.snd 𝒳.π f) a.left := by
    refine IsPullback.of_right ?_ (changeParam_snd 𝒳 a) (IsPullback.of_hasPullback 𝒳.π f)
    have e : a.left ≫ f = T.hom := Over.w a
    have e' : changeParam 𝒳 a ≫ pullback.fst 𝒳.π f = pullback.fst 𝒳.π T.hom := changeParam_fst 𝒳 a
    rw [e, e']
    exact IsPullback.of_hasPullback ..
  have hneut : PicCore.AlgTrivial Z (specializeLine 𝒳 t (L - M)) := by
    exact Neutral.sub hL hM i t
  have : Nonempty ↥(pullback 𝒳.π (Over.mk (Sp.map (algebraMap V (FractionRing V)) ≫ f)).hom) :=
    (hconn _).toNonempty
  rw [← hN]
  refine PicSeparated.pic_eq_zero_of_genericFibre (pullback.snd 𝒳.π f) (hcart (genericOver f))
    ?_ hφ (hcart t) fun σ hσ h0 z ↦ ?_
  · rw [hN]
    exact (map_sub (specializeLine 𝒳 (genericOver f)) L M).trans (sub_eq_zero.mpr h)
  · refine AlgTrivialDegree.isUnit_of_algTrivial (X := Z) hZ ?_ hσ h0 z
    rw [← hN] at hneut
    exact hneut

section Gluing

open Opposite

variable {S : Scheme.{0}} {𝒳 : SFT S} {s : SFT.base S ⟶ 𝒳}

/-- **The rigidified `Pic⁰` is a sheaf on all schemes.** If neutral based families glue along open
covers of parameter schemes (`RelPic.IsZariskiSheaf`), then `RelPic.famFunctor`, which also records
the map to `S`, is a sheaf for the Zariski topology on the category of all schemes. -/
theorem isSheaf_famFunctor (hsh : IsZariskiSheaf 𝒳 s) :
    Presieve.IsSheaf Scheme.zariskiTopology (famFunctor 𝒳 s) := by
  rw [Precoverage.isSheaf_toGrothendieck_iff_of_isStableUnderBaseChange_of_small.{0}]
  intro T 𝒰
  rw [PreZeroHypercover.presieve₀, Presieve.isSheafFor_arrows_iff]
  intro (x : ∀ i, Fam 𝒳 s (𝒰.X i)) hx
  have hx' (i j : 𝒰.I₀) {Z : Scheme.{0}} (gi : Z ⟶ 𝒰.X i) (gj : Z ⟶ 𝒰.X j)
      (h : gi ≫ 𝒰.f i = gj ≫ 𝒰.f j) : (x i).pull gi = (x j).pull gj := hx i j Z gi gj h
  let φ : T ⟶ S := Scheme.Cover.glueMorphisms 𝒰 (fun i ↦ (x i).1) fun i j ↦
    congrArg Sigma.fst (hx' i j _ _ pullback.condition)
  have hφ (i : 𝒰.I₀) : 𝒰.f i ≫ φ = (x i).1 := Scheme.Cover.ι_glueMorphisms 𝒰 _ _ i
  let U (i : 𝒰.I₀) : T.Opens := (𝒰.f i).opensRange
  let e (i : 𝒰.I₀) : 𝒰.X i ≅ U i := (𝒰.f i).isoOpensRange
  let T' : Over S := Over.mk φ
  let L (i : 𝒰.I₀) : famSubgroup 𝒳 s (restrictTo T' (U i)) :=
    famSpec (Over.homMk (e i).inv (by
      simp only [Over.mk_hom, T']
      rw [← hφ i, ← Category.assoc, Scheme.Hom.isoOpensRange_inv_comp]) :
      restrictTo T' (U i) ⟶ Over.mk (x i).1) (x i).2
  have hL (i : 𝒰.I₀) : Fam.mk (L i) = (x i).pull (e i).inv := (Fam.pull_mk _ (x i).2).symm
  have hcompat (i j : 𝒰.I₀) : specializeLine 𝒳 (restrictToInfLeft T' (U i) (U j)) (L i).1 =
      specializeLine 𝒳 (restrictToInfRight T' (U i) (U j)) (L j).1 := by
    have h := hx' i j (T.homOfLE inf_le_left ≫ (e i).inv) (T.homOfLE inf_le_right ≫ (e j).inv)
      (by simp [e, U])
    have h' := Fam.mk_injective (L := famSpec (restrictToInfLeft T' (U i) (U j)) (L i))
      (M := famSpec (restrictToInfRight T' (U i) (U j)) (L j)) (by
        rw [← Fam.pull_mk (restrictToInfLeft T' (U i) (U j)) (L i),
          ← Fam.pull_mk (restrictToInfRight T' (U i) (U j)) (L j), hL i, hL j, Fam.pull_pull,
          Fam.pull_pull]
        exact h)
    exact congrArg Subtype.val h'
  obtain ⟨M, ⟨hMn, hMb, hML⟩, huniq⟩ := hsh (T := T') U (Scheme.OpenCover.iSup_opensRange 𝒰)
    (fun i ↦ (L i).1) (fun i ↦ (L i).2.1) (fun i ↦ (L i).2.2) hcompat
  have hM (i : 𝒰.I₀) : (Fam.mk (T := T') ⟨M, hMn, hMb⟩).pull (U i).ι = (x i).pull (e i).inv := by
    rw [← hL i]
    exact (Fam.pull_mk (restrictToι T' (U i)) _).trans (congrArg Fam.mk (Subtype.ext (hML i)))
  refine ⟨Fam.mk (T := T') ⟨M, hMn, hMb⟩, fun i ↦ ?_, fun (t : Fam 𝒳 s T) ht ↦ ?_⟩
  · change (Fam.mk (T := T') ⟨M, hMn, hMb⟩).pull (𝒰.f i) = x i
    rw [← Scheme.Hom.isoOpensRange_hom_ι (𝒰.f i), ← Fam.pull_pull]
    change ((Fam.mk (T := T') ⟨M, hMn, hMb⟩).pull (U i).ι).pull (e i).hom = x i
    rw [hM i, Fam.pull_pull, Iso.hom_inv_id, Fam.pull_id]
  · have ht' (i : 𝒰.I₀) : t.pull (𝒰.f i) = x i := ht i
    have h1 : t.1 = φ := Scheme.Cover.hom_ext 𝒰 _ _ fun i ↦
      (congrArg Sigma.fst (ht' i)).trans (hφ i).symm
    let N : famSubgroup 𝒳 s T' :=
      famSpec (Over.homMk (𝟙 T) (by simp [T', h1]) : T' ⟶ Over.mk t.1) t.2
    have hN : Fam.mk N = t := (Fam.pull_mk _ t.2).symm.trans (Fam.pull_id t)
    rw [← hN]
    refine congrArg Fam.mk (Subtype.ext (huniq N.1 ⟨N.2.1, N.2.2, fun i ↦ ?_⟩))
    have h' := Fam.mk_injective (L := famSpec (restrictToι T' (U i)) N) (M := L i) (by
      rw [← Fam.pull_mk (restrictToι T' (U i)) N, hN, hL i, ← ht' i, Fam.pull_pull,
        Scheme.Hom.isoOpensRange_inv_comp]
      rfl)
    exact congrArg Subtype.val h'

/-- The section of `RelPic.famFunctor` over `W` given by an open chart. -/
abbrev chartFam {W : SFT S} {Q : Lines 𝒳 («over» W)} (hc : IsOpenChart 𝒳 s W Q) :
    Fam 𝒳 s W.X :=
  Fam.mk (T := «over» W) ⟨Q, hc.neutral, hc.based⟩

/-- The map of presheaves `W → Pic⁰` given by an open chart. -/
abbrev chartMap {W : SFT S} {Q : Lines 𝒳 («over» W)} (hc : IsOpenChart 𝒳 s W Q) :
    yoneda.obj W.X ⟶ famFunctor 𝒳 s :=
  (yonedaEquiv (X := W.X) (F := famFunctor 𝒳 s)).symm (chartFam hc)

/-- **An open chart is a relatively representable open immersion.** The pullback of the map
`W → Pic⁰` of an open chart (`RelPic.chartMap`) along a family over a scheme `T` is the open
subscheme of `T` given by `RelPic.IsOpenChart.locus`. -/
theorem IsOpenChart.isOpenImmersion_chartMap {W : SFT S} {Q : Lines 𝒳 («over» W)}
    (hc : IsOpenChart 𝒳 s W Q) : IsOpenImmersion.presheaf (chartMap hc) := by
  apply MorphismProperty.relative.of_exists
  intro a g
  obtain ⟨p, rfl⟩ := yonedaEquiv.symm.surjective g
  change Fam 𝒳 s a at p
  let Q' : famSubgroup 𝒳 s («over» W) := ⟨Q, hc.neutral, hc.based⟩
  obtain ⟨V, hV⟩ := hc.locus p.2.1 p.2.2.1 p.2.2.2
  obtain ⟨g₀, hg₀⟩ := (hV (restrictToι (Over.mk p.1) V)).mpr (by simp)
  have key : (Fam.mk Q').pull g₀.left = p.pull V.ι :=
    (Fam.pull_mk g₀ Q').trans ((congrArg Fam.mk (Subtype.ext hg₀)).trans
      (Fam.pull_mk (restrictToι (Over.mk p.1) V) p.2).symm)
  refine ⟨V, yoneda.map g₀.left, V.ι, ?_, inferInstance⟩
  refine IsPullback.of_forall_isPullback_app fun Y ↦ ?_
  rw [Types.isPullback_iff]
  refine ⟨?_, ?_, ?_⟩
  · ext z
    change (Fam.mk Q').pull (z ≫ g₀.left) = p.pull (z ≫ V.ι)
    rw [← Fam.pull_pull, ← Fam.pull_pull, key]
  · rintro z₁ z₂ ⟨-, h⟩
    exact (cancel_mono V.ι).mp h
  · intro (w : Y.unop ⟶ W.X) (y : Y.unop ⟶ a) (hwy : (Fam.mk Q').pull w = p.pull y)
    have h1 : w ≫ W.π = y ≫ p.1 := congrArg Sigma.fst hwy
    let hT : Over.mk (y ≫ p.1) ⟶ Over.mk p.1 := Over.homMk y rfl
    let g' : Over.mk (y ≫ p.1) ⟶ «over» W := Over.homMk w h1
    have hg' : famSpec g' Q' = famSpec hT p.2 :=
      Fam.mk_injective ((Fam.pull_mk g' Q').symm.trans (hwy.trans (Fam.pull_mk hT p.2)))
    have hrange := (hV hT).mp ⟨g', congrArg Subtype.val hg'⟩
    let z : Y.unop ⟶ V := IsOpenImmersion.lift V.ι y (by simpa [hT] using hrange)
    have hz : z ≫ V.ι = y := IsOpenImmersion.lift_fac _ _ _
    have hzw : (z ≫ g₀.left) ≫ W.π = y ≫ p.1 := by
      have := Over.w g₀
      simp only [«over», Over.mk_hom, restrictTo] at this
      rw [Category.assoc, this, ← Category.assoc, hz]
    let g'' : Over.mk (y ≫ p.1) ⟶ «over» W := Over.homMk (z ≫ g₀.left) hzw
    have hg'' : famSpec g'' Q' = famSpec g' Q' := by
      refine Fam.mk_injective ?_
      rw [← Fam.pull_mk g'' Q', ← Fam.pull_mk g' Q']
      change (Fam.mk Q').pull (z ≫ g₀.left) = (Fam.mk Q').pull w
      rw [← Fam.pull_pull, key, Fam.pull_pull, hz, hwy]
    refine ⟨z, ?_, hz⟩
    exact congrArg CommaMorphism.left (hc.injective g'' g' (congrArg Subtype.val hg''))

/-- **Covering charts are jointly surjective.** If the charts `W i` cover the rigidified `Pic⁰`
(`RelPic.IsCoveredBy`), the map to `RelPic.famFunctor` from the disjoint union of the `W i` is
locally surjective for the Zariski topology. -/
theorem isLocallySurjective_sigmaDesc_chartMap {I : Type} (W : I → SFT S)
    {Q : ∀ i, Lines 𝒳 («over» (W i))} (hQ : ∀ i, IsOpenChart 𝒳 s (W i) (Q i))
    (hcov : IsCoveredBy 𝒳 s W Q) :
    Presheaf.IsLocallySurjective Scheme.zariskiTopology
      (Sigma.desc fun i ↦ chartMap (hQ i)) := by
  constructor
  intro U (p : Fam 𝒳 s U)
  choose j V g ht hg using fun t : U ↦ hcov p.2.1 p.2.2.1 p.2.2.2 t
  let 𝒱 : U.OpenCover := Scheme.Cover.mkOfCovers U (fun t ↦ V t) (fun t ↦ (V t).ι)
    fun t ↦ ⟨t, ⟨t, ht t⟩, rfl⟩
  refine GrothendieckTopology.superset_covering _ ?_ 𝒱.mem_grothendieckTopology
  rw [Sieve.ofArrows, Sieve.generate_le_iff]
  rintro _ _ ⟨t⟩
  change U at t
  refine ⟨(Sigma.ι (fun i ↦ yoneda.obj (W i).X) (j t)).app _ (g t).left, ?_⟩
  change ((Sigma.ι (fun i ↦ yoneda.obj (W i).X) (j t)).app (op (V t : Scheme)) ≫
    (Sigma.desc fun i ↦ chartMap (hQ i)).app (op (V t : Scheme))) (g t).left = _
  rw [← NatTrans.comp_app, Sigma.ι_comp_desc]
  change (chartFam (hQ (j t))).pull (g t).left = p.pull (V t).ι
  exact (Fam.pull_mk (g t) _).trans ((congrArg Fam.mk (Subtype.ext (hg t))).trans
    (Fam.pull_mk (restrictToι (Over.mk p.1) (V t)) p.2).symm)

end Gluing

/-- (Gluing.) Let `𝒳` be a curve over a noetherian ring `R` with a section
`s`. Suppose that the rigidified `Pic⁰` is a Zariski sheaf (`RelPic.IsZariskiSheaf`), covered by
finitely many open charts `(W_i, Q_i)` (`RelPic.IsOpenChart`, `RelPic.IsCoveredBy`), and satisfies
the valuative criterion of separatedness for discrete valuation rings
(`RelPic.IsSeparatedFunctor`). Then it is represented by a commutative group scheme, separated and
of finite type over `R` (`RelPic.RepresentsZero`).

Proof, from standard results (no source states this combination).
A Zariski sheaf with a jointly surjective family of relatively
representable open immersions is represented by the scheme glued from them (The Stacks Project,
Tag 01JJ; Mathlib's `AlgebraicGeometry.Scheme.LocalRepresentability.isRepresentable`, for sheaves
on all schemes; over `Spec R`, apply it to the sheaf of pairs of a map to `Spec R` and a family).
The glued scheme `J` is of finite type over `R`, as finitely many `W_i` of finite type cover it,
hence noetherian; so it is separated if maps from the spectrum of a discrete valuation ring are
determined by their restriction to the generic point (A. Grothendieck, J. Dieudonné, EGA II,
7.2.3), which is `RelPic.IsSeparatedFunctor`. Neutral based families form a group under tensor
product (openai/math's `PicCore.AlgTrivial.add`), so by the Yoneda lemma `J` is a commutative group
scheme whose group law is the tensor product.
Searched Mathlib, TauCeti and openai/math: Mathlib glues sheaves on all schemes, but neither it nor
openai/math represents a functor of families of line bundles over a base that is not a field.
Proof: from `AlgebraicGeometry.Scheme.LocalRepresentability.representableBy`,
`Standard.isSeparated_of_valuativeCriterion_dvr` and `RelPic.representsZero_groupScheme`. -/
theorem exists_representsZero_of_isCoveredBy {R : Type} [CommRing R] [IsNoetherianRing R]
    (𝒳 : SFT (Spec (.of R))) (s : SFT.base _ ⟶ 𝒳) (hsh : IsZariskiSheaf 𝒳 s) {n : ℕ}
    (W : Fin n → SFT (Spec (.of R))) (Q : ∀ i, Lines 𝒳 (RelPic.over (W i)))
    (hQ : ∀ i, IsOpenChart 𝒳 s (W i) (Q i)) (hcov : IsCoveredBy 𝒳 s W Q)
    (hsep : IsSeparatedFunctor 𝒳 s) :
    ∃ (𝒥 : AGp (Spec (.of R))) (P : Lines 𝒳 (RelPic.over 𝒥.alg)), RepresentsZero 𝒳 s 𝒥 P := by
  let F : Sheaf Scheme.zariskiTopology Type :=
    ⟨famFunctor 𝒳 s, (isSheaf_iff_isSheaf_of_type _ _).mpr (isSheaf_famFunctor hsh)⟩
  have hf (i : Fin n) : IsOpenImmersion.presheaf (Y := F.obj) (chartMap (hQ i)) :=
    (hQ i).isOpenImmersion_chartMap
  have : Presheaf.IsLocallySurjective Scheme.zariskiTopology
      (Sigma.desc fun i ↦ chartMap (hQ i) : _ ⟶ F.obj) :=
    isLocallySurjective_sigmaDesc_chartMap W hQ hcov
  let J := (Scheme.LocalRepresentability.glueData hf).glued
  let e : (famFunctor 𝒳 s).RepresentableBy J :=
    Scheme.LocalRepresentability.representableBy (F := F) hf
  let u : Fam 𝒳 s J := e.homEquiv (𝟙 J)
  have hπ (i : Fin n) : Scheme.LocalRepresentability.toGlued hf i ≫ u.1 = (W i).π := by
    have h1 : e.homEquiv (Scheme.LocalRepresentability.toGlued hf i) = chartFam (hQ i) := by
      change (Scheme.LocalRepresentability.yonedaGluedToSheaf hf).hom.app (Opposite.op (W i).X)
        (Scheme.LocalRepresentability.toGlued hf i) = _
      exact (Scheme.LocalRepresentability.yonedaGluedToSheaf_app_toGlued hf).trans
        (yonedaEquiv.apply_symm_apply _)
    exact congrArg Sigma.fst ((homEquiv_eq_pull_of_representableBy e _).symm.trans h1)
  have : LocallyOfFiniteType u.1 := by
    let : IsZariskiLocalAtSource @LocallyOfFiniteType :=
      @HasRingHomProperty.instIsZariskiLocalAtSource _ RingHom.FiniteType inferInstance
    refine IsZariskiLocalAtSource.of_openCover
      (Scheme.LocalRepresentability.glueData hf).openCover fun i ↦ ?_
    change LocallyOfFiniteType (Scheme.LocalRepresentability.toGlued hf i ≫ u.1)
    rw [hπ i]
    infer_instance
  have : CompactSpace J := by
    have hW (i : Fin n) : CompactSpace (W i).X := QuasiCompact.compactSpace_of_compactSpace (W i).π
    have (i : (Scheme.LocalRepresentability.glueData hf).openCover.I₀) :
        CompactSpace ((Scheme.LocalRepresentability.glueData hf).openCover.X i) :=
      hW i
    have : Finite (Scheme.LocalRepresentability.glueData hf).openCover.I₀ :=
      inferInstanceAs (Finite (Fin n))
    refine ⟨?_⟩
    rw [← Scheme.Cover.iUnion_range (Scheme.LocalRepresentability.glueData hf).openCover]
    exact isCompact_iUnion fun i ↦
      isCompact_range ((Scheme.LocalRepresentability.glueData hf).openCover.f i).continuous
  have : IsSeparated u.1 := by
    refine Standard.isSeparated_of_valuativeCriterion_dvr u.1 fun A _ _ _ a b hab hK ↦ ?_
    apply e.homEquiv.injective
    rw [homEquiv_eq_pull_of_representableBy e a, homEquiv_eq_pull_of_representableBy e b]
    let ga : Over.mk (a ≫ u.1) ⟶ Over.mk u.1 := Over.homMk a rfl
    let gb : Over.mk (a ≫ u.1) ⟶ Over.mk u.1 := Over.homMk b hab.symm
    have key : famSpec ga u.2 = famSpec gb u.2 := by
      refine Subtype.ext (hsep (a ≫ u.1) (famSpec ga u.2).2.1 (famSpec gb u.2).2.1
        (famSpec ga u.2).2.2 (famSpec gb u.2).2.2 ?_)
      have := (famSpec_famSpec (genericOver (a ≫ u.1)) ga u.2).trans
        ((famSpec_congr (g := genericOver (a ≫ u.1) ≫ gb) hK u.2).trans
          (famSpec_famSpec _ gb u.2).symm)
      exact congrArg Subtype.val this
    exact (Fam.pull_mk ga u.2).trans ((congrArg Fam.mk key).trans (Fam.pull_mk gb u.2).symm)
  have : IsSFT u.1 := ⟨⟩
  let Jsft : SFT (Spec (.of R)) := ⟨J, u.1⟩
  have hP : u.2.1 ∈ famSubgroup 𝒳 s («over» Jsft) := u.2.2
  have hu : ∀ {T : Over (Spec (.of R))} (L : Lines 𝒳 T), Neutral 𝒳 L → Based 𝒳 s L →
      ∃! g : T ⟶ «over» Jsft, specializeLine 𝒳 g u.2.1 = L := by
    intro T L hn hb
    obtain ⟨g, hg, huniq⟩ :=
      existsUnique_of_representableBy e (⟨L, hn, hb⟩ : famSubgroup 𝒳 s T)
    exact ⟨g, congrArg Subtype.val hg, fun g' hg' ↦ huniq g' (Subtype.ext hg')⟩
  exact ⟨groupScheme hP hu, u.2.1, representsZero_groupScheme hP hu⟩

/-- (P1 of #1937, under the hypothesis of S1.) Let `R` be a strictly
henselian discrete valuation ring with algebraically closed residue field, and `𝒳` a projective
flat curve over `R` with geometrically reduced and connected fibres, smooth generic fibre and a
section `s`. Suppose that the normalizations `ν_v : C_v → X_s` of the components of the special
fibre satisfy `h¹(𝒪_{X_s}) = Σ_v h¹(𝒪_{C_v})`. Then the relative `Pic⁰` of `𝒳`, rigidified along
`s`, is represented by a commutative group scheme `𝒥`, separated and of finite type over `R`
(`RelPic.RepresentsZero`).

Compare S. Bosch, W. Lütkebohmert, M. Raynaud, *Néron Models*, Springer 1990, 9.3/7, p. 258 (the
identity component of the group constructed there); BLR leave the representability of `Pic⁰`
open there, and no source states this version.
The hypothesis on the special fibre makes `Pic⁰(X_s)` an abelian
variety, `∏_v Pic⁰(C_v)` (BLR §9.2, Corollary 11). The proof glues translates of one chart:
* `Pic⁰` is a Zariski sheaf (`RelPic.isZariskiSheaf`);
* an open part `W` of the symmetric power of the smooth locus is an open subfunctor
  (`RelPic.exists_isOpenChart`, BLR 9.3/4–9.3/6, pp. 255–257);
* translates of `W` by points of `W(R)` cover `Pic⁰` (`RelPic.IsOpenChart.exists_translate`); this
  uses the representability of `Pic⁰` of both fibres over their fields
  (`ReducedCurve.exists_representsZero`, and openai/math's `PicCore.Picard.exists_rep` for the
  generic fibre);
* the functor is separated (`RelPic.isSeparatedFunctor`);
* a Zariski sheaf covered by finitely many open charts and separated is represented
  (`RelPic.exists_representsZero_of_isCoveredBy`).
Searched Mathlib, TauCeti and openai/math: none represents a Picard functor over a base that is
not a field. The proof below assembles the pieces. -/
theorem exists_representsZero_of_h1_eq {R : Type} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [HenselianLocalRing R]
    [IsAlgClosed (IsLocalRing.ResidueField R)] (𝒳 : SFT (Spec (.of R))) [IsProjective 𝒳.π]
    [Flat 𝒳.π] [GeometricallyConnected 𝒳.π] [GeometricallyReduced 𝒳.π]
    [Smooth (genericFibre 𝒳).π] (hd : topologicalKrullDim (specialFibre 𝒳).X = 1)
    (s : SFT.base _ ⟶ 𝒳) {V : Type} [Fintype V]
    {C : V → SmoothProjCurve (IsLocalRing.ResidueField R)} (ν : ∀ v, (C v).toSFT ⟶ specialFibre 𝒳)
    (hν : ReducedCurve.IsNormalization ν)
    (hh : ReducedCurve.h1 (specialFibre 𝒳) = ∑ v, ReducedCurve.h1 (C v).toSFT) :
    ∃ (𝒥 : AGp (Spec (.of R))) (P : Lines 𝒳 (RelPic.over 𝒥.alg)), RepresentsZero 𝒳 s 𝒥 P := by
  have : IsProper 𝒳.π := IsProjective.isProper _
  obtain ⟨W, Q, hc, hW, hW'⟩ := exists_isOpenChart 𝒳 hd s ν hν hh
  have hs : ∃ (y : PicCore.star _ ⟶ specialFibre 𝒳) (D : AGp (Sp (IsLocalRing.ResidueField R)))
      (P : PicCore.Lines (specialFibre 𝒳) (PicCore.over D.alg)),
      PicCore.RepresentsZero (specialFibre 𝒳) y D P := by
    have : IsProper (specialFibre 𝒳).π := by dsimp [specialFibre, SFT.baseChange]; infer_instance
    have : IsReduced (specialFibre 𝒳).X :=
      GeometricallyReduced.geometrically_isReduced (f := 𝒳.π) _ _ _ (.of_hasPullback _ _)
    have : ConnectedSpace (specialFibre 𝒳).X :=
      GeometricallyConnected.geometrically_connectedSpace _ _ _ (.of_hasPullback _ _)
    obtain ⟨D, P, r⟩ := ReducedCurve.exists_representsZero hd ν hν hh
      ((SFT.baseChangeBaseIso _).inv ≫ s.baseChange _)
    exact ⟨_, D, P, r⟩
  have hη : ∃ (y : PicCore.star _ ⟶ genericFibre 𝒳) (D : AGp (Sp (FractionRing R)))
      (P : PicCore.Lines (genericFibre 𝒳) (PicCore.over D.alg)),
      PicCore.RepresentsZero (genericFibre 𝒳) y D P := by
    have : IsProjective (genericFibre 𝒳).π := by
      dsimp [genericFibre, SFT.baseChange]; infer_instance
    have : GeometricallyConnected (genericFibre 𝒳).π := by
      dsimp [genericFibre, SFT.baseChange]; infer_instance
    obtain ⟨D, P, -, -, r⟩ := PicCore.Picard.exists_rep (genericFibre 𝒳)
      ((SFT.baseChangeBaseIso _).inv ≫ s.baseChange _)
    exact ⟨_, D, P, r⟩
  obtain ⟨n, w, hw⟩ := hc.exists_translate hd hs hη
  have ha : ∀ i, Neutral 𝒳 (specializeLine 𝒳 (w i) Q) ∧ Based 𝒳 s (specializeLine 𝒳 (w i) Q) :=
    fun i ↦ ⟨Neutral.specialize _ hc.neutral _, Based.specialize _ _ _ hc.based⟩
  refine exists_representsZero_of_isCoveredBy 𝒳 s (isZariskiSheaf 𝒳 s) (fun _ ↦ W)
    (fun i ↦ Q + specializeLine 𝒳 (toBaseOver _) (specializeLine 𝒳 (w i) Q))
    (fun i ↦ hc.translate (ha i).1 (ha i).2) ?_ (isSeparatedFunctor 𝒳 hd s)
  intro T L hL hLs t
  obtain ⟨i, V, g, htV, hg⟩ := hw L hL hLs t
  refine ⟨i, V, g, htV, ?_⟩
  rw [map_add, hg]
  simp only [map_sub, specializeLine_specializeLine, comp_toBaseOver_assoc, sub_add_cancel]

end SectionConjecture.RelPic
