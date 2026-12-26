import Mathlib.Combinatorics.Quiver.ReflQuiver
import SectionConjecture.Standard.RelativePicFunctor
import SectionConjecture.Standard.RelativePicParam
import OAI.NumberTheory.Transcendence.PeriodRelations.Picard.Moduli.Families

/-!
# The rigidified `Pic⁰` is a Zariski sheaf

Open subschemes of a parameter scheme as parameter schemes (`RelPic.restrictTo`), and the
Zariski sheaf property of neutral based families: they are determined locally
(`RelPic.based_family_ext`) and glue (`RelPic.isZariskiSheaf_of_isIso`) when the structure map
universally induces an isomorphism on global sections. These come from `RelativePicGluing.lean`
and `RelativePicChart.lean`, so that `RelativePicChart.lean` can use them.
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry OAI.NumberTheory.Transcendence
open OAI.AlgebraicGeometry.FunctionFieldBSD

namespace SectionConjecture.RelPic

section Charts

variable {S : Scheme.{0}} (𝒳 : SFT S) (s : SFT.base S ⟶ 𝒳)

/-- An open subscheme `V ⊆ T` as a parameter scheme. -/
abbrev restrictTo (T : Over S) (V : T.left.Opens) : Over S :=
  Over.mk (V.ι ≫ T.hom)

/-- The inclusion of an open subscheme `V ⊆ T` of parameter schemes. -/
abbrev restrictToι (T : Over S) (V : T.left.Opens) : restrictTo T V ⟶ T :=
  Over.homMk V.ι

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
/-- **Neutral based families are determined locally**: two based families on `𝒳 ×_S T` that
agree on the members of an open cover of `T` are equal, if the structure map universally
induces an isomorphism on global sections. The section rigidifies the transition maps, which
are then unique. S. Bosch, W. Lütkebohmert, M. Raynaud, *Néron Models*, §8.1, Proposition 4.
-/
theorem based_family_ext {T : Over S} {ι : Type} (U : ι → T.left.Opens)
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

end SectionConjecture.RelPic
