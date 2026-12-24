import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.DescChar
import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.DualProof
import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.Image
import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.IsogenyProof
import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.Rigid
import OAI.AlgebraicGeometry.FunctionFieldBSD.EtaleCohomology.DescProof
import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.HopProof
import OAI.AlgebraicGeometry.FunctionFieldBSD.PicardSchemes.Descent
import OAI.AlgebraicGeometry.FunctionFieldBSD.PicardSchemes.Morph
import OAI.AlgebraicGeometry.FunctionFieldBSD.PicardSchemes.Projective
import OAI.AlgebraicGeometry.FunctionFieldBSD.PicardSchemes.Rep
import OAI.AlgebraicGeometry.FunctionFieldBSD.PicardSchemes.Tangent
import OAI.AlgebraicGeometry.FunctionFieldBSD.Resolution.Instance
import OAI.AlgebraicGeometry.FunctionFieldBSD.WeilRestriction.Representation
import OAI.NumberTheory.Transcendence.Geo.Smooth.Reduced
import OAI.NumberTheory.Transcendence.MixedTate.AV.CoverageDimension

/-!
# A Picard scheme over the ground field without a chosen point

Choose a point after a finite extension. Over that extension the neutral
families modulo twists are represented by the pointed Picard scheme.
Use Weil restriction for the cover and its double overlap. The kernel of
the difference of the two maps then represents descent data over the ground
field. Over any field with a point these data recover the based families
by faithfully flat descent. In particular the finite extension can be
inseparable. This constructs the Picard scheme used for `Phase2.jacobiansExist`.
-/

noncomputable section

set_option maxHeartbeats 400000

namespace SectionConjecture.JacobianExistence
open CategoryTheory Limits AlgebraicGeometry OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.AGp
open OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods
open OAI.AlgebraicGeometry.FunctionFieldBSD OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore

variable {k K : Type} [Field k] [Field K]

attribute [local implicit_reducible] SFT.prod SFT.baseChange

variable {X : SchFT k} {x : star k ⟶ X} {D : AGp (Sp k)}

variable {T U V : Over (Sp k)} {X' : SchFT K} {i : Sp K ⟶ Sp k}

/-- Families of line bundles modulo twists from the parameter scheme. -/
abbrev Tw (X : SchFT k) (T : Over (Sp k)) := Lines X T ⧸ (twist X (T := T)).range
/-- The quotient map to families modulo twists. -/
def Tw.mk (X : SchFT k) (T : Over (Sp k)) : Lines X T →+ Tw X T := QuotientAddGroup.mk' _

/-- Two families have the same class precisely when they differ by a twist. -/
lemma Tw.mk_eq {L M : Lines X T} :
    Tw.mk X T L = Tw.mk X T M ↔ ∃ s : T.left.Pic, L = M + twist X (T := T) s := by
  rw [eq_comm]
  refine QuotientAddGroup.eq.trans ⟨?_, ?_⟩
  · rintro ⟨s, hs⟩; exact ⟨s, by rw [hs]; abel⟩
  · rintro ⟨s, rfl⟩; exact ⟨s, by abel⟩

/-- Pullback in the parameter scheme descends to twist classes. -/
def Tw.pull (X : SchFT k) (f : T ⟶ U) : Tw X U →+ Tw X T :=
  QuotientAddGroup.map _ _ (specializeLine X f) (by
    rintro _ ⟨s, rfl⟩; exact ⟨f.left.picMap s, (specialize_twist f s).symm⟩)

/-- Compute pullback on a representative. -/
lemma Tw.pull_mk (f : T ⟶ U) (L : Lines X U) :
    Tw.pull X f (Tw.mk X U L) = Tw.mk X T (specializeLine X f L) := rfl

/-- Successive pullbacks agree with pullback along the composite. -/
lemma Tw.pull_pull (f : T ⟶ U) (g : U ⟶ V) (a : Tw X V) :
    Tw.pull X f (Tw.pull X g a) = Tw.pull X (f ≫ g) a := by
  obtain ⟨L, rfl⟩ := QuotientAddGroup.mk'_surjective _ a
  exact congrArg (Tw.mk X T) (specializeLine_specializeLine f g L)

/-- A twist from the base is neutral on geometric fibres. -/
lemma neutral_twist (s : T.left.Pic) : Neutral X (twist X (T := T) s) := by
  intro Ω _ _ i t
  have : Unique (Over.mk i).left := inferInstanceAs (Unique (Sp Ω))
  rw [specialize_twist, (Over.mk i).left.pic_subsingleton.elim (t.left.picMap s) 0, map_zero]
  exact algTrivial_zero

/-- The subgroup of geometrically neutral families. -/
def neutralLines (X : SchFT k) (T : Over (Sp k)) : AddSubgroup (Lines X T) where
  carrier := {L | Neutral X L}
  add_mem' := Neutral.add
  neg_mem' := Neutral.neg
  zero_mem' := neutral_zero X T

/-- Neutral families modulo twists from the parameter scheme. -/
def TwZero (X : SchFT k) (T : Over (Sp k)) : AddSubgroup (Tw X T) :=
  (neutralLines X T).map (Tw.mk X T)

/-- A family belongs to the neutral component precisely when its twist class does. -/
lemma mk_mem {L : Lines X T} : Tw.mk X T L ∈ TwZero X T ↔ Neutral X L := by
  refine ⟨?_, fun h => ⟨L, h, rfl⟩⟩
  rintro ⟨M, hM, e⟩
  obtain ⟨s, rfl⟩ := Tw.mk_eq.mp e.symm
  exact Neutral.add hM (neutral_twist s)

/-- Pullback preserves neutral twist classes. -/
lemma TwZero.pull {a : Tw X U} (f : T ⟶ U) (h : a ∈ TwZero X U) :
    Tw.pull X f a ∈ TwZero X T := by
  obtain ⟨M, hM, rfl⟩ := h; exact ⟨_, Neutral.specialize hM f, rfl⟩

/-- A twist class has at most one representative based at the chosen point. -/
lemma based_ext {L M : Lines X T} (hL : Based X x L) (hM : Based X x M)
    (h : Tw.mk X T L = Tw.mk X T M) : L = M := by
  obtain ⟨s, e⟩ := Tw.mk_eq.mp h
  rw [← hL.normalize_eq, e, map_add, normalize_twist, add_zero, hM.normalize_eq]

/-- Change of ground field carries a twist to the corresponding twist. -/
lemma promote_twist (c : SFT.Cart i X' X) (T' : Over (Sp K)) (s : T'.left.Pic) :
    promote c T' (twist X (T := down i T') s) = twist X' (T := T') s := by
  simp only [promote_apply, twist, Scheme.Hom.picMap_picMap]
  rw [promoteIso_snd]

variable {D' : AGp (Sp K)} {P' : Lines X' (PicCore.over D'.alg)} {x' : star K ⟶ X'}

/-- Read a point of the Picard scheme as a family modulo twists. -/
def readQ (c : SFT.Cart i X' X) (P' : Lines X' (PicCore.over D'.alg)) {u : T.left ⟶ Sp K}
    (hu : u ≫ i = T.hom) (a : Sec D' u) : Tw X T :=
  Tw.mk X T (specializeLine X
    (Over.homMk a.hom (show a.hom ≫ D'.alg.π ≫ i = _ by rw [← Category.assoc, a.over, hu]) :
      T ⟶ down i (PicCore.over D'.alg)) ((promote c (PicCore.over D'.alg)).symm P'))

/-- Reading the family commutes with pullback. -/
lemma readQ_nat (c : SFT.Cart i X' X) {t : T.left ⟶ Sp K} {u : U.left ⟶ Sp K} (f : T ⟶ U)
    (hf : f.left ≫ u = t) (ht : t ≫ i = T.hom) (hu : u ≫ i = U.hom) (a : Sec D' u) :
    Tw.pull X f (readQ c P' hu a) = readQ c P' ht (Sec.pull f.left hf a) :=
  congrArg (Tw.mk X T) (specializeLine_specializeLine ..)

/-- Identify the class read over the extension with the based family. -/
lemma readQ_down (c : SFT.Cart i X' X) (r : RepresentsZero X' x' D' P') (T' : Over (Sp K))
    (a : Sec D' T'.hom) : readQ (T := down i T') c P' rfl a =
      Tw.mk X _ ((promote c T').symm (r.equiv T' a).val) := by
  refine congrArg (Tw.mk X _) ((promote c T').injective ?_)
  rw [AddEquiv.apply_symm_apply]
  change promote c T' (specializeLine X (downMap i (secOver D' T' a)) _) =
    specializeLine X' (secOver D' T' a) P'
  rw [← specialize_promote, AddEquiv.apply_symm_apply]

/-- The Picard scheme represents neutral twist classes over the field of the point. -/
lemma readQ_spec (c : SFT.Cart i X' X) (r : RepresentsZero X' x' D' P') :
    ∀ (T : Over (Sp k)) (u : T.left ⟶ Sp K) (hu : u ≫ i = T.hom),
      (∀ a b, readQ c P' hu (a + b) = readQ c P' hu a + readQ c P' hu b) ∧
      (∀ a, readQ c P' hu a ∈ TwZero X T) ∧ Function.Injective (readQ c P' hu) ∧
      ∀ t ∈ TwZero X T, ∃ a, readQ c P' hu a = t := by
  suffices h : ∀ T' : Over (Sp K),
      (∀ a b, readQ (T := down i T') (u := T'.hom) c P' rfl (a + b) =
        readQ (T := down i T') c P' rfl a + readQ (T := down i T') c P' rfl b) ∧
      (∀ a, readQ (T := down i T') (u := T'.hom) c P' rfl a ∈ TwZero X _) ∧
      Function.Injective (readQ (T := down i T') (u := T'.hom) c P' rfl) ∧
      ∀ t ∈ TwZero X (down i T'), ∃ a, readQ (T := down i T') (u := T'.hom) c P' rfl a = t by
    rintro ⟨Z, _, t⟩ u hu
    change Z ⟶ Sp K at u
    change u ≫ i = t at hu
    subst t
    exact h (Over.mk u)
  intro T'
  refine ⟨fun a b => ?_, fun a => ?_, fun a b h => ?_, ?_⟩
  · simp only [readQ_down c r, map_add, AddSubgroup.coe_add]
  · rw [readQ_down c r, mk_mem, ← neutral_promote c, AddEquiv.apply_symm_apply]
    exact (r.equiv T' a).prop.1
  · rw [readQ_down c r, readQ_down c r] at h
    obtain ⟨s, hs⟩ := Tw.mk_eq.mp h
    have h' := congrArg (promote c T') hs
    rw [map_add, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, promote_twist] at h'
    exact (r.equiv T').injective (Subtype.ext
      (based_ext (r.equiv T' a).prop.2 (r.equiv T' b).prop.2 (Tw.mk_eq.mpr ⟨s, h'⟩)))
  · rintro _ ⟨N, hN, rfl⟩
    obtain ⟨a, ha⟩ := (r.equiv T').surjective ⟨normalize x' (promote c T' N),
      (neutral_normalize _ _).mpr ((neutral_promote c N).mpr hN), based_normalize _ _⟩
    refine ⟨a, ?_⟩
    rw [readQ_down c r, ha, Tw.mk_eq]
    refine ⟨-atBase x' (promote c T' N), (promote c T').injective ?_⟩
    rw [map_add, AddEquiv.apply_symm_apply, promote_twist, map_neg]
    exact (PicCore.normalize_apply ..).trans (sub_eq_add_neg _ _)

/-- Sections over the extension correspond to neutral twist classes. -/
noncomputable def readEquiv (c : SFT.Cart i X' X) (r : RepresentsZero X' x' D' P')
    {u : T.left ⟶ Sp K} (hu : u ≫ i = T.hom) : Sec D' u ≃+ TwZero X T :=
  AddEquiv.ofBijective ((AddMonoidHom.mk' (readQ c P' hu) (readQ_spec c r T u hu).1).codRestrict
      _ (readQ_spec c r T u hu).2.1)
    ⟨fun _ _ h => (readQ_spec c r T u hu).2.2.1 (congrArg Subtype.val h),
     fun t => ((readQ_spec c r T u hu).2.2.2 t.1 t.2).imp fun _ h => Subtype.ext h⟩

/-- Representability of neutral twist classes after a fixed change of parameter. -/
structure TwRep (X : SchFT k) (S : Over (Sp k)) (A : AGp (Sp k)) where
  e (T : Over (Sp k)) : Sec A T.hom ≃+ TwZero X (T ⨯ S)
  nat {T U : Over (Sp k)} (f : T ⟶ U) (a : Sec A U.hom) :
    Tw.pull X (prod.map f (𝟙 S)) (e U a).val = (e T (Sec.pull f.left (Over.w f) a)).val

/-- Weil restriction represents the functor of neutral classes on the product. -/
lemma exists_twRep (c : SFT.Cart i X' X) (r : RepresentsZero X' x' D' P')
    [IsProjective D'.alg.π] (S : Over (Sp k)) [IsFinite S.hom] [Flat S.hom]
    (s : S ⟶ Over.mk i) : ∃ A, Nonempty (TwRep X S A) := by
  let G := D'.baseChange s.left
  let b := D'.cart s.left
  have : IsProjective G.alg.π := MorphismProperty.of_isPullback b.alg.pb inferInstance
  obtain ⟨A, ⟨w⟩⟩ := WeilTheory.exists_res S.hom G (IsProjective.isQuasiProjective _)
  let u (T : Over (Sp k)) := (prod.snd : T ⨯ S ⟶ S).left ≫ s.left
  have hu (T) : u T ≫ i = (T ⨯ S).hom := Over.w (prod.snd ≫ s)
  refine ⟨A, ⟨⟨fun T => (w.equiv (prod_pb T S)).trans
    ((Sec.cart b rfl).trans (readEquiv c r (hu T))), ?_⟩⟩⟩
  intro T U f a
  have hs := congrArg Over.Hom.left ((prod.map_snd f (𝟙 S)).trans (Category.comp_id _))
  rw [Over.comp_left] at hs
  have hu' : (prod.map f (𝟙 S)).left ≫ u U = u T :=
    (Category.assoc ..).symm.trans (hs =≫ s.left)
  refine (readQ_nat c (prod.map f (𝟙 S)) hu' (hu T) (hu U)
    (Sec.cart b rfl (w.proj _ (prod_pb U S).w a))).trans ?_
  rw [Sec.pull_cart _ hs, ← w.natural (prod_pb U S).w (prod_pb T S).w (Over.w f) hs
    (congrArg Over.Hom.left (prod.map_fst f (𝟙 S)).symm)]
  rfl

/-- A map of parameter schemes induces a morphism between representing groups. -/
lemma exists_along {S S' : Over (Sp k)} {A A' : AGp (Sp k)} (r : TwRep X S A)
    (r' : TwRep X S' A') (p : S' ⟶ S) : ∃ g : A ⟶ A', ∀ (T : Over (Sp k)) (a : Sec A T.hom),
      (r'.e T (Sec.map g a)).val = Tw.pull X (prod.map (𝟙 T) p) (r.e T a).val := by
  let v (T : Over (Sp k)) : Sec A T.hom →+ Sec A' T.hom :=
    (r'.e T).symm.toAddMonoidHom.comp
      (((Tw.pull X (prod.map (𝟙 T) p)).comp ((TwZero X _).subtype.comp
        (r.e T).toAddMonoidHom)).codRestrict (TwZero X (T ⨯ S')) fun a => TwZero.pull _ (r.e T a).property)
  have hv (T) (a : Sec A T.hom) : (r'.e T (v T a)).val =
      Tw.pull X (prod.map (𝟙 T) p) (r.e T a).val :=
    congrArg Subtype.val ((r'.e T).apply_symm_apply _)
  obtain ⟨g, hg⟩ := yoneda_sec v (by
    intro T U f a
    apply (r'.e T).injective
    apply Subtype.ext
    rw [← r'.nat, hv, hv, ← r.nat, Tw.pull_pull, Tw.pull_pull, prod.map_map, prod.map_map]
    simp only [Category.id_comp, Category.comp_id])
  exact ⟨g, fun T a => by rw [hg, hv]⟩

/-- The first projection from the double overlap over a varying base. -/
abbrev p₁ (i : Sp K ⟶ Sp k) (T : Over (Sp k)) :
    T ⨯ (Over.mk i ⨯ Over.mk i) ⟶ T ⨯ Over.mk i := prod.map (𝟙 T) prod.fst
/-- The second projection from the double overlap over a varying base. -/
abbrev p₂ (i : Sp K ⟶ Sp k) (T : Over (Sp k)) :
    T ⨯ (Over.mk i ⨯ Over.mk i) ⟶ T ⨯ Over.mk i := prod.map (𝟙 T) prod.snd

/-- Neutral classes over `T ⨯ K` with equal pullbacks to `T ⨯ K ⨯ K`. -/
def Desc (X : SchFT k) (i : Sp K ⟶ Sp k) (T : Over (Sp k)) : AddSubgroup (Tw X (T ⨯ Over.mk i)) :=
  TwZero X _ ⊓ (Tw.pull X (p₁ i T) - Tw.pull X (p₂ i T)).ker

/-- The two conditions for a neutral twist class with descent data. -/
lemma mem_desc {a : Tw X (T ⨯ Over.mk i)} : a ∈ Desc X i T ↔
    a ∈ TwZero X _ ∧ Tw.pull X (p₁ i T) a = Tw.pull X (p₂ i T) a :=
  and_congr_right' (AddMonoidHom.mem_ker.trans sub_eq_zero)

/-- The kernel of the difference of the overlap maps represents descent data. -/
lemma exists_descRep [IsFinite i] (c : SFT.Cart i X' X) (r : RepresentsZero X' x' D' P')
    [IsProjective D'.alg.π] :
    ∃ (E : AGp (Sp k)) (e : ∀ T : Over (Sp k), Sec E T.hom ≃+ Desc X i T),
      ∀ {T U : Over (Sp k)} (f : T ⟶ U) (a : Sec E U.hom),
        Tw.pull X (prod.map f (𝟙 _)) (e U a).val =
          (e T (Sec.pull f.left (Over.w f) a)).val := by
  let S := Over.mk i
  have : IsFinite S.hom := inferInstanceAs (IsFinite i)
  have : IsFinite (prod.fst : S ⨯ S ⟶ S).left :=
    MorphismProperty.of_isPullback (prod_pb S S).flip inferInstance
  have : IsFinite (S ⨯ S).hom := by
    rw [← Over.w (prod.fst : S ⨯ S ⟶ S)]; infer_instance
  obtain ⟨A₀, ⟨r₀⟩⟩ := exists_twRep c r S (𝟙 S)
  obtain ⟨A₁, ⟨r₁⟩⟩ := exists_twRep c r (S ⨯ S) prod.fst
  obtain ⟨f, hf⟩ := exists_along r₀ r₁ prod.fst
  obtain ⟨g, hg⟩ := exists_along r₀ r₁ prod.snd
  have hk := isKernel_ι (f - g)
  have hz (T : Over (Sp k)) (a : Sec A₀ T.hom) :
      Sec.map (f - g) a = 0 ↔ (r₀.e T a).val ∈ Desc X i T := by
    rw [Sec.map_subHom, sub_eq_zero, mem_desc, ← (r₁.e T).injective.eq_iff,
      Subtype.ext_iff, hf, hg]
    exact (and_iff_right (r₀.e T a).2).symm
  let φ (T : Over (Sp k)) : Sec (kernel (f - g)) T.hom →+ Desc X i T :=
    ((TwZero X _).subtype.comp ((r₀.e T).toAddMonoidHom.comp
      (Sec.map (kernel.ι (f - g))))).codRestrict _
        fun a => (hz T _).mp ((hk.exact_sec _).mpr ⟨a, rfl⟩)
  refine ⟨kernel (f - g), fun T => AddEquiv.ofBijective (φ T) ⟨fun a b h => ?_, ?_⟩, ?_⟩
  · have hval := congrArg (fun z : Desc X i T => z.val) h
    exact hk.inj_sec ((r₀.e T).injective (Subtype.ext hval))
  · rintro ⟨t, ht⟩
    obtain ⟨a, ha⟩ := (r₀.e T).surjective ⟨t, (mem_desc.mp ht).1⟩
    have hat : (r₀.e T a).val = t := congrArg Subtype.val ha
    obtain ⟨z, rfl⟩ := (hk.exact_sec a).mp ((hz T a).mpr (hat ▸ ht))
    exact ⟨z, Subtype.ext hat⟩
  · intro T U h a
    change Tw.pull X _ (r₀.e U (Sec.map _ a)).val = (r₀.e T (Sec.map _ (Sec.pull _ _ a))).val
    rw [r₀.nat, Sec.pull_map]

-- Pointed base-change comparison.
section Point
variable {L : Type} [Field L] {j : Sp L ⟶ Sp k} {Y : SchFT L} {x₀ : star L ⟶ Y}

private local instance (T : Over (Sp k)) (i : Sp K ⟶ Sp k) :
    Flat (prod.fst : T ⨯ Over.mk i ⟶ T).left :=
  MorphismProperty.of_isPullback (prod_pb T (Over.mk i)).flip (inferInstanceAs (Flat i))

private local instance (T : Over (Sp k)) (i : Sp K ⟶ Sp k) :
    Surjective (prod.fst : T ⨯ Over.mk i ⟶ T).left :=
  MorphismProperty.of_isPullback (prod_pb T (Over.mk i)).flip (inferInstanceAs (Surjective i))

private local instance (T : Over (Sp k)) (i : Sp K ⟶ Sp k) :
    QuasiCompact (prod.fst : T ⨯ Over.mk i ⟶ T).left :=
  MorphismProperty.of_isPullback (prod_pb T (Over.mk i)).flip (inferInstanceAs (QuasiCompact i))

private lemma pb_double (T S : Over (Sp k)) :
    IsPullback (prod.map (𝟙 T) (prod.fst : S ⨯ S ⟶ S)) (prod.map (𝟙 T) prod.snd)
      prod.fst prod.fst := by
  refine IsPullback.mk' (by rw [prod.map_fst, prod.map_fst]) ?_ ?_
  · intro Z a b e f
    refine prod.hom_ext ?_ (prod.hom_ext ?_ ?_)
    · simpa using e =≫ prod.fst
    · simpa using e =≫ prod.snd
    · simpa using f =≫ prod.snd
  · intro Z a b e
    refine ⟨prod.lift (a ≫ prod.fst) (prod.lift (a ≫ prod.snd) (b ≫ prod.snd)),
      prod.hom_ext ?_ ?_, prod.hom_ext ?_ ?_⟩ <;> simp [e]

/-- `T ×_k K`, seen over `L`. -/
abbrev up (i : Sp K ⟶ Sp k) (j : Sp L ⟶ Sp k) (T : Over (Sp L)) : Over (Sp L) :=
  Over.mk ((prod.fst : down j T ⨯ Over.mk i ⟶ down j T).left ≫ T.hom)
/-- The projection from the base-changed cover to the parameter scheme. -/
abbrev upFst (i : Sp K ⟶ Sp k) (j : Sp L ⟶ Sp k) (T : Over (Sp L)) : up i j T ⟶ T :=
  Over.homMk (prod.fst : down j T ⨯ Over.mk i ⟶ down j T).left rfl

/-- The two structure maps of the base-changed cover agree over the ground field. -/
lemma up_w (T : Over (Sp L)) : (up i j T).hom ≫ j = (down j T ⨯ Over.mk i).hom :=
  (Category.assoc ..).trans (Over.w (prod.fst : down j T ⨯ Over.mk i ⟶ down j T))
/-- Identify the cover with the product after forgetting the extended field. -/
abbrev ω (i : Sp K ⟶ Sp k) (j : Sp L ⟶ Sp k) (T : Over (Sp L)) :
    down j (up i j T) ⟶ down j T ⨯ Over.mk i :=
  Over.homMk (𝟙 (down j T ⨯ Over.mk i).left) (by
    change 𝟙 (down j T ⨯ Over.mk i).left ≫ (down j T ⨯ Over.mk i).hom = _
    rw [Category.id_comp]
    exact (up_w (i := i) (j := j) T).symm)
/-- The reverse map to the cover from the product. -/
abbrev ω' (i : Sp K ⟶ Sp k) (j : Sp L ⟶ Sp k) (T : Over (Sp L)) :
    down j T ⨯ Over.mk i ⟶ down j (up i j T) :=
  Over.homMk (𝟙 (down j T ⨯ Over.mk i).left) (by
    change 𝟙 (down j T ⨯ Over.mk i).left ≫ (up i j T).hom ≫ j = _
    rw [Category.id_comp]
    exact up_w (i := i) (j := j) T)
/-- The comparison map respects projection to the parameter scheme. -/
lemma ω_fst (T : Over (Sp L)) : ω i j T ≫ prod.fst = downMap j (upFst i j T) :=
  Over.OverMorphism.ext (Category.id_comp _)
/-- The comparison map has a section. -/
lemma ω'_ω (T : Over (Sp L)) : ω' i j T ≫ ω i j T = 𝟙 _ :=
  Over.OverMorphism.ext (Category.id_comp _)

private local instance (T : Over (Sp L)) (i : Sp K ⟶ Sp k) (j : Sp L ⟶ Sp k) :
    Flat (upFst i j T).left :=
  inferInstanceAs (Flat (prod.fst : down j T ⨯ Over.mk i ⟶ down j T).left)

private local instance (T : Over (Sp L)) (i : Sp K ⟶ Sp k) (j : Sp L ⟶ Sp k) :
    Surjective (upFst i j T).left :=
  inferInstanceAs (Surjective (prod.fst : down j T ⨯ Over.mk i ⟶ down j T).left)

private local instance (T : Over (Sp L)) (i : Sp K ⟶ Sp k) (j : Sp L ⟶ Sp k) :
    QuasiCompact (upFst i j T).left :=
  inferInstanceAs (QuasiCompact (prod.fst : down j T ⨯ Over.mk i ⟶ down j T).left)

variable (d : SFT.Cart j Y X)

/-- Pull a based family over `L` to a twist class over `T ×_k K`. -/
noncomputable def cls (i : Sp K ⟶ Sp k) (T : Over (Sp L)) :
    Lines Y T →+ Tw X (down j T ⨯ Over.mk i) :=
  (Tw.mk X _).comp ((specializeLine X prod.fst).comp (promote d T).symm.toAddMonoidHom)

private lemma cls_apply (T : Over (Sp L)) (N : Lines Y T) :
    cls d i T N = Tw.mk X (down j T ⨯ Over.mk i)
      (specializeLine X (prod.fst : down j T ⨯ Over.mk i ⟶ down j T) ((promote d T).symm N)) :=
  rfl

/-- Compare specialization on the cover with change of ground field. -/
lemma promote_ω (T : Over (Sp L)) (M : Lines Y T) :
    promote d (up i j T) (specializeLine X (ω i j T)
      (specializeLine X prod.fst ((promote d T).symm M))) = specializeLine Y (upFst i j T) M := by
  rw [specializeLine_specializeLine, ω_fst, ← specialize_promote, AddEquiv.apply_symm_apply]

variable [IsProjective Y.π] [Smooth Y.π] [ConnectedSpace Y.X]

/-- Pullback to the cover distinguishes families based at a given point. -/
lemma cls_inj {T : Over (Sp L)} {M N : Lines Y T} (hM : Based Y x₀ M) (hN : Based Y x₀ N)
    (h : cls d i T M = cls d i T N) : M = N := by
  simp only [cls_apply] at h
  obtain ⟨s, hs⟩ := Tw.mk_eq.mp h
  apply based_inj (upFst i j T) hM hN
  apply based_ext (hM.specialize _) (hN.specialize _)
  refine Tw.mk_eq.mpr ⟨(ω i j T).left.picMap s, ?_⟩
  have := congrArg (fun F => promote d (up i j T) (specializeLine X (ω i j T) F)) hs
  simp only [map_add, specialize_twist, promote_twist] at this
  exact (promote_ω d T M).symm.trans (this.trans (congrArg (· + _) (promote_ω d T N)))

/-- Every neutral class with descent data comes from a based family. -/
lemma cls_surj [FPQC] [IsIntegralHom i] {T : Over (Sp L)} {z : Tw X (down j T ⨯ Over.mk i)}
    (hz : z ∈ Desc X i (down j T)) : ∃ N ∈ picZero Y x₀ T, cls d i T N = z := by
  obtain ⟨⟨M₀, hM₀, rfl⟩, hz⟩ := mem_desc.mp hz
  let T₁ := down j T
  let π : T₁ ⨯ Over.mk i ⟶ T₁ := prod.fst
  let W := up i j T
  let M₁ : Lines Y W := promote d W (specializeLine X (ω i j T) M₀)
  let M : Lines Y W := normalize x₀ M₁
  -- double overlap, over `L`
  have h12 : (p₂ i T₁) ≫ π = (p₁ i T₁) ≫ π := by simp only [π, prod.map_fst]
  let V' : Over (Sp L) := Over.mk ((p₁ i T₁).left ≫ π.left ≫ T.hom)
  let p' : V' ⟶ W := Over.homMk (p₁ i T₁).left rfl
  let q' : V' ⟶ W := Over.homMk (p₂ i T₁).left (by
    have := congrArg Over.Hom.left h12
    simp only [Over.comp_left] at this
    exact (reassoc_of% this) T.hom)
  let ωV : down j V' ⟶ T₁ ⨯ (Over.mk i ⨯ Over.mk i) := Over.homMk (𝟙 _) (by
    rw [Category.id_comp, ← Over.w (p₁ i T₁), ← up_w T]
    exact (Category.assoc ..).symm)
  have hp : IsPullback p' q' (upFst i j T) (upFst i j T) := by
    have hs := (pb_double (T := T₁) (S := Over.mk i)).map (Over.forget _)
    refine IsPullback.mk' (Over.OverMorphism.ext hs.w) (fun Z a b h₁ h₂ =>
      Over.OverMorphism.ext (hs.hom_ext (congrArg Over.Hom.left h₁)
        (congrArg Over.Hom.left h₂))) ?_
    intro Z a b h
    have hl := hs.lift_fst a.left b.left (congrArg Over.Hom.left h)
    exact ⟨Over.homMk (hs.lift a.left b.left (congrArg Over.Hom.left h))
      ((Category.assoc ..).symm.trans ((congrArg (· ≫ π.left ≫ T.hom) hl).trans (Over.w a))),
      Over.OverMorphism.ext hl, Over.OverMorphism.ext (hs.lift_snd ..)⟩
  have hco : specializeLine Y p' M = specializeLine Y q' M := by
    obtain ⟨s, hs⟩ := Tw.mk_eq.mp hz
    have e (f : V' ⟶ W) (g : T₁ ⨯ (Over.mk i ⨯ Over.mk i) ⟶ T₁ ⨯ Over.mk i)
        (hfg : ωV ≫ g = downMap j f ≫ ω i j T) :
        promote d V' (specializeLine X ωV (specializeLine X g M₀)) = specializeLine Y f M₁ := by
      rw [specializeLine_specializeLine, hfg, ← specializeLine_specializeLine,
        ← specialize_promote]
    have h := congrArg (fun F => promote d V' (specializeLine X ωV F)) hs
    simp only [map_add, specialize_twist, promote_twist] at h
    rw [e p' _ (Over.OverMorphism.ext ((Category.id_comp _).trans (Category.comp_id _).symm)),
      e q' _ (Over.OverMorphism.ext ((Category.id_comp _).trans (Category.comp_id _).symm))] at h
    change specializeLine Y p' (normalize x₀ M₁) = specializeLine Y q' (normalize x₀ M₁)
    rw [specialize_normalize, specialize_normalize, h, map_add, normalize_twist, add_zero]
  obtain ⟨N, hNb, hN⟩ := based_descends (upFst i j T) hp (based_normalize x₀ M₁) hco
  -- `π^* N` and `M₀` differ by a twist
  have hdiff : specializeLine X π ((promote d T).symm N) =
      M₀ + twist X ((ω' i j T).left.picMap (-atBase x₀ M₁)) := by
    have h : specializeLine X (ω i j T) (specializeLine X π ((promote d T).symm N)) =
        specializeLine X (ω i j T) M₀ + twist X (T := down j W) (-atBase x₀ M₁) := by
      apply (promote d W).injective
      rw [map_add, promote_twist, map_neg]
      exact (promote_ω d T N).trans (hN.trans ((PicCore.normalize_apply ..).trans (sub_eq_add_neg _ _)))
    have := congrArg (specializeLine X (ω' i j T)) h
    simpa only [map_add, specialize_twist, specializeLine_specializeLine, ω'_ω,
      specializeLine_id, reassoc_of% (ω'_ω (i := i) (j := j) T)] using this
  refine ⟨N, ⟨?_, hNb⟩, ?_⟩
  swap
  · rw [cls_apply]
    exact Tw.mk_eq.mpr ⟨_, hdiff⟩
  rw [← (promote d T).apply_symm_apply N, neutral_promote]
  exact neutral_desc i _ (by rw [hdiff]; exact Neutral.add hM₀ (neutral_twist _))

omit [IsProjective Y.π] [Smooth Y.π] [ConnectedSpace Y.X] in
/-- A neutral based family gives a neutral class with descent data. -/
lemma cls_mem {T : Over (Sp L)} {N : Lines Y T} (h : N ∈ picZero Y x₀ T) :
    cls d i T N ∈ Desc X i (down j T) := by
  rw [cls_apply, mem_desc, mk_mem]
  refine ⟨?_, ?_⟩
  · apply Neutral.specialize
    apply (neutral_promote d ((promote d T).symm N)).mp
    rw [AddEquiv.apply_symm_apply]
    exact h.1
  · rw [Tw.pull_mk, Tw.pull_mk, specializeLine_specializeLine,
      specializeLine_specializeLine, prod.map_fst, prod.map_fst]

/-- The neutral based families over an extension identify with descended twist classes. -/
noncomputable def toDesc [FPQC] [IsIntegralHom i] (x₀ : star L ⟶ Y) (T : Over (Sp L)) :
    picZero Y x₀ T ≃+ Desc X i (down j T) := by
  let f : picZero Y x₀ T →+ Desc X i (down j T) :=
    ((cls d i T).comp (picZero Y x₀ T).subtype).codRestrict (Desc X i (down j T))
      (fun N => cls_mem (i := i) d (x₀ := x₀) (T := T) (N := N.val) N.property)
  refine AddEquiv.ofBijective f ⟨?_, ?_⟩
  · intro M N h
    apply Subtype.ext
    have h' : cls d i T M.val = cls d i T N.val :=
      congrArg (fun z : Desc X i (down j T) => z.val) h
    exact cls_inj (i := i) d M.property.2 N.property.2 h'
  · intro z
    obtain ⟨N, hN, e⟩ := cls_surj (i := i) d (x₀ := x₀) z.property
    exact ⟨⟨N, hN⟩, Subtype.ext e⟩

private lemma toDesc_val [FPQC] [IsIntegralHom i] (x₀ : star L ⟶ Y) (T : Over (Sp L))
    (N : picZero Y x₀ T) :
    (toDesc (i := i) d x₀ T N).val = cls d i T N.val := rfl

omit [IsProjective Y.π] [Smooth Y.π] [ConnectedSpace Y.X] in
/-- The class attached to a family is natural in the parameter scheme. -/
lemma cls_nat {T U : Over (Sp L)} (f : T ⟶ U) (N : Lines Y U) :
    cls d i T (specializeLine Y f N) =
      Tw.pull X (prod.map (downMap j f) (𝟙 _)) (cls d i U N) := by
  have e : (promote d T).symm (specializeLine Y f N) =
      specializeLine X (downMap j f) ((promote d U).symm N) := by
    apply (promote d T).injective
    rw [AddEquiv.apply_symm_apply, ← specialize_promote, AddEquiv.apply_symm_apply]
  rw [cls_apply, cls_apply, e, Tw.pull_mk, specializeLine_specializeLine,
    specializeLine_specializeLine, prod.map_fst]
end Point

/-- Evaluate a natural equivalence at the identity to get a universal family. -/
private lemma represents_of_natural_equiv (e : ∀ T : Over (Sp k), Sec D T.hom ≃+ picZero X x T)
    (h : ∀ {T U : Over (Sp k)} (f : T ⟶ U) (a : Sec D U.hom),
      specializeZero X x f (e U a) = e T (Sec.pull f.left (Over.w f) a)) :
    RepresentsZero X x D (e (PicCore.over D.alg) (Sec.identity D)).val := by
  refine RepresentsZero.of_equiv e fun T a => ?_
  have h' : specializeZero X x (secOver D T a) (e _ (Sec.identity D)) =
      e T (Sec.pull _ a.over (Sec.identity D)) := h (secOver D T a) _
  rw [Sec.pull_identity] at h'
  exact congrArg Subtype.val h'

/-- Evaluate a natural equivalence at the identity to get a universal family. -/
lemma exists_of_natural_equiv (e : ∀ T : Over (Sp k), Sec D T.hom ≃+ picZero X x T)
    (h : ∀ {T U : Over (Sp k)} (f : T ⟶ U) (a : Sec D U.hom),
      specializeZero X x f (e U a) = e T (Sec.pull f.left (Over.w f) a)) :
    ∃ P, RepresentsZero X x D P := by
  exact ⟨_, represents_of_natural_equiv e h⟩

/-- The representing family for a base point can be chosen to realize
the fixed descent class at the identity of the representing group. -/
lemma exists_based_family [IsIntegralHom i] {E : AGp (Sp k)}
    (eE : ∀ T : Over (Sp k), Sec E T.hom ≃+ Desc X i T)
    (hE : ∀ {T U : Over (Sp k)} (f : T ⟶ U) (a : Sec E U.hom),
      Tw.pull X (prod.map f (𝟙 _)) (eE U a).val =
        (eE T (Sec.pull f.left (Over.w f) a)).val)
    {L : Type} [Field L] {j : Sp L ⟶ Sp k} {Y : SchFT L}
    (d : SFT.Cart j Y X) [IsProjective Y.π] [Smooth X.π] [GeometricallyConnected X.π]
    {E' : AGp (Sp L)} (e : Cart j E' E) (x₀ : star L ⟶ Y) :
    ∃ P, RepresentsZero Y x₀ E' P ∧
      cls d i (PicCore.over E'.alg) P =
        (eE (down j (PicCore.over E'.alg)) (Sec.cart e rfl (Sec.identity E'))).val := by
  have : Smooth Y.π := MorphismProperty.of_isPullback (P := @Smooth) d.pb inferInstance
  have : GeometricallyConnected Y.π :=
    MorphismProperty.of_isPullback (P := @GeometricallyConnected) d.pb inferInstance
  have : ConnectedSpace Y.X := GeometricallyConnected.connectedSpace_of_subsingleton Y.π
  let eL (T : Over (Sp L)) : Sec E' T.hom ≃+ picZero Y x₀ T :=
    (Sec.cart e (s := T.hom) (t := (down j T).hom) rfl).trans
      ((eE (down j T)).trans (toDesc (i := i) d x₀ T).symm)
  have heL (T : Over (Sp L)) (a : Sec E' T.hom) :
      cls d i T (eL T a).val = (eE (down j T) (Sec.cart e rfl a)).val := by
    rw [← toDesc_val (i := i) d]
    exact congrArg (fun z : Desc X i (down j T) => z.val)
      ((toDesc (i := i) d x₀ T).apply_symm_apply (eE (down j T) (Sec.cart e rfl a)))
  refine ⟨_, represents_of_natural_equiv eL ?_, heL _ _⟩
  intro T U f a
  apply (toDesc (i := i) d x₀ T).injective
  apply Subtype.ext
  rw [toDesc_val, toDesc_val]
  change cls d i T (specializeLine Y f (eL U a).val) =
    cls d i T (eL T (Sec.pull f.left (Over.w f) a)).val
  rw [cls_nat, heL U, heL T, hE (downMap j f)]
  exact congrArg (fun s : Sec E (down j T).hom => (eE (down j T) s).val)
    (Sec.pull_cart f.left (Over.w f) (Over.w (downMap j f)) e rfl a)

private lemma exists_pointedRep_of_descRep [IsIntegralHom i] {E : AGp (Sp k)}
    (eE : ∀ T : Over (Sp k), Sec E T.hom ≃+ Desc X i T)
    (hE : ∀ {T U : Over (Sp k)} (f : T ⟶ U) (a : Sec E U.hom),
      Tw.pull X (prod.map f (𝟙 _)) (eE U a).val =
        (eE T (Sec.pull f.left (Over.w f) a)).val)
    {L : Type} [Field L] {j : Sp L ⟶ Sp k} {Y : SchFT L}
    (d : SFT.Cart j Y X) [IsProjective Y.π] [Smooth X.π] [GeometricallyConnected X.π]
    {E' : AGp (Sp L)} (e : Cart j E' E) (x₀ : star L ⟶ Y) :
    ∃ P, RepresentsZero Y x₀ E' P := by
  obtain ⟨P, r, -⟩ := exists_based_family eE hE d e x₀
  exact ⟨P, r⟩

/-- Descend the connected Picard scheme together with the functorial
identification of its sections with descent data. -/
theorem exists_picZero_descent {X : SchFT k} [Smooth X.π] [GeometricallyConnected X.π]
    (i : Sp K ⟶ Sp k) [IsFinite i] {X' : SchFT K} (c : SFT.Cart i X' X) [IsProjective X'.π]
    (x' : star K ⟶ X') :
    ∃ E : AGp (Sp k), IsProper E.alg.π ∧ GeometricallyConnected E.alg.π ∧
      ∃ (e : ∀ T : Over (Sp k), Sec E T.hom ≃+ Desc X i T),
        ∀ {T U : Over (Sp k)} (f : T ⟶ U) (a : Sec E U.hom),
          Tw.pull X (prod.map f (𝟙 _)) (e U a).val =
            (e T (Sec.pull f.left (Over.w f) a)).val := by
  have : Smooth X'.π := MorphismProperty.of_isPullback (P := @Smooth) c.pb inferInstance
  have : GeometricallyConnected X'.π :=
    MorphismProperty.of_isPullback (P := @GeometricallyConnected) c.pb inferInstance
  obtain ⟨D', P', hD', hD'c, r'⟩ := Picard.exists_rep X' x'
  obtain ⟨E, eE, hE⟩ := exists_descRep c r'
  -- properness and connectedness descend from D' (as `geometry` in PicardSchemes/Rep.lean)
  obtain ⟨P'', r'', -⟩ := exists_based_family eE hE c (E.cart i) x'
  obtain ⟨e, -⟩ := r'.exists_iso r''
  have d : Cart i D' E := by simpa using (Cart.ofIso e).comp (E.cart i)
  have := IsProjective.isProper D'.alg.π
  have : Surjective d.alg.hom := MorphismProperty.of_isPullback d.alg.pb.flip inferInstance
  have : UniversallyClosed (d.alg.hom ≫ E.alg.π) := by rw [d.alg.pb.w]; infer_instance
  have := UniversallyClosed.of_comp_surjective d.alg.hom E.alg.π
  exact ⟨E, {}, descent_geomConnected d.alg.pb inferInstance, eE, hE⟩

/-- The descended group represents the rigidified Pic⁰ for every base change
equipped with a point, including changes to infinite extensions. -/
theorem exists_picZero_form {X : SchFT k} [Smooth X.π] [GeometricallyConnected X.π]
    (i : Sp K ⟶ Sp k) [IsFinite i] {X' : SchFT K} (c : SFT.Cart i X' X) [IsProjective X'.π]
    (x' : star K ⟶ X') :
    ∃ E : AGp (Sp k), IsProper E.alg.π ∧ GeometricallyConnected E.alg.π ∧
      ∀ {L : Type} [Field L] (j : Sp L ⟶ Sp k) {Y : SchFT L} (_ : SFT.Cart j Y X)
        [IsProjective Y.π] {E' : AGp (Sp L)} (_ : Cart j E' E) (x₀ : star L ⟶ Y),
        ∃ P, RepresentsZero Y x₀ E' P := by
  obtain ⟨E, hp, hc, eE, hE⟩ := exists_picZero_descent i c x'
  refine ⟨E, hp, hc, ?_⟩
  intro L _ j Y d _ E' e x₀
  exact exists_pointedRep_of_descRep eE hE d e x₀

end SectionConjecture.JacobianExistence
