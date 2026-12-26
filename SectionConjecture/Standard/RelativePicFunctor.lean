import SectionConjecture.Standard.JacobiInversion
import SectionConjecture.Standard.PicZeroProper
import OAI.AlgebraicGeometry.FunctionFieldBSD.PicardSchemes.Neutral
import OAI.AlgebraicGeometry.FunctionFieldBSD.PicardSchemes.Degree
import OAI.AlgebraicGeometry.FunctionFieldBSD.IntersectionTheory.Marked
import OAI.NumberTheory.Transcendence.MixedTate.AV.Twist
import OAI.NumberTheory.Transcendence.PeriodRelations.Proper.Curve.Marking
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
import SectionConjecture.Standard.ArtinianBaseChange
import SectionConjecture.Standard.LineBundleLifting
import SectionConjecture.Standard.PicZeroConnected
import SectionConjecture.Standard.SmoothOfArtinianLifting

/-!
# The rigidified relative `Pic⁰` functor

For a separated finite-type scheme `𝒳` over a base scheme `S` with a section `s`, the functor
`T ↦ Pic⁰_{𝒳/S}(T)` of line bundles on `𝒳 ×_S T` that are algebraically trivial on every
geometric fibre and trivial along `s × T`, and what it means for a commutative group scheme `𝒥`
with a family `P` to represent it (`RelPic.RepresentsZero`). Over `S = Spec k` these are
openai/math's `PicCore.Neutral`, `PicCore.Based` and `PicCore.RepresentsZero`.

* `RelPic.RepresentsZero.baseChange`: a representing object over `S` base changes to one over
  every field `L → S`, in the sense of `PicCore.RepresentsZero`.
* `RelPic.abelFamily`: the class of `O(Δ − s × 𝒳 − 𝒳 × s)` on `𝒳 ×_S 𝒳` for a smooth curve
  `𝒳 → S`, and `RelPic.exists_abelMap`: the Abel map `𝒳 → 𝒥` that it classifies.
* `RelPic.exists_representsZero_abelianScheme`, for a smooth curve over a discrete valuation
  ring, from four pieces: a representing object exists (`RelPic.exists_representsZero`), and
  every representing object is smooth (`RelPic.RepresentsZero.smooth`), proper
  (`RelPic.RepresentsZero.isProper`) and has geometrically connected fibres
  (`RelPic.RepresentsZero.geometricallyConnected`). Properness follows from Jacobi inversion on
  the geometric fibres (`RelPic.RepresentsZero.exists_sum_abel`): a sum map from a fibre power
  of `𝒳` onto `𝒥` (`RelPic.sumMap`) is surjective.

The imports make `over` a keyword (see `Standard/PicZeroProper.lean`), so `RelPic.over` is written
`«over»` here.
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry OAI.NumberTheory.Transcendence
open OAI.AlgebraicGeometry.FunctionFieldBSD

namespace SectionConjecture

/-- **Standard result.** An invertible sheaf with a regular section is determined by the zero
scheme of the section: if `σ` is a section of `M` and `τ` a section of `N`, both cutting out the
same closed subscheme `i : Z → X`, and `σ` is a non-zero-divisor in every local ring, then
`M ≅ N`.

The Stacks Project, Lemma 31.15.10 (Tag 01X0): a regular section `s` of `L` gives an effective
Cartier divisor `D = Z(s)` and an isomorphism `O_X(D) ≅ L`, so `L ≅ O_X(Z)` depends only on
`Z`. (Locally `σ = a·e` and `τ = b·e'` for frames `e`, `e'`; `a` and `b` generate the ideal of
`Z`, so `b = w·a` for a unit `w`, as `a` is a non-zero-divisor, and `e ↦ w⁻¹·e'` glues.)
Searched Mathlib and openai/math: openai/math has `Scheme.WeilDiv.toPic_of_cutsPrime`, the
analogue for prime divisors on regular integral schemes, but no statement for an arbitrary
hypersurface.

Proof: from `IdealSheafData.exists_unit_of_span_eq` and `LineBundle.Reg.div`. -/
theorem pic_eq_of_isHypersurface {X Z : Scheme.{0}} {i : Z ⟶ X} {M N : X.Line} {σ τ : X.Raw}
    (hM : M.Reg σ) (hN : N.Reg τ) (hσ : ∀ x, IsRegular (σ x)) (hiσ : i.IsHypersurface σ)
    (hiτ : i.IsHypersurface τ) : X.pic M = X.pic N := by
  have hσ' (x : X) : σ x ∈ nonZeroDivisors (X.Os x) :=
    isRegular_iff_mem_nonZeroDivisors.mp (hσ x)
  -- `σ x` and `τ x` both generate the ideal of `Z` at `x`, so `τ x = w x * σ x`, `w x` a unit.
  choose w hw e using fun x ↦ Scheme.IdealSheafData.exists_unit_of_span_eq (hσ' x)
    ((hiσ.stalk x).symm.trans (hiτ.stalk x))
  have hτ : σ * w = τ := funext fun x ↦ (mul_comm _ _).trans (e x)
  -- Multiplication by `w` is an isomorphism `M ≅ N`: `w` is a regular section of `N / M`.
  refine X.pic_eq.mpr ⟨(Pi.isUnit_iff.mpr hw).unit,
    LineBundle.principal_mul_eq_iff.mpr (hM.div hσ' ?_)⟩
  rwa [mul_div_cancel, IsUnit.unit_spec, hτ]

end SectionConjecture

namespace SectionConjecture.RelPic

variable {S : Scheme.{0}} (𝒳 : SFT S) {T U V : Over S}

/-- Families of line bundles on `𝒳` parametrized by an `S`-scheme `T`: `Pic(𝒳 ×_S T)`. -/
abbrev Lines (T : Over S) := (pullback 𝒳.π T.hom).Pic

/-- An `S`-scheme of finite type as a parameter scheme. -/
abbrev «over» (A : SFT S) : Over S := Over.mk A.π

/-- A morphism of `S`-schemes of finite type as a morphism of parameter schemes. -/
abbrev toOver {A B : SFT S} (f : A ⟶ B) : «over» A ⟶ «over» B :=
  Over.homMk f.hom f.over

/-- The map `𝒳 ×_S T → 𝒳 ×_S U` induced by `f : T → U`. -/
def changeParam (f : T ⟶ U) : pullback 𝒳.π T.hom ⟶ pullback 𝒳.π U.hom :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ f.left)
    (by rw [Category.assoc, Over.w]; exact pullback.condition)

@[reassoc (attr := simp)] lemma changeParam_fst (f : T ⟶ U) :
    changeParam 𝒳 f ≫ pullback.fst .. = pullback.fst .. :=
  pullback.lift_fst ..

@[reassoc (attr := simp)] lemma changeParam_snd (f : T ⟶ U) :
    changeParam 𝒳 f ≫ pullback.snd .. = pullback.snd .. ≫ f.left :=
  pullback.lift_snd ..

/-- Pull a family back along a map of parameter schemes. -/
def specializeLine (f : T ⟶ U) : Lines 𝒳 U →+ Lines 𝒳 T :=
  (changeParam 𝒳 f).picMap

@[simp] lemma specializeLine_specializeLine (f : T ⟶ U) (g : U ⟶ V) (L : Lines 𝒳 V) :
    specializeLine 𝒳 f (specializeLine 𝒳 g L) = specializeLine 𝒳 (f ≫ g) L := by
  simp only [specializeLine, Scheme.Hom.picMap_picMap]
  congr 2
  exact pullback.hom_ext (by simp) (by simp)

/-- A family is *neutral* if it is algebraically trivial on every geometric fibre. -/
def Neutral (L : Lines 𝒳 T) : Prop :=
  ∀ {K : Type} [Field K] [IsAlgClosed K] (i : Sp K ⟶ S) (t : Over.mk i ⟶ T),
    PicCore.AlgTrivial (𝒳.baseChange i) (specializeLine 𝒳 t L)

lemma Neutral.specialize {L : Lines 𝒳 U} (h : Neutral 𝒳 L) (f : T ⟶ U) :
    Neutral 𝒳 (specializeLine 𝒳 f L) := by
  intro K _ _ i t
  rw [specializeLine_specializeLine]
  exact h i _

variable (s : SFT.base S ⟶ 𝒳)

/-- The section `s × T : T → 𝒳 ×_S T`. -/
def sliceLeft (T : Over S) : T.left ⟶ pullback 𝒳.π T.hom :=
  pullback.lift (T.hom ≫ s.hom) (𝟙 _)
    (by rw [Category.assoc, s.over, Category.id_comp]; exact Category.comp_id _)

@[reassoc (attr := simp)] lemma sliceLeft_fst (T : Over S) :
    sliceLeft 𝒳 s T ≫ pullback.fst .. = T.hom ≫ s.hom :=
  pullback.lift_fst ..

@[reassoc (attr := simp)] lemma sliceLeft_snd (T : Over S) :
    sliceLeft 𝒳 s T ≫ pullback.snd .. = 𝟙 _ :=
  pullback.lift_snd ..

/-- Restriction of a family to the section `s × T`. -/
def atBase : Lines 𝒳 T →+ T.left.Pic :=
  (sliceLeft 𝒳 s T).picMap

/-- A family is *based* if it is trivial along the section `s × T`. -/
def Based (L : Lines 𝒳 T) : Prop :=
  atBase 𝒳 s L = 0

lemma atBase_specialize (g : T ⟶ U) (L : Lines 𝒳 U) :
    atBase 𝒳 s (specializeLine 𝒳 g L) = g.left.picMap (atBase 𝒳 s L) := by
  simp only [atBase, specializeLine, Scheme.Hom.picMap_picMap]
  congr 2
  exact pullback.hom_ext (by simp) (by simp)

lemma Based.specialize (g : T ⟶ U) {L : Lines 𝒳 U} (h : Based 𝒳 s L) :
    Based 𝒳 s (specializeLine 𝒳 g L) := by
  rw [Based, atBase_specialize, h, map_zero]

/-- Pull back a class on the parameter scheme. -/
def twist : T.left.Pic →+ Lines 𝒳 T :=
  (pullback.snd 𝒳.π T.hom).picMap

@[simp] lemma atBase_twist (M : T.left.Pic) : atBase 𝒳 s (twist 𝒳 (T := T) M) = M := by
  simp [atBase, twist]

/-- The retraction `L ↦ L − pr₂^* (s × T)^* L` onto the based families. -/
def normalize : Lines 𝒳 T →+ Lines 𝒳 T :=
  .id _ - (twist 𝒳).comp (atBase 𝒳 s)

lemma normalize_apply (L : Lines 𝒳 T) :
    normalize 𝒳 s L = L - twist 𝒳 (atBase 𝒳 s L) := rfl

lemma based_normalize (L : Lines 𝒳 T) : Based 𝒳 s (normalize 𝒳 s L) := by
  simp [Based, normalize_apply]

/-- **The relative rigidified `Pic⁰`.** The commutative group scheme `𝒥` over `S`, with the
family `P` on `𝒳 ×_S 𝒥`, represents the functor of families of line bundles on `𝒳` that are
algebraically trivial on geometric fibres and trivial along `s`: such a family on `𝒳 ×_S T` is
the pullback of `P` along a unique `T → 𝒥`, and the group law of `𝒥` is the tensor product. -/
structure RepresentsZero (𝒥 : AGp S) (P : Lines 𝒳 («over» 𝒥.alg)) : Prop where
  neutral : Neutral 𝒳 P
  based : Based 𝒳 s P
  universal {T : Over S} (L : Lines 𝒳 T) :
    Neutral 𝒳 L → Based 𝒳 s L → ∃! f : T ⟶ «over» 𝒥.alg, specializeLine 𝒳 f P = L
  add : specializeLine 𝒳 (toOver 𝒥.addHom) P =
    specializeLine 𝒳 (toOver (SFT.fst 𝒥.alg 𝒥.alg)) P +
      specializeLine 𝒳 (toOver (SFT.snd 𝒥.alg 𝒥.alg)) P

/-! ### Base change to a field -/

section Promote

variable {𝒳} {L : Type} [Field L] {u : Sp L ⟶ S} {Y : SchFT L} {T' U' : Over (Sp L)}

/-- A parameter scheme over `L`, regarded over `S`. -/
abbrev down (u : Sp L ⟶ S) (T' : Over (Sp L)) : Over S :=
  Over.mk (T'.hom ≫ u)

/-- A map of parameter schemes over `L`, regarded over `S`. -/
abbrev downMap (u : Sp L ⟶ S) (f : T' ⟶ U') : down u T' ⟶ down u U' :=
  Over.homMk f.left (Over.w_assoc f _)

/-- `Y ×_L T' ≅ 𝒳 ×_S T'` for a base change `Y` of `𝒳` to `L`. -/
def promoteIso (c : SFT.Cart u Y 𝒳) (T' : Over (Sp L)) :
    pullback Y.π T'.hom ≅ pullback 𝒳.π (down u T').hom :=
  ((IsPullback.of_hasPullback Y.π T'.hom).paste_horiz c.pb).isoPullback

@[reassoc (attr := simp)] lemma promoteIso_fst (c : SFT.Cart u Y 𝒳) (T' : Over (Sp L)) :
    (promoteIso c T').hom ≫ pullback.fst .. = pullback.fst .. ≫ c.hom :=
  IsPullback.isoPullback_hom_fst _

@[reassoc (attr := simp)] lemma promoteIso_snd (c : SFT.Cart u Y 𝒳) (T' : Over (Sp L)) :
    (promoteIso c T').hom ≫ pullback.snd .. = pullback.snd .. :=
  IsPullback.isoPullback_hom_snd _

/-- A family over `S`, parametrized by an `L`-scheme, as a family on the base change `Y`. -/
def promote (c : SFT.Cart u Y 𝒳) (T' : Over (Sp L)) :
    Lines 𝒳 (down u T') ≃+ PicCore.Lines Y T' :=
  PicCore.viaIso (promoteIso c T')

lemma promote_apply (c : SFT.Cart u Y 𝒳) (M : Lines 𝒳 (down u T')) :
    promote c T' M = (promoteIso c T').hom.picMap M := rfl

lemma specialize_promote (c : SFT.Cart u Y 𝒳) (g : T' ⟶ U') (M : Lines 𝒳 (down u U')) :
    PicCore.specializeLine Y g (promote c U' M) =
      promote c T' (specializeLine 𝒳 (downMap u g) M) := by
  simp only [promote_apply, PicCore.specializeLine, specializeLine, Scheme.Hom.picMap_picMap]
  congr 2
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc, changeParam_fst, promoteIso_fst,
      PicCore.changeParam_fst_assoc, promoteIso_fst]
  · rw [Category.assoc, Category.assoc, changeParam_snd, promoteIso_snd,
      PicCore.changeParam_snd, promoteIso_snd_assoc]
    rfl

lemma atBase_promote (c : SFT.Cart u Y 𝒳) {y : PicCore.star L ⟶ Y}
    (hy : y.hom ≫ c.hom = u ≫ s.hom) (M : Lines 𝒳 (down u T')) :
    PicCore.atBase y (promote c T' M) = atBase 𝒳 s M := by
  simp only [promote_apply, PicCore.atBase, atBase, Scheme.Hom.picMap_picMap]
  congr 2
  apply pullback.hom_ext
  · rw [Category.assoc, promoteIso_fst, PicCore.sliceLeft_fst_assoc, hy, sliceLeft_fst,
      ← Category.assoc]
    rfl
  · rw [Category.assoc, promoteIso_snd, PicCore.sliceLeft_snd, sliceLeft_snd]
    rfl

lemma based_promote (c : SFT.Cart u Y 𝒳) {y : PicCore.star L ⟶ Y}
    (hy : y.hom ≫ c.hom = u ≫ s.hom) (M : Lines 𝒳 (down u T')) :
    PicCore.Based Y y (promote c T' M) ↔ Based 𝒳 s M := by
  rw [PicCore.based_iff, Based, atBase_promote s c hy]

/-- `promoteIso` as a morphism of `K`-schemes between the fibres. -/
def promoteFiber (c : SFT.Cart u Y 𝒳) {K : Type} [Field K] (a : Sp K ⟶ Sp L) :
    Y.baseChange a ⟶ 𝒳.baseChange (a ≫ u) :=
  ⟨(promoteIso c (Over.mk a)).hom, promoteIso_snd c (Over.mk a)⟩

/-- The inverse of `promoteFiber`. -/
def promoteFiberInv (c : SFT.Cart u Y 𝒳) {K : Type} [Field K] (a : Sp K ⟶ Sp L) :
    𝒳.baseChange (a ≫ u) ⟶ Y.baseChange a :=
  ⟨(promoteIso c (Over.mk a)).inv, (Iso.inv_comp_eq _).mpr (promoteIso_snd c (Over.mk a)).symm⟩

lemma promoteFiberInv_picMap (c : SFT.Cart u Y 𝒳) {K : Type} [Field K] (a : Sp K ⟶ Sp L)
    (N : Lines 𝒳 (down u (Over.mk a))) :
    (promoteFiberInv c a).hom.picMap (promote c (Over.mk a) N) = N := by
  change (promoteIso c (Over.mk a)).inv.picMap ((promoteIso c (Over.mk a)).hom.picMap N) = N
  rw [Scheme.Hom.picMap_picMap, Iso.inv_hom_id, Scheme.Hom.id_picMap]
  rfl

private lemma unpromote_aux {K : Type} [Field K] [IsAlgClosed K] (c : SFT.Cart u Y 𝒳)
    {M : Lines 𝒳 (down u T')} (h : PicCore.Neutral Y (promote c T' M))
    (j : Sp K ⟶ S) (a : Sp K ⟶ Sp L) (e : a ≫ u = j) (t : Over.mk j ⟶ down u T')
    (ht : t.left ≫ T'.hom = a) :
    PicCore.AlgTrivial (𝒳.baseChange j) (specializeLine 𝒳 t M) := by
  subst e
  have e : t = downMap u (Over.homMk t.left ht : Over.mk a ⟶ T') := by
    ext; rfl
  have h' := (h a (Over.homMk t.left ht)).pull (promoteFiberInv c a)
  rwa [specialize_promote, promoteFiberInv_picMap, ← e] at h'

lemma neutral_promote (c : SFT.Cart u Y 𝒳) (M : Lines 𝒳 (down u T')) :
    PicCore.Neutral Y (promote c T' M) ↔ Neutral 𝒳 M := by
  constructor
  · intro h K _ _ i t
    exact unpromote_aux c h i _ ((Category.assoc _ _ _).trans (Over.w t)) t rfl
  · intro h K _ _ a t
    rw [specialize_promote, promote_apply]
    exact (h (a ≫ u) (downMap u t)).pull (promoteFiber c a)

end Promote

section BaseChange

variable {𝒳} {L : Type} [Field L] {u : Sp L ⟶ S} {Y : SchFT L} {T' : Over (Sp L)}

/-- The map `B → A` of a base change to `L`, as a map of parameter schemes over `S`. -/
abbrev cartParam {A : SFT S} {B : SchFT L} (d : SFT.Cart u B A) :
    down u (PicCore.over B) ⟶ «over» A :=
  Over.homMk d.hom d.over

/-- The base change of a family on `𝒳 ×_S A` to a family on `Y ×_L B`. -/
def baseLine (c : SFT.Cart u Y 𝒳) {A : SFT S} {B : SchFT L} (d : SFT.Cart u B A)
    (P : Lines 𝒳 («over» A)) : PicCore.Lines Y (PicCore.over B) :=
  promote c _ (specializeLine 𝒳 (cartParam d) P)

lemma specialize_baseLine (c : SFT.Cart u Y 𝒳) {A : SFT S} {B : SchFT L}
    (d : SFT.Cart u B A) (g : T' ⟶ PicCore.over B) (P : Lines 𝒳 («over» A)) :
    PicCore.specializeLine Y g (baseLine c d P) =
      promote c T' (specializeLine 𝒳 (downMap u g ≫ cartParam d) P) := by
  rw [baseLine, specialize_promote, specializeLine_specializeLine]

/-- **Base change of the relative `Pic⁰`.** If `𝒥` with `P` represents the relative rigidified
`Pic⁰` of `𝒳` over `S`, then for every field `L` over `S` the base change `D` of `𝒥`, with the
base change of `P`, represents the rigidified `Pic⁰` of the fibre `Y = 𝒳_L` (in the sense of
openai/math's `PicCore.RepresentsZero`): an `L`-scheme is an `S`-scheme, and `L`-maps to `D`
are `S`-maps to `𝒥`. -/
theorem RepresentsZero.baseChange {𝒥 : AGp S} {D : AGp (Sp L)} {P : Lines 𝒳 («over» 𝒥.alg)}
    (r : RepresentsZero 𝒳 s 𝒥 P) (c : SFT.Cart u Y 𝒳) (d : AGp.Cart u D 𝒥)
    {y : PicCore.star L ⟶ Y} (hy : y.hom ≫ c.hom = u ≫ s.hom) :
    PicCore.RepresentsZero Y y D (baseLine c d.alg P) where
  neutral := (neutral_promote c _).mpr (Neutral.specialize _ r.neutral _)
  based := (based_promote s c hy _).mpr (Based.specialize _ _ _ r.based)
  universal {T'} N hN hB := by
    obtain ⟨f, hf, huniq⟩ := r.universal ((promote c T').symm N)
      ((neutral_promote c _).mp (by rwa [AddEquiv.apply_symm_apply]))
      ((based_promote s c hy _).mp (by rwa [AddEquiv.apply_symm_apply]))
    let g : T' ⟶ PicCore.over D.alg :=
      Over.homMk (d.alg.pb.lift f.left T'.hom (Over.w f)) (d.alg.pb.lift_snd _ _ _)
    have hg : downMap u g ≫ cartParam d.alg = f := by
      ext
      exact d.alg.pb.lift_fst _ _ _
    refine ⟨g, ?_, fun g' hg' => ?_⟩
    · beta_reduce
      rw [specialize_baseLine, hg, hf, AddEquiv.apply_symm_apply]
    · beta_reduce at hg'
      have h1 : downMap u g' ≫ cartParam d.alg = f :=
        huniq _ (by beta_reduce; rw [← hg', specialize_baseLine, AddEquiv.symm_apply_apply])
      ext
      apply d.alg.pb.hom_ext
      · exact (congrArg CommaMorphism.left h1).trans (d.alg.pb.lift_fst _ _ _).symm
      · exact (Over.w g').trans (Over.w g).symm
  add := by
    have hadd : downMap u (PicCore.toOver D.addHom) ≫ cartParam d.alg =
        cartParam (d.alg.prod d.alg) ≫ toOver 𝒥.addHom := by
      ext
      exact d.comm_addHom
    have hfst : downMap u (PicCore.toOver (SFT.fst D.alg D.alg)) ≫ cartParam d.alg =
        cartParam (d.alg.prod d.alg) ≫ toOver (SFT.fst 𝒥.alg 𝒥.alg) := by
      ext
      exact (SFT.Cart.prod_fst d.alg d.alg).symm
    have hsnd : downMap u (PicCore.toOver (SFT.snd D.alg D.alg)) ≫ cartParam d.alg =
        cartParam (d.alg.prod d.alg) ≫ toOver (SFT.snd 𝒥.alg 𝒥.alg) := by
      ext
      exact (SFT.Cart.prod_snd d.alg d.alg).symm
    rw [specialize_baseLine, specialize_baseLine, specialize_baseLine, hadd, hfst, hsnd,
      ← specializeLine_specializeLine 𝒳 (cartParam (d.alg.prod d.alg)) (toOver 𝒥.addHom),
      r.add]
    simp only [map_add, specializeLine_specializeLine]

end BaseChange

section Normalize

variable {𝒳}

lemma specialize_twist (g : T ⟶ U) (M : U.left.Pic) :
    specializeLine 𝒳 g (twist 𝒳 M) = twist 𝒳 (g.left.picMap M) := by
  simp [specializeLine, twist]

lemma specialize_normalize (g : T ⟶ U) (M : Lines 𝒳 U) :
    specializeLine 𝒳 g (normalize 𝒳 s M) = normalize 𝒳 s (specializeLine 𝒳 g M) := by
  simp [normalize_apply, atBase_specialize, specialize_twist]

lemma normalize_eq_self [Unique T.left] (M : Lines 𝒳 T) : normalize 𝒳 s M = M := by
  rw [normalize_apply, T.left.pic_subsingleton.elim (atBase 𝒳 s M) 0, map_zero, sub_zero]

end Normalize

/-! ### The Abel map -/

section Abel

variable {𝒳}

/-- **The relative Abel family** of a smooth curve `𝒳 → S` with a section `s`: the class of
`O(Δ − s × 𝒳 − 𝒳 × s)` on `𝒳 ×_S 𝒳`, the second factor being the parameter, where `O(Δ)` is
the line bundle with a regular section cutting out the diagonal (`Scheme.Hom.cut_diagonal`).
Over a field it is `JacobianExistence.abelFamily` (`Standard/RelativePicZero.lean`). -/
def abelFamily [Smooth 𝒳.π] (hd : ∀ z, 𝒳.π.rdim z = 1) : Lines 𝒳 («over» 𝒳) :=
  let F : Lines 𝒳 («over» 𝒳) := Scheme.pic _ (𝒳.π.cut_diagonal hd).choose
  normalize 𝒳 s (F - specializeLine 𝒳 (toOver (𝒳.toBase ≫ s)) F)

/-- The map `X' ×_K X' → 𝒳 ×_S 𝒳` for a base change `X'` of `𝒳` to a field `K`. -/
def pairMap {K : Type} [Field K] {i : Sp K ⟶ S} {X' : SchFT K} (c : SFT.Cart i X' 𝒳) :
    pullback X'.π (PicCore.over X').hom ⟶ pullback 𝒳.π («over» 𝒳).hom :=
  pullback.lift (pullback.fst _ _ ≫ c.hom) (pullback.snd _ _ ≫ c.hom) (by
    simp only [Category.assoc, SFT.Cart.over]
    exact (pullback.condition_assoc (f := X'.π) (g := (PicCore.over X').hom) i).trans
      (congrArg (pullback.snd _ _ ≫ ·) c.over.symm))

@[reassoc (attr := simp)] lemma pairMap_fst {K : Type} [Field K] {i : Sp K ⟶ S} {X' : SchFT K}
    (c : SFT.Cart i X' 𝒳) : pairMap c ≫ pullback.fst .. = pullback.fst .. ≫ c.hom :=
  pullback.lift_fst ..

@[reassoc (attr := simp)] lemma pairMap_snd {K : Type} [Field K] {i : Sp K ⟶ S} {X' : SchFT K}
    (c : SFT.Cart i X' 𝒳) : pairMap c ≫ pullback.snd .. = pullback.snd .. ≫ c.hom :=
  pullback.lift_snd ..

@[reassoc (attr := simp)] lemma pairMap_fst' {K : Type} [Field K] {i : Sp K ⟶ S} {X' : SchFT K}
    (c : SFT.Cart i X' 𝒳) : pairMap c ≫ pullback.fst 𝒳.π 𝒳.π = pullback.fst X'.π X'.π ≫ c.hom :=
  pullback.lift_fst ..

@[reassoc (attr := simp)] lemma pairMap_snd' {K : Type} [Field K] {i : Sp K ⟶ S} {X' : SchFT K}
    (c : SFT.Cart i X' 𝒳) : pairMap c ≫ pullback.snd 𝒳.π 𝒳.π = pullback.snd X'.π X'.π ≫ c.hom :=
  pullback.lift_snd ..

/-- Restricting a family on `𝒳 ×_S 𝒳` to a fibre `𝒳_K × 𝒳_K` and then to `𝒳_K × {y}` is
restricting it along the point of `𝒳` below `y`. -/
lemma fiberObj_pairMap {K : Type} [Field K] {i : Sp K ⟶ S}
    (y : PicCore.star K ⟶ 𝒳.baseChange i) (t : Over.mk i ⟶ «over» 𝒳)
    (ht : y.hom ≫ (𝒳.cart i).hom = t.left) :
    PicCore.fiberObj (SFT.Cart.id (𝒳.baseChange i)) (PicCore.toOver y) ≫ pairMap (𝒳.cart i) =
      changeParam 𝒳 t := by
  apply pullback.hom_ext
  · simp only [Category.assoc, pairMap_fst, PicCore.fiberObj_fst_assoc, SFT.Cart.id_hom,
      Category.id_comp]
    exact (changeParam_fst 𝒳 t).symm
  · simp only [Category.assoc, pairMap_snd, PicCore.fiberObj_snd_assoc]
    rw [show (PicCore.toOver y).left = y.hom from rfl, ht]
    exact (changeParam_snd 𝒳 t).symm

lemma neutral_abelFamily [Smooth 𝒳.π] [GeometricallyConnected 𝒳.π]
    (hd : ∀ z, 𝒳.π.rdim z = 1) : Neutral 𝒳 (abelFamily s hd) := by
  intro K _ _ i t
  have : Unique (Over.mk i).left := inferInstanceAs (Unique (Sp K))
  let c := 𝒳.cart i
  have : ConnectedSpace (𝒳.baseChange i).X :=
    GeometricallyConnected.geometrically_connectedSpace i _ _ c.pb
  let F : Lines 𝒳 («over» 𝒳) := Scheme.pic _ (𝒳.π.cut_diagonal hd).choose
  let G : PicCore.Lines (𝒳.baseChange i) (PicCore.over (𝒳.baseChange i)) :=
    (pairMap c).picMap F
  have hw : t.left ≫ 𝒳.π = i := Over.w t
  let yt : PicCore.star K ⟶ 𝒳.baseChange i :=
    ⟨pullback.lift t.left (𝟙 _) (by rw [Category.id_comp]; exact hw),
      pullback.lift_snd _ _ _⟩
  let ys : PicCore.star K ⟶ 𝒳.baseChange i :=
    ⟨pullback.lift (i ≫ s.hom) (𝟙 _)
      (by rw [Category.assoc, s.over, Category.id_comp]; exact Category.comp_id _),
      pullback.lift_snd _ _ _⟩
  have h₁ : PicCore.atRat yt G = specializeLine 𝒳 t F := by
    change (PicCore.fiberObj _ _).picMap ((pairMap c).picMap F) = _
    rw [Scheme.Hom.picMap_picMap, fiberObj_pairMap yt t (pullback.lift_fst _ _ _)]
    rfl
  have h₂ : PicCore.atRat ys G = specializeLine 𝒳 (t ≫ toOver (𝒳.toBase ≫ s)) F := by
    change (PicCore.fiberObj _ _).picMap ((pairMap c).picMap F) = _
    rw [Scheme.Hom.picMap_picMap, fiberObj_pairMap ys _ ?_]
    · rfl
    · refine (pullback.lift_fst _ _ _).trans ?_
      change i ≫ s.hom = t.left ≫ 𝒳.π ≫ s.hom
      rw [← Category.assoc, hw]
  have key := PicCore.algTrivial_diff (X := 𝒳.baseChange i) yt ys G
  rw [h₁, h₂] at key
  change PicCore.AlgTrivial (𝒳.baseChange i) (specializeLine 𝒳 t (normalize 𝒳 s
    (F - specializeLine 𝒳 (toOver (𝒳.toBase ≫ s)) F)))
  rwa [specialize_normalize, normalize_eq_self, map_sub, specializeLine_specializeLine]

/-- **The Abel map.** If `𝒥` with `P` represents the relative rigidified `Pic⁰` of a smooth
curve `𝒳 → S` with geometrically connected fibres, the Abel family is the pullback of `P` along a
map `a : 𝒳 → 𝒥`, the Abel map `x ↦ [x − s]`. -/
theorem exists_abelMap [Smooth 𝒳.π] [GeometricallyConnected 𝒳.π] (hd : ∀ z, 𝒳.π.rdim z = 1)
    {𝒥 : AGp S} {P : Lines 𝒳 («over» 𝒥.alg)} (r : RepresentsZero 𝒳 s 𝒥 P) :
    ∃ a : 𝒳 ⟶ 𝒥.alg, specializeLine 𝒳 (toOver a) P = abelFamily s hd := by
  obtain ⟨f, hf, -⟩ := r.universal _ (neutral_abelFamily s hd) (based_normalize _ _ _)
  exact ⟨⟨f.left, Over.w f⟩, hf⟩

end Abel

/-! ### The Abel family over a field -/

section AbelBaseChange

variable {𝒳} {L : Type} [Field L] {u : Sp L ⟶ S} {Y : SchFT L}

lemma baseLine_eq_pairMap (c : SFT.Cart u Y 𝒳) (N : Lines 𝒳 («over» 𝒳)) :
    baseLine c c N = (pairMap c).picMap N := by
  rw [baseLine, promote_apply, specializeLine, Scheme.Hom.picMap_picMap]
  congr 2
  apply pullback.hom_ext
  · rw [Category.assoc, changeParam_fst, promoteIso_fst, pairMap_fst]
  · rw [Category.assoc, changeParam_snd, promoteIso_snd_assoc, pairMap_snd]
    rfl

lemma specialize_baseLine_toOver (c : SFT.Cart u Y 𝒳) {A : SFT S} {B : SchFT L}
    (d : SFT.Cart u B A) {a : 𝒳 ⟶ A} {a' : Y ⟶ B} (h : c.Comm d a' a)
    (P : Lines 𝒳 («over» A)) :
    PicCore.specializeLine Y (PicCore.toOver a') (baseLine c d P) =
      baseLine c c (specializeLine 𝒳 (toOver a) P) := by
  rw [specialize_baseLine, baseLine, specializeLine_specializeLine,
    show downMap u (PicCore.toOver a') ≫ cartParam d = cartParam c ≫ toOver a by
      ext; exact h]

/-- The diagonal of a base change `Y` of `𝒳` is the base change of the diagonal of `𝒳`. -/
lemma isPullback_diagonal (c : SFT.Cart u Y 𝒳) :
    IsPullback c.hom (pullback.diagonal Y.π) (pullback.diagonal 𝒳.π) (pairMap c) := by
  refine .mk' (pullback.hom_ext ?_ ?_) (fun T φ φ' _ e ↦ ?_) (fun T a b e ↦ ?_)
  · simp
  · simp
  · simpa using e =≫ pullback.fst _ _
  · have e₁ : a = b ≫ pullback.fst _ _ ≫ c.hom := by simpa using e =≫ pullback.fst _ _
    have e₂ : a = b ≫ pullback.snd _ _ ≫ c.hom := by simpa using e =≫ pullback.snd _ _
    have e₃ : b ≫ pullback.fst _ _ = b ≫ pullback.snd _ _ :=
      c.pb.hom_ext (by rw [Category.assoc, ← e₁, e₂, Category.assoc])
        (by rw [Category.assoc, Category.assoc, pullback.condition])
    refine ⟨b ≫ pullback.fst _ _, by rw [Category.assoc, ← e₁], pullback.hom_ext ?_ ?_⟩
    · simp
    · simp [e₃]

lemma pairMap_normalize (c : SFT.Cart u Y 𝒳) {y : PicCore.star L ⟶ Y}
    (hy : y.hom ≫ c.hom = u ≫ s.hom) (N : Lines 𝒳 («over» 𝒳)) :
    (pairMap c).picMap (normalize 𝒳 s N) = PicCore.normalize y ((pairMap c).picMap N) := by
  have h₁ : PicCore.atBase y ((pairMap c).picMap N) = c.hom.picMap (atBase 𝒳 s N) := by
    simp only [PicCore.atBase, atBase, Scheme.Hom.picMap_picMap]
    congr 2
    apply pullback.hom_ext
    · rw [Category.assoc, pairMap_fst, PicCore.sliceLeft_fst_assoc, hy, Category.assoc,
        sliceLeft_fst]
      change Y.π ≫ u ≫ s.hom = c.hom ≫ 𝒳.π ≫ s.hom
      rw [← Category.assoc, ← c.over, Category.assoc]
    · rw [Category.assoc, pairMap_snd, PicCore.sliceLeft_snd_assoc, Category.assoc,
        sliceLeft_snd]
      exact (Category.comp_id _).symm
  have h₂ (M : (𝒳.X).Pic) :
      (pairMap c).picMap (twist 𝒳 (T := «over» 𝒳) M) = PicCore.twist Y (c.hom.picMap M) := by
    simp only [twist, PicCore.twist, Scheme.Hom.picMap_picMap]
    congr 2
    exact pairMap_snd c
  rw [normalize_apply, map_sub, h₂, PicCore.normalize_apply, h₁]

lemma pairMap_specialize (c : SFT.Cart u Y 𝒳) {y : PicCore.star L ⟶ Y}
    (hy : y.hom ≫ c.hom = u ≫ s.hom) (N : Lines 𝒳 («over» 𝒳)) :
    (pairMap c).picMap (specializeLine 𝒳 (toOver (𝒳.toBase ≫ s)) N) =
      PicCore.specializeLine Y (PicCore.toOver (Y.toBase ≫ y)) ((pairMap c).picMap N) := by
  simp only [specializeLine, PicCore.specializeLine, Scheme.Hom.picMap_picMap]
  congr 2
  apply pullback.hom_ext
  · simp only [Category.assoc, changeParam_fst, pairMap_fst, PicCore.changeParam_fst_assoc]
  · simp only [Category.assoc, changeParam_snd, pairMap_snd, PicCore.changeParam_snd_assoc]
    rw [pairMap_snd_assoc]
    change pullback.snd Y.π (PicCore.over Y).hom ≫ c.hom ≫ 𝒳.π ≫ s.hom =
      pullback.snd Y.π (PicCore.over Y).hom ≫ (Y.π ≫ y.hom) ≫ c.hom
    rw [Category.assoc, hy, c.over_assoc]

/-- The base change of the relative Abel family to a field `L` is the normalized diagonal
family `O(Δ − y × Y − Y × y)` of the fibre `Y`, for any line bundle `M` on `Y ×_L Y` with a
regular section cutting out the diagonal. -/
theorem baseLine_abelFamily [Smooth 𝒳.π] (hd : ∀ z, 𝒳.π.rdim z = 1) (c : SFT.Cart u Y 𝒳)
    {y : PicCore.star L ⟶ Y} (hy : y.hom ≫ c.hom = u ≫ s.hom)
    {M : (pullback Y.π Y.π).Line} {σ : (pullback Y.π Y.π).Raw} (hM : M.Reg σ)
    (hσ : ∀ x, IsRegular (σ x)) (hΔ : (pullback.diagonal Y.π).IsHypersurface σ) :
    baseLine c c (abelFamily s hd) =
      PicCore.normalize y ((Scheme.pic _ M : PicCore.Lines Y (PicCore.over Y)) -
        PicCore.specializeLine Y (PicCore.toOver (Y.toBase ≫ y)) (Scheme.pic _ M)) := by
  obtain ⟨hF, -, hΔF⟩ := (𝒳.π.cut_diagonal hd).choose_spec.choose_spec
  have hpic : (pairMap c).picMap (Scheme.pic _ (𝒳.π.cut_diagonal hd).choose) =
      (Scheme.pic _ M : PicCore.Lines Y (PicCore.over Y)) :=
    (pic_eq_of_isHypersurface hM (hF.pull (pairMap c)) hσ hΔ
      (hΔF.pull (isPullback_diagonal c))).symm
  rw [baseLine_eq_pairMap]
  change (pairMap c).picMap (normalize 𝒳 s (_ - specializeLine 𝒳 _ _)) = _
  rw [pairMap_normalize s c hy, map_sub, pairMap_specialize s c hy, hpic]

end AbelBaseChange

end SectionConjecture.RelPic

namespace SectionConjecture.RelPic

/-! ### The relative `Pic⁰` of a curve over a discrete valuation ring -/

/-! The pieces of `exists_representsZero_abelianScheme`: existence of a representing object, and
three properties of every representing object (smooth, proper, geometrically connected fibres),
which can be proved independently of how it is constructed. -/

/-- A smooth curve with geometrically connected fibres has fibres of dimension at most `1`. -/
theorem topologicalKrullDim_fiber_le_one {S : Scheme.{0}} (𝒳 : SFT S) [Smooth 𝒳.π]
    [GeometricallyConnected 𝒳.π] (hd : ∀ z, 𝒳.π.rdim z = 1) (t : S) :
    topologicalKrullDim (𝒳.π.fiber t) ≤ 1 := by
  have : ConnectedSpace (𝒳.π.fiber t) :=
    GeometricallyConnected.geometrically_connectedSpace _ _ _ (.of_hasPullback _ _)
  obtain ⟨x⟩ : Nonempty (𝒳.π.fiber t) := inferInstance
  have hpb : IsPullback (𝒳.π.fiberι t) (𝒳.π.fiberToSpecResidueField t) 𝒳.π
      (S.fromSpecResidueField t) := IsPullback.of_hasPullback _ _
  have : Smooth (𝒳.π.fiberToSpecResidueField t) :=
    MorphismProperty.of_isPullback hpb inferInstance
  have h₁ := @Scheme.Hom.rdim_eq_dim _ (S.residueField t) _
    (𝒳.π.fiberToSpecResidueField t) this _ x
  have h₂ : (𝒳.π.fiberToSpecResidueField t).rdim x = 1 :=
    (Scheme.Hom.rdim_baseChange hpb x).trans (hd _)
  have h₃ : topologicalKrullDim (𝒳.π.fiber t) = ((1 : ℕ) : WithBot ℕ∞) :=
    h₁.symm.trans (congrArg (fun n : ℕ ↦ (n : WithBot ℕ∞)) h₂)
  rw [h₃]
  simp

/-- **Standard result.** Let `𝒳` be a smooth proper curve with geometrically connected fibres
over a discrete valuation ring `R`, with a section `s`. Its relative `Pic⁰`, rigidified along
`s`, is represented by a commutative group scheme `𝒥`, separated and of finite type over `R`,
with a family `P` on `𝒳 ×_R 𝒥`: every family on `𝒳 ×_R T` that is algebraically trivial on the
geometric fibres and trivial along `s × T` is the pullback of `P` along a unique `T → 𝒥`
(`RelPic.RepresentsZero`).

J. S. Milne, *Jacobian Varieties*, in *Arithmetic Geometry* (G. Cornell, J. H. Silverman, eds.),
Springer 1986, Theorem 8.1, p. 192 (for a projective flat family of integral curves, the
functor is represented when there is a section); S. Bosch, W. Lütkebohmert, M. Raynaud,
*Néron Models*, Springer 1990, 9.4/4, p. 260 (`Pic⁰` of a proper smooth curve with geometrically
connected fibres is an abelian scheme). Two constructions carry over to `R`: Milne's (*loc. cit.*,
§4, pp. 179–182, patching open pieces of the symmetric power `𝒳^{(r)}`, `r > 2g`) and the
birational group law on the symmetric power of the smooth locus (BLR §9.3, 9.3/7, p. 258, over a
strictly henselian base). Over a field this is openai/math's `PicCore.Picard.exists_rep`. Its
construction (`PeriodRelations.Picard.Moduli`) builds charts at rational points over an
algebraically closed field and descends from there, so it does not carry over to a base
directly. Searched Mathlib, TauCeti, openai/math and this repository: none represents a Picard
functor over a base that is not a field. This needs further decomposition; the choice of route
is discussed on the issue of `exists_representsZero_abelianScheme`. -/
theorem exists_representsZero {R : Type} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] (𝒳 : SFT (Spec (.of R))) [Smooth 𝒳.π] [IsProper 𝒳.π]
    [GeometricallyConnected 𝒳.π] (hd : ∀ z, 𝒳.π.rdim z = 1) (s : SFT.base _ ⟶ 𝒳) :
    ∃ (𝒥 : AGp (Spec (.of R))) (P : Lines 𝒳 («over» 𝒥.alg)), RepresentsZero 𝒳 s 𝒥 P := by
  sorry

/-- The base change `𝒳 ×_S T₀ → 𝒳 ×_S T` of a map `T₀ → T` of parameter schemes. -/
lemma isPullback_changeParam {S : Scheme.{0}} (𝒳 : SFT S) {T U : Over S} (f : T ⟶ U) :
    IsPullback (changeParam 𝒳 f) (pullback.snd _ _) (pullback.snd _ _) f.left := by
  refine .of_right (t := IsPullback.of_hasPullback 𝒳.π U.hom) ?_ (changeParam_snd 𝒳 f)
  rw [changeParam_fst, Over.w]
  exact IsPullback.of_hasPullback _ _

/-- **Standard result.** Let `𝒳` be a proper flat scheme over a Noetherian base `S` whose
fibres have dimension at most `1`, with a section `s`. Every group scheme `𝒥` representing the
rigidified relative `Pic⁰` of `𝒳` (`RelPic.RepresentsZero`) is smooth over `S`.

The functor is formally smooth. Let `T₀ ⊆ T` be a square-zero thickening of affine `S`-schemes
with ideal `I`. A family on `𝒳 ×_S T₀` extends to `𝒳 ×_S T`: the obstruction lies in
`H²(𝒳 ×_S T₀, I ⊗ O)`, which vanishes because the fibres have dimension at most `1`. The
extension is algebraically trivial on geometric fibres, because the geometric points of `T` and
`T₀` agree, and it can be normalized along `s`. A formally smooth morphism locally of finite
presentation is smooth. S. Bosch, W. Lütkebohmert, M. Raynaud, *Néron Models*, Springer 1990,
8.4/2, p. 232 (for a proper flat curve the Picard functor is formally smooth); S. L. Kleiman,
*The Picard scheme*, in *Fundamental Algebraic Geometry*, AMS 2005 (arXiv:math/0504020),
Proposition 5.19 in the arXiv numbering (smoothness where `H²(O_{X_s}) = 0`).

No smoothness of `𝒳` is assumed, so this also applies to the semistable curves of #1977.
Searched Mathlib, TauCeti and openai/math: openai/math treats square-zero deformations of line
bundles over a field (`PicardSchemes.SquareZero`, `PicardSchemes.Tangent`), not over a base.

Proof: the same argument with thickenings `Spec B₀ ⊆ Spec B` of local Artinian schemes, which
suffice as `S` is Noetherian (`ArtinianLifting.smooth_of_artinian_lift`). There `𝒳 ×_S Spec B` is
a Noetherian scheme of dimension at most `1`, and line bundles lift by an elementary gluing
argument (`LineBundleLifting.picMap_surjective`), without cohomology. -/
theorem RepresentsZero.smooth_of_isNoetherian {S : Scheme.{0}} [IsNoetherian S]
    {𝒳 : SFT S} [Flat 𝒳.π] [IsProper 𝒳.π]
    (hd : ∀ t, topologicalKrullDim (𝒳.π.fiber t) ≤ 1) {s : SFT.base _ ⟶ 𝒳}
    {𝒥 : AGp S} {P : Lines 𝒳 («over» 𝒥.alg)} (r : RepresentsZero 𝒳 s 𝒥 P) :
    Smooth 𝒥.alg.π := by
  have : CompactSpace 𝒥.alg.X := QuasiCompact.compactSpace_of_compactSpace 𝒥.alg.π
  refine ArtinianLifting.smooth_of_artinian_lift 𝒥.alg.π fun B B₀ _ _ _ _ _ g hg a b hb e ↦ ?_
  -- The thickening `T₀ → T` and the family `L₀` on `𝒳 ×_S T₀` classified by `a`.
  let T : Over S := Over.mk b
  let T₀ : Over S := Over.mk (Spec.map (CommRingCat.ofHom g) ≫ b)
  let j : T₀ ⟶ T := Over.homMk (Spec.map (CommRingCat.ofHom g)) rfl
  let f₀ : T₀ ⟶ «over» 𝒥.alg := Over.homMk a e
  let L₀ : Lines 𝒳 T₀ := specializeLine 𝒳 f₀ P
  -- `L₀` lifts to `𝒳 ×_S T`, a Noetherian scheme of dimension at most `1`.
  have hpb := isPullback_changeParam 𝒳 j
  have : IsClosedImmersion (changeParam 𝒳 j) := MorphismProperty.of_isPullback hpb.flip
    (IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom g) hg)
  have : Surjective (changeParam 𝒳 j) := MorphismProperty.of_isPullback hpb.flip
    (ArtinianLifting.surjective_specMap g)
  have : IsNoetherianRing B := inferInstance
  have : IsNoetherian (pullback 𝒳.π T.hom) :=
    { __ := LocallyOfFiniteType.isLocallyNoetherian (pullback.snd 𝒳.π b)
      __ := QuasiCompact.compactSpace_of_compactSpace (pullback.snd 𝒳.π b) }
  have hdim : topologicalKrullDim ↥(pullback 𝒳.π T.hom) ≤ 1 := by
    obtain ⟨t, ht⟩ := ArtinianLifting.topologicalKrullDim_pullback 𝒳.π b hb
    exact ht.le.trans (hd t)
  obtain ⟨L, hL⟩ : ∃ L : Lines 𝒳 T, specializeLine 𝒳 j L = L₀ :=
    LineBundleLifting.picMap_surjective (changeParam 𝒳 j) hdim L₀
  -- `L` is based, as `T` is local, and neutral, as `T` and `T₀` have the same geometric points.
  have hbased : Based 𝒳 s L := by
    have : Unique T.left :=
      { default := (IsLocalRing.closedPoint B : PrimeSpectrum B)
        uniq := fun z ↦ Subsingleton.elim (α := PrimeSpectrum B) _ _ }
    exact T.left.pic_subsingleton.elim _ _
  have hneutral : Neutral 𝒳 L := by
    intro K _ _ i t
    obtain ⟨t₀, ht₀⟩ := ArtinianLifting.exists_factor_field hg t.left
    let t' : Over.mk i ⟶ T₀ := Over.homMk t₀ (by
      change t₀ ≫ Spec.map (CommRingCat.ofHom g) ≫ b = i
      rw [← Category.assoc, ht₀]
      exact Over.w t)
    have : t = t' ≫ j := by
      ext1
      exact ht₀.symm
    rw [this, ← specializeLine_specializeLine, hL]
    exact Neutral.specialize 𝒳 r.neutral f₀ i t'
  obtain ⟨f, hf, -⟩ := r.universal L hneutral hbased
  refine ⟨f.left, ?_, Over.w f⟩
  obtain ⟨_, -, huniq⟩ := r.universal L₀ (Neutral.specialize 𝒳 r.neutral f₀)
    (Based.specialize 𝒳 s f₀ r.based)
  have h₁ : j ≫ f = f₀ := (huniq (j ≫ f) (by
    beta_reduce
    rw [← specializeLine_specializeLine, hf, hL])).trans (huniq f₀ rfl).symm
  exact congrArg CommaMorphism.left h₁

/-- Smoothness of the relative `Pic⁰` over a discrete valuation ring. -/
theorem RepresentsZero.smooth {R : Type} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {𝒳 : SFT (Spec (.of R))} [Flat 𝒳.π] [IsProper 𝒳.π]
    (hd : ∀ t, topologicalKrullDim (𝒳.π.fiber t) ≤ 1) {s : SFT.base _ ⟶ 𝒳}
    {𝒥 : AGp (Spec (.of R))} {P : Lines 𝒳 («over» 𝒥.alg)} (r : RepresentsZero 𝒳 s 𝒥 P) :
    Smooth 𝒥.alg.π := by
  exact r.smooth_of_isNoetherian hd

/-- The `n`-fold fibre power `𝒳 ×_S ⋯ ×_S 𝒳` of an `S`-scheme of finite type. -/
def fibrePow {S : Scheme.{0}} (𝒳 : SFT S) : ℕ → SFT S
  | 0 => SFT.base S
  | n + 1 => (fibrePow 𝒳 n).prod 𝒳

/-- The sum map `𝒳^n → 𝒥`, `(x_1, …, x_n) ↦ a(x_1) + ⋯ + a(x_n)`, of a map `a : 𝒳 → 𝒥` into a
commutative group scheme. -/
def sumMap {S : Scheme.{0}} {𝒳 : SFT S} (𝒥 : AGp S) (a : 𝒳 ⟶ 𝒥.alg) :
    (n : ℕ) → fibrePow 𝒳 n ⟶ 𝒥.alg
  | 0 => 𝒥.zeroHom
  | n + 1 => SFT.pair (SFT.fst _ _ ≫ sumMap 𝒥 a n) (SFT.snd _ _ ≫ a) ≫ 𝒥.addHom

/-- A sum `a(x_1) + ⋯ + a(x_n)` of images of points is the image of a point under the sum map. -/
lemma exists_run_sumMap {S : Scheme.{0}} {𝒳 : SFT S} (𝒥 : AGp S) (a : 𝒳 ⟶ 𝒥.alg)
    {A : Type} [CommRing A] {t : S.pt A} :
    ∀ (n : ℕ) (x : Fin n → 𝒳.pt t),
      ∃ y : (fibrePow 𝒳 n).pt t, 𝒥.run (sumMap 𝒥 a n) y = ∑ i, 𝒥.run a (x i)
  | 0, _ => ⟨SFT.basePt t, by rw [Finset.univ_eq_empty, Finset.sum_empty]; exact AGp.run_zeroHom _⟩
  | n + 1, x => by
    obtain ⟨y, hy⟩ := exists_run_sumMap 𝒥 a n (fun i ↦ x i.castSucc)
    refine ⟨SFT.pairPt y (x (Fin.last n)), ?_⟩
    rw [Fin.sum_univ_castSucc, ← hy]
    show 𝒥.run (SFT.pair (SFT.fst (fibrePow 𝒳 n) 𝒳 ≫ sumMap 𝒥 a n)
      (SFT.snd (fibrePow 𝒳 n) 𝒳 ≫ a) ≫ 𝒥.addHom) (SFT.pairPt y (x (Fin.last n))) = _
    rw [AGp.run_comp, SFT.pair_pt, AGp.run_addHom_pair, SFT.pt_comp, SFT.pt_comp, SFT.fst_pairPt,
      SFT.snd_pairPt]
    rfl

/-- Fibre powers of a proper scheme over `R` are proper over `R`. -/
instance isProper_fibrePow {R : Type} [CommRing R] (𝒳 : SFT (Spec (.of R))) [IsProper 𝒳.π] :
    ∀ n, IsProper (fibrePow 𝒳 n).π
  | 0 => by dsimp [fibrePow]; infer_instance
  | n + 1 => by
    have := isProper_fibrePow 𝒳 n
    dsimp [fibrePow, SFT.prod]
    infer_instance

/-- A morphism of `S`-schemes of finite type that is surjective on points with values in
algebraically closed fields is surjective. -/
lemma surjective_of_forall_pt {S : Scheme.{0}} {X Y : SFT S} (f : X ⟶ Y)
    (h : ∀ (L : Type) [Field L] [IsAlgClosed L] (t : S.pt L) (y : Y.pt t),
      ∃ x : X.pt t, f.pt x = y) :
    Surjective f.hom := by
  constructor
  intro y
  let L := AlgebraicClosure (Y.X.residueField y)
  let yL : Y.X.pt L :=
    ⟨Spec.map (CommRingCat.ofHom (algebraMap (Y.X.residueField y) L)) ≫
      Y.X.fromSpecResidueField y⟩
  obtain ⟨x, hx⟩ := h L (Y.π.pt yL) ⟨yL, rfl⟩
  obtain ⟨p⟩ : Nonempty (Sp L) := inferInstance
  refine ⟨x.val.hom p, ?_⟩
  have h₁ : x.val.hom ≫ f.hom = yL.hom := congrArg (fun z ↦ z.val.hom) hx
  have h₂ : f.hom (x.val.hom p) = yL.hom p := by
    rw [← h₁]
    rfl
  rw [h₂]
  exact (Scheme.Hom.comp_apply _ _ p).trans (Scheme.fromSpecResidueField_apply y _)

/-- On a curve `Y` over a field `L`, let a line bundle `M` on `Y × Y` have a regular section
`σ` that cuts out the diagonal. Its restriction to the slice `Y × {p}` at a rational point `p`
is the class of `O(p)`: of every line bundle `N` with a regular section `τ` that cuts out `p`. -/
theorem fiber_pic_diagonal {L : Type} [Field L] {Y : SchFT L} {M : (pullback Y.π Y.π).Line}
    {σ : (pullback Y.π Y.π).Raw} (hM : M.Reg σ) (hΔ : (pullback.diagonal Y.π).IsHypersurface σ)
    {p : Sp L ⟶ Y.X} (hp : p ≫ Y.π = 𝟙 _) {N : Y.X.Line} {τ : Y.X.Raw} (hN : N.Reg τ)
    (hτ : ∀ z, IsRegular (τ z)) (hpN : p.IsHypersurface τ) :
    PicCore.fiber (SFT.Cart.id Y) (Over.homMk p hp : Over.mk (𝟙 (Sp L)) ⟶ PicCore.over Y)
      (Scheme.pic _ M) = Y.X.pic N := by
  let j := PicCore.fiberObj (SFT.Cart.id Y)
    (Over.homMk p hp : Over.mk (𝟙 (Sp L)) ⟶ PicCore.over Y)
  have h₁ : j ≫ pullback.fst Y.π Y.π = 𝟙 _ := PicCore.fiberObj_fst ..
  have h₂ : j ≫ pullback.snd Y.π Y.π = Y.π ≫ p := PicCore.fiberObj_snd ..
  have sq : IsPullback p p (pullback.diagonal Y.π) j := by
    refine .mk' (pullback.hom_ext ?_ ?_) (fun T φ φ' _ e ↦ by simpa [hp] using e =≫ Y.π) ?_
    · simp [h₁]
    · simp [h₂, reassoc_of% hp]
    · intro T b b' e
      have e₁ : b = b' := by simpa [h₁] using e =≫ pullback.fst _ _
      have e₂ : b = b' ≫ Y.π ≫ p := by simpa [h₂] using e =≫ pullback.snd _ _
      exact ⟨b' ≫ Y.π, (Category.assoc _ _ _).trans e₂.symm,
        (Category.assoc _ _ _).trans (e₂.symm.trans e₁)⟩
  exact (Scheme.Hom.picMap_pic j M).trans
    (pic_eq_of_isHypersurface hN (hM.pull j) hτ hpN (hΔ.pull sq)).symm

/-- **Jacobi inversion on a pointed curve.** Let `Y` be a smooth proper geometrically connected
curve over an algebraically closed field `L`, with a rational point `y`, let `D` with `P`
represent its `Pic⁰` rigidified along `y` (`PicCore.RepresentsZero`), with `D` proper with
geometrically connected fibres, and let `α : Y → D` classify the Abel family
`O(Δ - y × Y - Y × y)` (`RelPic.abelFamily`), so that `α(x)` is the class of `x - y`. For every
`n > -χ(𝒪_Y) = g - 1`, every `L`-point of `D` is a sum `α(x_1) + ⋯ + α(x_n)` of images of
`L`-points of `Y`.

The class of an `L`-point of `D` has degree `0` (`PicCore.RepresentsZero.range_iff_degree`), so it
is a sum of `n` classes `[x_i - y]` (`JacobiInversion.exists_sum_points_eq`), the classes of the
`α(x_i)` (`RelPic.fiber_pic_diagonal`). Conclude by injectivity of
`PicCore.RepresentsZero.onPt`. -/
theorem exists_sum_run_abel {L : Type} [Field L] [IsAlgClosed L] {Y : SchFT L} [Smooth Y.π]
    [IsProper Y.π] [GeometricallyConnected Y.π] (hd : ∀ z, Y.π.rdim z = 1)
    {y : PicCore.star L ⟶ Y} {D : AGp (Sp L)} [IsProper D.alg.π]
    [GeometricallyConnected D.alg.π] {P : PicCore.Lines Y (PicCore.over D.alg)}
    (r : PicCore.RepresentsZero Y y D P) {α : Y ⟶ D.alg} {M : (pullback Y.π Y.π).Line}
    {σ : (pullback Y.π Y.π).Raw} (hM : M.Reg σ) (hΔ : (pullback.diagonal Y.π).IsHypersurface σ)
    (hα : PicCore.specializeLine Y (PicCore.toOver α) P =
      PicCore.normalize y ((Scheme.pic _ M : PicCore.Lines Y (PicCore.over Y)) -
        PicCore.specializeLine Y (PicCore.toOver (Y.toBase ≫ y)) (Scheme.pic _ M)))
    {n : ℕ} (hn : -(1 : Y.X.Line).euler Y.π < n) (j : D.pt (⟨𝟙 _⟩ : (Sp L).pt L)) :
    ∃ x : Fin n → Y.pt (⟨𝟙 _⟩ : (Sp L).pt L), ∑ i, D.run α (x i) = j := by
  let s' : (Sp L).pt L := ⟨𝟙 _⟩
  let c' : SFT.Cart s'.hom Y Y := SFT.Cart.id Y
  have : ConnectedSpace Y.X := GeometricallyConnected.connectedSpace_of_subsingleton Y.π
  have : IsIntegral Y.X := Y.π.isIntegral_of_smooth
  have hdY : Order.krullDim Y.X = 1 := by
    rw [← Scheme.topologicalKrullDim_eq, ← Y.π.rdim_eq_dim (Classical.arbitrary Y.X), hd]
    rfl
  have : ConnectedSpace (Y.π.fiber (IsLocalRing.closedPoint L)) :=
    GeometricallyConnected.geometrically_connectedSpace _ _ _ (.of_hasPullback _ _)
  have : SmoothOfRelativeDimension 1 Y.π :=
    Scheme.Hom.smoothOfRelativeDimension_iff_rdim.mpr ⟨inferInstance, hd⟩
  have : IsProjective Y.π := PeriodRelations.Proper.Curve.projective Y.π y.hom y.over
  obtain ⟨NQ, τQ, hNQ, hτQ, hQ⟩ := Scheme.Hom.cut_section hd y.over
  let Q : Endpoint.Sample.Point Y.π := ⟨y.hom, y.over, NQ, τQ, hNQ, hτQ, hQ⟩
  have hp : (r.onPt c' j).degree Y.π = 0 := (r.range_iff_degree hdY c' _).mp ⟨j, rfl⟩
  obtain ⟨Pt, hPt⟩ := JacobiInversion.exists_sum_points_eq Y.π hdY Q hn _ hp
  let x (i : Fin n) : Y.pt s' := ⟨⟨(Pt i).i⟩, Scheme.pt.ext (Pt i).base⟩
  refine ⟨x, r.inj_onPt c' ?_⟩
  rw [map_sum, ← hPt]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsec : PicCore.secOver D (Over.mk s'.hom)
      (PeriodRelations.ModularPeriods.Sec.ofPt.toAddMonoidHom (D.run α (x i))) =
      (Over.homMk (Pt i).i (Pt i).base : Over.mk (𝟙 (Sp L)) ⟶ PicCore.over Y) ≫
        PicCore.toOver α := rfl
  have hy : (Over.homMk (Pt i).i (Pt i).base : Over.mk (𝟙 (Sp L)) ⟶ PicCore.over Y) ≫
      PicCore.toOver (Y.toBase ≫ y) = Over.homMk y.hom y.over := by
    ext
    change (Pt i).i ≫ Y.π ≫ y.hom = y.hom
    rw [reassoc_of% (Pt i).base]
  change r.onField c' _ = _
  rw [r.onField_eq, hsec, ← PicCore.fiber_specialize, hα, PicCore.fiber_normalize, map_sub,
    PicCore.fiber_specialize, hy, fiber_pic_diagonal hM hΔ (Pt i).base (Pt i).reg (Pt i).nn
      (Pt i).cut, fiber_pic_diagonal hM hΔ y.over hNQ hτQ hQ]

/-- **Standard result** (Jacobi inversion on the geometric fibres). Let `𝒳` be a smooth proper
curve with geometrically connected fibres over a discrete valuation ring `R`, with a section
`s`, let `𝒥` with `P` represent its rigidified relative `Pic⁰` (`RelPic.RepresentsZero`), and
let `a : 𝒳 → 𝒥` be the Abel map `x ↦ [x − s]` (`RelPic.exists_abelMap`). There is an `n` such
that for every algebraically closed field `L` and every `L`-point `t` of `Spec R`, every
`L`-point of `𝒥` over `t` is a sum `a(x_1) + ⋯ + a(x_n)` of images of `L`-points of `𝒳` over
`t`.

Any `n` at least the genera of the two fibres will do. Over `t`, the `L`-points of `𝒥` are the
classes of degree `0` on the curve `𝒳_L` (universal property of `P`), `a(x)` is the class of
`x − s`, and the group law is the tensor product (`RepresentsZero.add`). A class `M` of degree
`0` has `h⁰(M(g·s)) ≥ 1` by Riemann–Roch (R. Hartshorne, *Algebraic Geometry*, Springer 1977,
IV.1.3), so `M = [D − g·s]` for an effective divisor `D` of degree `g`, a sum of `g` points as
`L` is algebraically closed; for `n > g` add copies of `s`, as `a(s) = 0`. J. S. Milne,
*Jacobian Varieties*, in *Arithmetic Geometry* (G. Cornell, J. H. Silverman, eds.), Springer
1986, Theorem 5.1(a), p. 182, and the proof of Proposition 6.1, p. 185.

Searched Mathlib, TauCeti and openai/math. TauCeti has Riemann–Roch for function fields
(`TauCeti/FieldTheory/FunctionField/RiemannRoch/`), in the language of divisors of the function
field; none of them has Jacobi inversion for line bundles on a curve.
Proof: from `RelPic.exists_sum_run_abel` and `JacobiInversion.exists_euler_one_eq`. -/
theorem RepresentsZero.exists_sum_abel {R : Type} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {𝒳 : SFT (Spec (.of R))} [Smooth 𝒳.π] [IsProper 𝒳.π]
    [GeometricallyConnected 𝒳.π] (hd : ∀ z, 𝒳.π.rdim z = 1) {s : SFT.base _ ⟶ 𝒳}
    {𝒥 : AGp (Spec (.of R))} {P : Lines 𝒳 («over» 𝒥.alg)} (r : RepresentsZero 𝒳 s 𝒥 P)
    {a : 𝒳 ⟶ 𝒥.alg} (ha : specializeLine 𝒳 (toOver a) P = abelFamily s hd) :
    ∃ n : ℕ, ∀ (L : Type) [Field L] [IsAlgClosed L] (t : (Spec (.of R)).pt L) (j : 𝒥.pt t),
      ∃ x : Fin n → 𝒳.pt t, ∑ i, 𝒥.run a (x i) = j := by
  obtain ⟨c, hc⟩ := JacobiInversion.exists_euler_one_eq 𝒳 hd
  refine ⟨(-c).toNat + 1, fun L _ _ t j ↦ ?_⟩
  let u := t.hom
  let Y := 𝒳.baseChange u
  let cY : SFT.Cart u Y 𝒳 := 𝒳.cart u
  let d := 𝒥.cart u
  have : Smooth Y.π := inferInstanceAs (Smooth (pullback.snd 𝒳.π u))
  have : IsProper Y.π := inferInstanceAs (IsProper (pullback.snd 𝒳.π u))
  have : GeometricallyConnected Y.π :=
    MorphismProperty.of_isPullback (P := @GeometricallyConnected) cY.pb inferInstance
  have hdY (z : Y.X) : Y.π.rdim z = 1 :=
    (Scheme.Hom.rdim_baseChange (IsPullback.of_hasPullback 𝒳.π u) z).trans (hd _)
  let y : PicCore.star L ⟶ Y := ⟨pullback.lift (u ≫ s.hom) (𝟙 _) (by
    rw [Category.assoc, s.over]; exact (Category.comp_id u).trans (Category.id_comp u).symm),
    pullback.lift_snd _ _ _⟩
  have hy : y.hom ≫ cY.hom = u ≫ s.hom := pullback.lift_fst _ _ _
  have r' := r.baseChange s cY d hy
  obtain ⟨_, _⟩ := isProper_and_geometricallyConnected_of_representsZero hdY r'
  obtain ⟨M, σ, hM, hσ, hΔ⟩ := Y.π.cut_diagonal hdY
  have hα : PicCore.specializeLine Y (PicCore.toOver (a.baseChange u)) (baseLine cY d.alg P) =
      PicCore.normalize y ((Scheme.pic _ M : PicCore.Lines Y (PicCore.over Y)) -
        PicCore.specializeLine Y (PicCore.toOver (Y.toBase ≫ y)) (Scheme.pic _ M)) := by
    rw [specialize_baseLine_toOver cY d.alg (SFT.comm_baseChange a u), ha]
    exact baseLine_abelFamily s hd cY hy hM hσ hΔ
  have hn : -(1 : Y.X.Line).euler Y.π < ((-c).toNat + 1 : ℕ) := by
    have h : (1 : Y.X.Line).euler Y.π = c := hc L t
    rw [h]
    omega
  have e : u.pt (⟨𝟙 _⟩ : (Sp L).pt L) = t := Scheme.pt.ext (Category.id_comp _)
  obtain ⟨x, hx⟩ := exists_sum_run_abel hdY r' hM hΔ hα hn ((d.pt e).symm j)
  refine ⟨fun i ↦ cY.ptEquiv' e (x i), ?_⟩
  rw [← (d.pt e).apply_symm_apply j, ← hx, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ AGp.pt.ext ?_
  change a.hom.pt (cY.hom.pt (x i).val) = d.alg.hom.pt ((a.baseChange u).hom.pt (x i).val)
  rw [← Scheme.pt.pt_comp, ← Scheme.pt.pt_comp]
  exact congrArg (fun f ↦ Scheme.Hom.pt f (x i).val) (SFT.baseChange_cart a u).symm

/-- **Standard result.** Let `𝒳` be a smooth proper curve with geometrically connected fibres
over a discrete valuation ring `R`, with a section `s`. Every group scheme `𝒥` representing the
rigidified relative `Pic⁰` of `𝒳` (`RelPic.RepresentsZero`) is proper over `R`. S. Bosch,
W. Lütkebohmert, M. Raynaud, *Néron Models*, Springer 1990, 9.4/4, p. 260.

Proof: `𝒥` is separated and of finite type, so it remains to show that it is universally closed.
Let `a : 𝒳 → 𝒥` be the Abel map (`RelPic.exists_abelMap`). By Jacobi inversion on the geometric
fibres (`RepresentsZero.exists_sum_abel`) the sum map `𝒳 ×_R ⋯ ×_R 𝒳 → 𝒥`,
`(x_i) ↦ Σ a(x_i)` (`RelPic.sumMap`), is surjective for some number of factors
(`RelPic.surjective_of_forall_pt`). Its source is proper over `R`, so `𝒥` is universally closed
(`UniversallyClosed.of_comp_surjective`). -/
theorem RepresentsZero.isProper {R : Type} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {𝒳 : SFT (Spec (.of R))} [Smooth 𝒳.π] [IsProper 𝒳.π]
    [GeometricallyConnected 𝒳.π] (hd : ∀ z, 𝒳.π.rdim z = 1) {s : SFT.base _ ⟶ 𝒳}
    {𝒥 : AGp (Spec (.of R))} {P : Lines 𝒳 («over» 𝒥.alg)} (r : RepresentsZero 𝒳 s 𝒥 P) :
    IsProper 𝒥.alg.π := by
  obtain ⟨a, ha⟩ := exists_abelMap s hd r
  obtain ⟨n, hn⟩ := r.exists_sum_abel hd ha
  have : Surjective (sumMap 𝒥 a n).hom := surjective_of_forall_pt _ fun L _ _ t j ↦ by
    obtain ⟨x, hx⟩ := hn L t ((𝒥.rawEquiv t).symm j)
    obtain ⟨y, hy⟩ := exists_run_sumMap 𝒥 a n x
    refine ⟨y, ?_⟩
    rw [← AGp.raw_run, hy, hx, Equiv.apply_symm_apply]
  have : UniversallyClosed ((sumMap 𝒥 a n).hom ≫ 𝒥.alg.π) := by
    rw [(sumMap 𝒥 a n).over]
    infer_instance
  have := UniversallyClosed.of_comp_surjective (sumMap 𝒥 a n).hom 𝒥.alg.π
  exact ⟨⟩

/-- **Standard result.** Every group scheme `𝒥` representing the rigidified relative `Pic⁰` of a
separated finite-type scheme `𝒳` over `S` with a section (`RelPic.RepresentsZero`) has
geometrically connected fibres.

Over an algebraically closed field `K → S`, a `K`-point of `𝒥` is an algebraically trivial class
on `𝒳_K` (`PicCore.AlgTrivial`). By definition it is joined to `0` by a family over a connected
`K`-scheme of finite type, and the classifying map of that family has connected image containing
the point and `0`. The `K`-points of the fibre meet each of its connected components, as the
fibre is of finite type over `K`. S. L. Kleiman, *The Picard scheme*, in *Fundamental Algebraic
Geometry*, AMS 2005 (arXiv:math/0504020), Proposition 5.10 in the arXiv numbering (over a
field, a class is algebraically equivalent to `0` if and only if it is a point of `Pic⁰`, the
connected component of the identity).

No hypothesis on `𝒳` is needed beyond the section, so this also applies to the semistable curves
of #1977. Searched Mathlib, TauCeti and openai/math: openai/math's `PicCore.Picard.exists_rep`
produces a geometrically connected representing object over a field, without a statement for
an arbitrary representing object.

Proof: over an algebraically closed field this is `PicZeroConnected.connectedSpace`; the general
case follows by base change to an algebraic closure (`RepresentsZero.baseChange`), as the
geometric fibre maps onto the fibre. -/
theorem RepresentsZero.geometricallyConnected {S : Scheme.{0}} {𝒳 : SFT S}
    {s : SFT.base S ⟶ 𝒳} {𝒥 : AGp S} {P : Lines 𝒳 («over» 𝒥.alg)}
    (r : RepresentsZero 𝒳 s 𝒥 P) : GeometricallyConnected 𝒥.alg.π := by
  refine ⟨fun K _ i Z fst snd h ↦ ?_⟩
  -- Pass to an algebraic closure `L` of `K`.
  let L := AlgebraicClosure K
  let j : Sp L ⟶ Sp K := Sp.map (algebraMap K L)
  let u : Sp L ⟶ S := j ≫ i
  let y : PicCore.star L ⟶ 𝒳.baseChange u :=
    ⟨pullback.lift (u ≫ s.hom) (𝟙 _)
      (by rw [Category.assoc, s.over, Category.id_comp]; exact Category.comp_id _),
      pullback.lift_snd _ _ _⟩
  have : ConnectedSpace (𝒥.baseChange u).alg.X := PicZeroConnected.connectedSpace
    (r.baseChange s (𝒳.cart u) (𝒥.cart u) (y := y) (pullback.lift_fst _ _ _))
  -- The fibre over `L` maps onto the fibre over `K`.
  let c := (𝒥.cart u).alg
  let q : (𝒥.baseChange u).alg.X ⟶ Z :=
    h.lift c.hom ((𝒥.baseChange u).alg.π ≫ j) (by rw [Category.assoc]; exact c.over)
  have hq : IsPullback q (𝒥.baseChange u).alg.π snd j := by
    refine .of_right (t := h) ?_ (h.lift_snd _ _ _)
    rw [h.lift_fst]
    exact c.pb
  have : Surjective j := inferInstance
  have : Surjective q := MorphismProperty.of_isPullback hq.flip this
  exact q.surjective.connectedSpace q.continuous

/-- **Standard result.** Let `𝒳` be a smooth proper curve with geometrically connected fibres
over a discrete valuation ring `R`, with a section `s`. Its relative `Pic⁰`, rigidified along
`s`, is represented by an abelian scheme `𝒥` over `R`: a commutative group scheme, proper and
smooth with geometrically connected fibres, with a family `P` on `𝒳 ×_R 𝒥` such that every
family on `𝒳 ×_R T` that is algebraically trivial on the geometric fibres and trivial along
`s × T` is the pullback of `P` along a unique `T → 𝒥` (`RelPic.RepresentsZero`).

S. Bosch, W. Lütkebohmert, M. Raynaud, *Néron Models*, Springer 1990, §9.3 and §9.4,
Proposition 4; J. S. Milne, *Jacobian Varieties*, in *Arithmetic Geometry* (G. Cornell,
J. H. Silverman, eds.), Springer 1986, Theorem 8.1, p. 192, and the discussion following it,
p. 193: for a projective flat family of integral curves with a section, `Pic⁰` is represented,
and it is an abelian scheme when the family is smooth. `𝒳` is projective over `R`, being a
regular proper curve over a Dedekind scheme (Q. Liu, *Algebraic Geometry and Arithmetic Curves*,
Oxford 2002, §8.3). Searched Mathlib, TauCeti, openai/math and this repository. openai/math
represents `Pic⁰` only over fields (`PicCore.Picard.exists_rep`); its relative fppf Picard sheaf
(`AbelianModuli.HilbertConstruction.Picard.PicardSheaf`) comes with no representing scheme.
Proof: `exists_representsZero` gives a representing object; it is proper
(`RepresentsZero.isProper`), smooth (`RepresentsZero.smooth`, as the fibres of `𝒳` have
dimension `1`) and has geometrically connected fibres (`RepresentsZero.geometricallyConnected`).
-/
theorem exists_representsZero_abelianScheme {R : Type} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] (𝒳 : SFT (Spec (.of R))) [Smooth 𝒳.π] [IsProper 𝒳.π]
    [GeometricallyConnected 𝒳.π] (hd : ∀ z, 𝒳.π.rdim z = 1) (s : SFT.base _ ⟶ 𝒳) :
    ∃ (𝒥 : AGp (Spec (.of R))) (P : Lines 𝒳 («over» 𝒥.alg)), RepresentsZero 𝒳 s 𝒥 P ∧
      IsProper 𝒥.alg.π ∧ Smooth 𝒥.alg.π ∧ GeometricallyConnected 𝒥.alg.π := by
  obtain ⟨𝒥, P, r⟩ := exists_representsZero 𝒳 hd s
  exact ⟨𝒥, P, r, r.isProper hd, r.smooth (topologicalKrullDim_fiber_le_one 𝒳 hd),
    r.geometricallyConnected⟩

end SectionConjecture.RelPic
