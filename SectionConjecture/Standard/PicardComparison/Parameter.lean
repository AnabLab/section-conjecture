import SectionConjecture.Standard.RelativePicFunctor

/-!
# The Picard action after a change of base

For step 5 of #2313 (Lemma 4.1), an automorphism of a curve over an extension
of the base acts on families parametrized by schemes over that extension. We
classify the normalized pullback using the original universal property. This gives
one map whose generic and special fibres classify the corresponding pullbacks.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Limits
open OAI.NumberTheory.Transcendence OAI.AlgebraicGeometry.FunctionFieldBSD

namespace SectionConjecture.PicardComparison

open RelPic

variable {S S' : Scheme.{0}} {u : S' ⟶ S} {X : SFT S}
  {T U : Over S} {s : SFT.base S ⟶ X}
  {Z : Over S'} {p : Z.left ⟶ X.X} (c : IsPullback p Z.hom X.π u) (H : Z ⟶ Z)

include c in
private theorem lift_parameter (t : T.left ⟶ S') (ht : t ≫ u = T.hom) :
    ∃ a : pullback X.π T.hom ⟶ Z.left, a ≫ p = pullback.fst .. ∧
      a ≫ Z.hom = pullback.snd .. ≫ t := by
  have h : pullback.fst X.π T.hom ≫ X.π = (pullback.snd .. ≫ t) ≫ u := by
    rw [Category.assoc, ht, pullback.condition]
  exact ⟨c.lift _ _ h, c.lift_fst _ _ h, c.lift_snd _ _ h⟩

/-- Pull back an endomorphism of the new curve to the family over `T`. -/
private def act (t : T.left ⟶ S') (ht : t ≫ u = T.hom)
    (a : pullback X.π T.hom ⟶ Z.left) (ha : a ≫ Z.hom = pullback.snd .. ≫ t)
    (hc : p ≫ X.π = Z.hom ≫ u) :
    pullback X.π T.hom ⟶ pullback X.π T.hom :=
  pullback.lift (a ≫ H.left ≫ p) (pullback.snd ..) (by
    rw [Category.assoc, Category.assoc, hc, Over.w_assoc, ← Category.assoc, ha,
      Category.assoc, ht])

section

variable {t : T.left ⟶ S'} (ht : t ≫ u = T.hom)
  {a : pullback X.π T.hom ⟶ Z.left} (ha : a ≫ Z.hom = pullback.snd .. ≫ t)
  (ha' : a ≫ p = pullback.fst ..)

include c ha ha' ht in
private theorem neutral_act (M : Lines X T) (hm : Neutral X M) :
    Neutral X ((act H t ht a ha c.w).picMap M) := by
  intro k _ _ i g
  obtain ⟨b, hb, hb'⟩ := lift_parameter (T := Over.mk i) c (g.left ≫ t)
    (by rw [Category.assoc, ht, g.w])
  have hba : changeParam X g ≫ a = b := by
    apply c.hom_ext
    · rw [Category.assoc, ha', changeParam_fst, hb]
    · rw [Category.assoc, ha, changeParam_snd_assoc, hb']
  let d := act (T := Over.mk i) H (g.left ≫ t)
    (by rw [Category.assoc, ht, g.w]) b hb' c.w
  have hd : d ≫ pullback.snd .. = pullback.snd .. := pullback.lift_snd ..
  have h : changeParam X g ≫ act H t ht a ha c.w = d ≫ changeParam X g := by
    apply pullback.hom_ext
    · rw [Category.assoc, act, pullback.lift_fst, ← Category.assoc, hba,
        Category.assoc, changeParam_fst]
      exact (pullback.lift_fst ..).symm
    · rw [Category.assoc, act, pullback.lift_snd, Category.assoc, changeParam_snd,
        ← Category.assoc, hd]
  have h' := (hm i g).pull (show X.baseChange i ⟶ X.baseChange i from ⟨d, hd⟩)
  unfold specializeLine at h' ⊢
  rw [Scheme.Hom.picMap_picMap, h]
  rw [← Scheme.Hom.picMap_picMap]
  exact h'

variable {k : Type} [Field k] {i : Sp k ⟶ S} {Y : SchFT k} {R : Over (Sp k)}

include c ha ha' ht in
private theorem promote_act (e : SFT.Cart i Y X) (v : Sp k ⟶ S')
    (b : Y.X ⟶ Z.left) (hb : b ≫ p = e.hom) (hb' : b ≫ Z.hom = Y.π ≫ v)
    (α : Y ⟶ Y) (hα : α.hom ≫ b = b ≫ H.left)
    (g : down i R ⟶ T) (hg : g.left ≫ t = R.hom ≫ v) (M : Lines X T) :
    promote e R (specializeLine X g ((act H t ht a ha c.w).picMap M)) =
      PicCore.restrictLine α (promote e R (specializeLine X g M)) := by
  have h : (promoteIso e R).hom ≫ changeParam X g ≫ a = pullback.fst .. ≫ b := by
    apply c.hom_ext
    · rw [Category.assoc, Category.assoc, ha', changeParam_fst, promoteIso_fst, Category.assoc, hb]
    · rw [Category.assoc, Category.assoc, ha, changeParam_snd_assoc, promoteIso_snd_assoc,
        Category.assoc, hg, hb', pullback.condition_assoc]
  simp only [promote_apply, specializeLine, PicCore.restrictLine, Scheme.Hom.picMap_picMap]
  congr 2
  apply pullback.hom_ext
  · simp only [Category.assoc, act, pullback.lift_fst, changeParam_fst, promoteIso_fst,
      PicCore.restrictObj_fst_assoc]
    rw [← Category.assoc _ a, ← Category.assoc _ (_ ≫ a), h, Category.assoc,
      ← reassoc_of% hα, hb]
  · simp only [Category.assoc, act, pullback.lift_snd, changeParam_snd, promoteIso_snd_assoc,
      PicCore.restrictObj_snd_assoc]

private theorem promote_normalize (e : SFT.Cart i Y X) (y : PicCore.star k ⟶ Y)
    (hy : y.hom ≫ e.hom = i ≫ s.hom) (M : Lines X (down i R)) :
    promote e R (RelPic.normalize X s M) = PicCore.normalize y (promote e R M) := by
  rw [normalize_apply, map_sub, PicCore.normalize_apply, atBase_promote s e hy]
  simp only [promote_apply, twist, PicCore.twist, Scheme.Hom.picMap_picMap, promoteIso_snd]

end

include c in
/-- Classify the normalized pullback on an arbitrary family over the extension.
The formula holds on every field-valued fibre, with pullbacks presented by arbitrary
cartesian squares. In particular it applies to both the generic and special fibres. -/
theorem exists_action {J : AGp S} {P : Lines X (RelPic.over J.alg)}
    (r : RepresentsZero X s J P) (t : T.left ⟶ S') (ht : t ≫ u = T.hom)
    (f : T ⟶ RelPic.over J.alg) :
    ∃ n : T ⟶ RelPic.over J.alg,
      ∀ {k : Type} [Field k] {i : Sp k ⟶ S} {Y : SchFT k} {R : Over (Sp k)}
        (e : SFT.Cart i Y X) (v : Sp k ⟶ S')
        (b : Y.X ⟶ Z.left), b ≫ p = e.hom → b ≫ Z.hom = Y.π ≫ v →
        ∀ (α : Y ⟶ Y), α.hom ≫ b = b ≫ H.left →
        ∀ (y : PicCore.star k ⟶ Y), y.hom ≫ e.hom = i ≫ s.hom →
        ∀ (g : down i R ⟶ T), g.left ≫ t = R.hom ≫ v →
          promote e R (specializeLine X (g ≫ n) P) =
            PicCore.normalize y (PicCore.restrictLine α (promote e R
              (specializeLine X (g ≫ f) P))) := by
  obtain ⟨a, ha', ha⟩ := lift_parameter c t ht
  let M := specializeLine X f P
  let N := (act H t ht a ha c.w).picMap M
  have hn : Neutral X N := neutral_act c H ht ha ha' M (Neutral.specialize X r.neutral f)
  have hn' : Neutral X (RelPic.normalize X s N) := by
    intro k _ _ i g
    have : Unique (Over.mk i).left := inferInstanceAs (Unique (Sp k))
    rw [specialize_normalize, normalize_eq_self]
    exact hn i g
  obtain ⟨n, h, -⟩ := r.universal _ hn' (based_normalize ..)
  refine ⟨n, ?_⟩
  intro k _ i Y R e v b hb hb' α hα y hy g hg
  rw [← specializeLine_specializeLine, h, specialize_normalize, promote_normalize e y hy,
    ← specializeLine_specializeLine X g f, ← promote_act c H ht ha ha' e v b hb hb' α hα g hg]

end SectionConjecture.PicardComparison
