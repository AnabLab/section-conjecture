import SectionConjecture.Standard.PicardComparison.Parameter
import SectionConjecture.Standard.PicardComparison.OnFibre
import SectionConjecture.AbelianVarieties.GoodModelBaseChangeExtension

/-!
# One relative endomorphism over an extension of the base

For S8 and S10 of step 5 in #2313 (Lemma 4.1), specialize the pullback action
over an extension of the valuation ring to any field over that ring.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Limits
open OAI.NumberTheory.Transcendence OAI.AlgebraicGeometry.FunctionFieldBSD
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace SectionConjecture.PicardComparison

open SmoothProjCurve.GoodModel (pullback_obj_congr)

section Tower

variable {S U V : Scheme.{0}} {u : U ⟶ S} {v : V ⟶ U} {i : V ⟶ S}

/-- The canonical comparison from iterated to single base change. -/
def tower (h : v ≫ u = i) (A : Over S) :
    (Over.pullback v).obj ((Over.pullback u).obj A) ≅ (Over.pullback i).obj A :=
  ((Over.pullbackComp v u).app A).symm ≪≫ eqToIso (pullback_obj_congr h A)

instance (h : v ≫ u = i) (A : Over S) [MonObj A] : IsMonHom (tower h A).hom := by
  have h' : IsMonHom (tower h A).inv := by
    have he : (tower h A).inv =
        (SAVGoodModel.pullbackCompIso h.symm A (Iso.refl _)).hom := by
      subst i
      simp [tower, SAVGoodModel.pullbackCompIso]
    rw [he]
    have : IsMonHom (Iso.refl ((Over.pullback u).obj A)).hom :=
      inferInstanceAs (IsMonHom (𝟙 ((Over.pullback u).obj A)))
    exact SAVGoodModel.isMonHom_pullbackCompIso h.symm A (Iso.refl _)
  have : IsMonHom (tower h A).symm.hom := h'
  exact inferInstanceAs (IsMonHom (tower h A).symm.inv)

/-- Projection of the comparison to the original scheme. -/
@[reassoc]
theorem tower_fst (h : v ≫ u = i) (A : Over S) :
    (tower h A).hom.left ≫ pullback.fst A.hom i =
      pullback.fst (pullback.snd A.hom u) v ≫ pullback.fst A.hom u := by
  subst i
  change (((Over.pullbackComp v u).inv.app A) ≫ 𝟙 _).left ≫ _ = _
  rw [Category.comp_id]
  simp only [Over.pullbackComp, conjugateIsoEquiv_apply_inv, Iso.symm_inv, conjugateEquiv_apply_app,
    Functor.comp_obj, Over.comp_left, Category.assoc]
  simp [pullback.lift_fst, pullback.lift_fst_assoc, -Over.pullback_obj_left]

/-- Projection of the inverse comparison. -/
@[reassoc]
theorem tower_inv_fst (h : v ≫ u = i) (A : Over S) :
    (tower h A).inv.left ≫ pullback.fst (pullback.snd A.hom u) v ≫ pullback.fst A.hom u =
      pullback.fst A.hom i := by
  rw [← tower_fst h A, ← Category.assoc, ← Over.comp_left, Iso.inv_hom_id, Over.id_left,
    Category.id_comp]

/-- Naturality of the comparison in the original scheme. -/
@[reassoc]
theorem tower_naturality (h : v ≫ u = i) {A B : Over S} (f : A ⟶ B) :
    (Over.pullback v).map ((Over.pullback u).map f) ≫ (tower h B).hom =
      (tower h A).hom ≫ (Over.pullback i).map f := by
  subst i
  change _ ≫ ((Over.pullbackComp v u).inv.app B ≫ 𝟙 _) =
    ((Over.pullbackComp v u).inv.app A ≫ 𝟙 _) ≫ _
  rw [Category.comp_id, Category.comp_id]
  exact (Over.pullbackComp v u).inv.naturality f

/-- The endomorphism on a fibre after identifying the two pullbacks. -/
def onFibre (h : v ≫ u = i) {A : Over S}
    (n : (Over.pullback u).obj A ⟶ (Over.pullback u).obj A) :
    (Over.pullback i).obj A ⟶ (Over.pullback i).obj A :=
  (tower h A).inv ≫ (Over.pullback v).map n ≫ (tower h A).hom

end Tower

section Action

variable {S U : Scheme.{0}} (u : U ⟶ S) {X : SFT S} {s : SFT.base S ⟶ X}
  {J : AGp S} {P : RelPic.Lines X (RelPic.over J.alg)}
  {Z : Over U} {p : Z.left ⟶ X.X}

open RelPic (down downMap promote specializeLine)

private theorem map_fst {V S : Scheme.{0}} (v : V ⟶ S) {A B : Over S} (f : A ⟶ B) :
    ((Over.pullback v).map f).left ≫ pullback.fst B.hom v =
      pullback.fst A.hom v ≫ f.left := pullback.lift_fst ..

private theorem promote_eq {k : Type} [Field k] {i : Sp k ⟶ S} {Y : SchFT k}
    (e : SFT.Cart i Y X) {R : Over (Sp k)} (a : R ⟶ (Over.pullback i).obj J.over)
    (f : down i R ⟶ RelPic.over J.alg) (h : a.left ≫ pullback.fst J.over.hom i = f.left) :
    promote e R (specializeLine X f P) = PicCore.specializeLine Y a (fibreLine e J P) := by
  let ha : R ⟶ PicCore.over (J.alg.baseChange i) := a
  have he : downMap i ha ≫ RelPic.cartParam (J.alg.cart i) = f :=
    Over.OverMorphism.ext h
  exact (congrArg (fun g ↦ promote e R (specializeLine X g P)) he.symm).trans
    (RelPic.specialize_baseLine e (J.alg.cart i) ha P).symm

/-- A relative endomorphism over `U` inducing the normalized action of `H` on every
field fibre. This uses the universal property over `S` with a parameter scheme over `U`. -/
theorem exists_onFibre (c : IsPullback p Z.hom X.π u) (H : Z ⟶ Z)
    (r : RelPic.RepresentsZero X s J P) :
    ∃ n : (Over.pullback u).obj J.over ⟶ (Over.pullback u).obj J.over,
      ∀ {k : Type} [Field k] {i : Sp k ⟶ S} {Y : SchFT k} (e : SFT.Cart i Y X)
        (v : Sp k ⟶ U) (h : v ≫ u = i)
        (b : Y.X ⟶ Z.left), b ≫ p = e.hom → b ≫ Z.hom = Y.π ≫ v →
        ∀ (α : Y ⟶ Y), α.hom ≫ b = b ≫ H.left →
        ∀ (y : PicCore.star k ⟶ Y), y.hom ≫ e.hom = i ≫ s.hom →
        PicCore.specializeLine Y (onFibre h n) (fibreLine e J P) =
          PicCore.normalize y (PicCore.restrictLine α (fibreLine e J P)) := by
  let B := (Over.pullback u).obj J.over
  let T := Over.mk (B.hom ≫ u)
  let f : T ⟶ RelPic.over J.alg := Over.homMk (pullback.fst J.over.hom u) pullback.condition
  obtain ⟨m, hm⟩ := exists_action c H r B.hom rfl f
  let n : B ⟶ B := Over.homMk (pullback.lift m.left B.hom m.w) (pullback.lift_snd ..)
  have hn : n.left ≫ pullback.fst J.over.hom u = m.left := pullback.lift_fst ..
  refine ⟨n, ?_⟩
  intro k _ i Y e v h b hb hb' α hα y hy
  let R := (Over.pullback i).obj J.over
  let t := tower h J.over
  let q := t.inv.left ≫ pullback.fst B.hom v
  have hq : q ≫ B.hom = R.hom ≫ v := by
    unfold q
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    exact congrArg (· ≫ v) t.inv.w
  let g : down i R ⟶ T := Over.homMk q (by
    change q ≫ B.hom ≫ u = R.hom ≫ i
    rw [← Category.assoc, hq, Category.assoc, h])
  have h₁ : Over.Hom.left (𝟙 R) ≫ pullback.fst J.over.hom i = (g ≫ f).left := by
    rw [Over.id_left, Category.id_comp]
    exact (tower_inv_fst h J.over).symm
  have h₂ : (onFibre h n).left ≫ pullback.fst J.over.hom i = (g ≫ m).left := by
    rw [onFibre, Over.comp_left, Over.comp_left, Category.assoc, Category.assoc, tower_fst,
      ← Category.assoc ((Over.pullback v).map n).left]
    have hn' : ((Over.pullback v).map n).left ≫ pullback.fst (pullback.snd J.over.hom u) v =
        pullback.fst B.hom v ≫ n.left := map_fst v n
    rw [hn', Category.assoc, hn]
    exact (Category.assoc t.inv.left (pullback.fst B.hom v) m.left).symm
  have h₃ := hm e v b hb hb' α hα y hy g hq
  rw [promote_eq e _ _ h₁, promote_eq e _ _ h₂, PicCore.specializeLine_id] at h₃
  exact h₃

end Action

end SectionConjecture.PicardComparison
