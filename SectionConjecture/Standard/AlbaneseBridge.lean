import SectionConjecture.Foundations.AbelJacobiSystem
import SectionConjecture.Standard.Jacobian
import SectionConjecture.Foundations.AbVarBridge
import SectionConjecture.LogBound.Extension.Models
import OAI.NumberTheory.Transcendence.Geo.Spread.UnifAGp
import TauCeti.AlgebraicGeometry.GroupScheme.CentralIsogeny.BaseChange

/-!
# The Albanese property in the TauCeti interface

Transport the pointed universal property for MixedTate group schemes to the
category of TauCeti abelian varieties.
-/

namespace SectionConjecture.JacobianExistence

open CategoryTheory Limits AlgebraicGeometry CartesianMonoidalCategory MonoidalCategory MonObj
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.AGp
open OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods
open OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore (star)
open TauCeti.AlgebraicGeometry
open LogBound.Vertical (model model_abVar)

noncomputable section

variable {K : Type} [Field K]

private abbrev asSAV {J : AGp (Sp K)} (hJ : J.AbVar) : SAV.AbVar K where
  sch := J.over
  proper := (J.abVar_iff_of_field.mp hJ).1
  integral := (J.abVar_iff_of_field.mp hJ).2
  group := J.overGrp

/-- View the underlying proper geometrically integral group scheme as a TauCeti abelian variety. -/
abbrev asTC {J : AGp (Sp K)} (hJ : J.AbVar) : AbelianVariety K :=
  (asSAV hJ).toTC

/-- The group structure of the MixedTate model of `A` is `A`'s own. -/
theorem model_group (A : AbelianVariety K) : (model (ofTC A)).overGrp = A.grpObj := by
  have : IsSFT A.toOver.hom := AGp.isSFT_of_over_field A.toOver
  exact AGp.overGrp_fromCommOver A.toOver

private theorem model_zero (A : AbelianVariety K) :
    η[A.toOver].left = (model (ofTC A)).zeroHom.hom :=
  (congrArg (fun t : GrpObj A.toOver ↦ t.toMonObj.one.left) (model_group A)).symm

private theorem model_mul (A : AbelianVariety K) :
    (model (ofTC A)).addHom.hom = μ[A.toOver].left :=
  congrArg (fun t : GrpObj A.toOver ↦ t.toMonObj.mul.left) (model_group A)

private theorem exists_tcHom {A B : AbelianVariety K} (ψ : model (ofTC A) ⟶ model (ofTC B)) :
    ∃ Ψ : A ⟶ B, AbelianVariety.Hom.toOverHom Ψ = ψ.asOver := by
  have h : @IsMonHom _ _ _ A.toOver B.toOver (model (ofTC A)).overGrp.toMonObj
      (model (ofTC B)).overGrp.toMonObj ψ.asOver :=
    inferInstanceAs (IsMonHom ψ.asOver)
  rw [model_group A, model_group B] at h
  let f : A.toOver ⟶ B.toOver := ψ.asOver
  have hf : IsMonHom f := h
  exact ⟨AbelianVariety.Hom.mk' f (IsMonHom.one_hom f) (IsMonHom.mul_hom f),
    AbelianVariety.Hom.toOverHom_mk' f _ _⟩

/-- A homomorphism of TauCeti abelian varieties is a homomorphism of their MixedTate models. -/
theorem exists_agpHom {A B : AbelianVariety K} (Ψ : A ⟶ B) :
    ∃ ψ : model (ofTC A) ⟶ model (ofTC B), ψ.asOver = AbelianVariety.Hom.toOverHom Ψ := by
  let f := AbelianVariety.Hom.toOverHom Ψ
  have h : @IsMonHom _ _ _ A.toOver B.toOver (model (ofTC A)).overGrp.toMonObj
      (model (ofTC B)).overGrp.toMonObj f := by
    rw [model_group A, model_group B]
    change IsMonHom (AbelianVariety.Hom.toOverHom Ψ)
    infer_instance
  exact @AGp.exists_asOver _ (model (ofTC A)) (model (ofTC B)) f h

/-- TauCeti's base change is Cartesian on the corresponding MixedTate group schemes. -/
theorem exists_cart_baseChange_proj {J₀ : AGp (Sp K)} (hJ₀ : J₀.AbVar)
    (L : Type) [Field L] [Algebra K L] :
    ∃ g : Cart (Sp.map (algebraMap K L)) (model (ofTC ((asTC hJ₀).baseChange L))) J₀,
      g.alg.hom = SmoothProjCurve.baseChangeFst (asTC hJ₀) L := by
  let u := Sp.map (algebraMap K L)
  let J := (asTC hJ₀).baseChange L
  let G := model (ofTC J)
  let a : SFT.Cart u G.alg J₀.alg := ⟨pullback.fst J₀.alg.π u, IsPullback.of_hasPullback _ _⟩
  refine ⟨⟨a, AGp.cartAdditive_of_add ?_⟩, rfl⟩
  let T := J.toOver ⊗ J.toOver
  let e := TauCeti.GroupScheme.baseChangePointMulEquiv u (Grp.mk J₀.over) T
  have he (f : T ⟶ J.toOver) : (e f).left = f.left ≫ a.hom := rfl
  let f := CartesianMonoidalCategory.fst J.toOver J.toOver
  let g := CartesianMonoidalCategory.snd J.toOver J.toOver
  have h := congrArg Over.Hom.left (map_mul e f g)
  change (e (f * g)).left = (e f * e g).left at h
  rw [he] at h
  change G.addHom.hom ≫ a.hom = (a.prod a).hom ≫ μ[J₀.over].left
  rw [model_mul J, MonObj.mul_eq_mul]
  change (f * g).left ≫ a.hom = (a.prod a).hom ≫ μ[J₀.over].left
  refine h.trans ?_
  change (CartesianMonoidalCategory.lift (e f) (e g) ≫ μ[J₀.over]).left = _
  rw [Over.comp_left]
  congr 1
  apply pullback.hom_ext
  · change (CartesianMonoidalCategory.lift (e f) (e g)).left ≫
        (CartesianMonoidalCategory.fst J₀.over J₀.over).left =
      (a.prod a).hom ≫ (SFT.fst J₀.alg J₀.alg).hom
    rw [← Over.comp_left, lift_fst, he]
    exact (a.prod_fst a).symm
  · change (CartesianMonoidalCategory.lift (e f) (e g)).left ≫
        (CartesianMonoidalCategory.snd J₀.over J₀.over).left =
      (a.prod a).hom ≫ (SFT.snd J₀.alg J₀.alg).hom
    rw [← Over.comp_left, lift_snd, he]
    exact (a.prod_snd a).symm

/-- TauCeti's base change is Cartesian on the corresponding MixedTate group schemes. -/
theorem exists_cart_baseChange {J₀ : AGp (Sp K)} (hJ₀ : J₀.AbVar)
    (L : Type) [Field L] [Algebra K L] :
    Nonempty (Cart (Sp.map (algebraMap K L)) (model (ofTC ((asTC hJ₀).baseChange L))) J₀) := by
  obtain ⟨g, -⟩ := exists_cart_baseChange_proj hJ₀ L
  exact ⟨g⟩

/-- The pointed universal property for a specified map is preserved by the
comparison between group schemes and TauCeti's category of abelian varieties. -/
theorem isAlbanese_of_pointed {X : SmoothProjCurve K} {L : Type} [Field L] [Algebra K L]
    (x₀ : X.Point L) (J : AbelianVariety L)
    (b : X.sftBaseChange L ⟶ (model (ofTC J)).alg)
    (hb : (⟨x₀.left, Over.w x₀⟩ : star L ⟶ X.sftBaseChange L) ≫ b =
      (model (ofTC J)).zeroHom)
    (hu : ∀ A : AGp (Sp L), A.AbVar → ∀ f : X.sftBaseChange L ⟶ A.alg,
      (⟨x₀.left, Over.w x₀⟩ : star L ⟶ X.sftBaseChange L) ≫ f = A.zeroHom →
        ∃! ψ : model (ofTC J) ⟶ A, b ≫ ψ.alg = f) :
    AbelianVariety.IsAlbanese x₀ (Over.homMk b.hom b.over : X.baseChange L ⟶ J.toOver) := by
  let x : star L ⟶ X.sftBaseChange L := ⟨x₀.left, Over.w x₀⟩
  refine ⟨?_, fun A f hf ↦ ?_⟩
  · apply Over.OverMorphism.ext
    change x.hom ≫ b.hom = η[J.toOver].left
    exact (congrArg SFT.Hom.hom hb).trans (model_zero J).symm
  · let f' : X.sftBaseChange L ⟶ (model (ofTC A)).alg := ⟨f.left, Over.w f⟩
    have hf' : x ≫ f' = (model (ofTC A)).zeroHom := by
      apply SFT.Hom.ext
      exact (congrArg Over.Hom.left hf).trans (model_zero A)
    obtain ⟨ψ, hψ, huniq⟩ := hu (model (ofTC A)) (model_abVar _) f' hf'
    obtain ⟨Ψ, hΨ⟩ := exists_tcHom ψ
    refine ⟨Ψ, ?_, fun Ψ' h' ↦ ?_⟩
    · apply Over.OverMorphism.ext
      change b.hom ≫ (AbelianVariety.Hom.toOverHom Ψ).left = f.left
      rw [hΨ]
      exact congrArg SFT.Hom.hom hψ
    · obtain ⟨ψ', hψ'⟩ := exists_agpHom Ψ'
      have hbψ' : b ≫ ψ'.alg = f' := by
        apply SFT.Hom.ext
        change b.hom ≫ ψ'.asOver.left = f.left
        rw [hψ']
        exact congrArg Over.Hom.left h'
      apply AbelianVariety.Hom.toOverHom_injective
      rw [← hψ', hΨ, huniq ψ' hbψ']

open OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore (toOver)
open OAI.AlgebraicGeometry.FunctionFieldBSD

/-- Changing the base point in the group scheme presentation gives the same
translation in the abelian variety presentation. -/
theorem translate_of_model {X : SmoothProjCurve K} {L : Type} [Field L] [Algebra K L]
    (J : AbelianVariety L) (y : X.Point L)
    (b b' : X.sftBaseChange L ⟶ (model (ofTC J)).alg)
    (h : letI : GrpObj (PicCore.over (model (ofTC J)).alg) := (model (ofTC J)).overGrp
         toOver b' = toOver b / toOver ((X.sftBaseChange L).toBase ≫
           (⟨y.left, Over.w y⟩ : star L ⟶ X.sftBaseChange L) ≫ b)) :
    (Over.homMk b'.hom b'.over : X.baseChange L ⟶ J.toOver) =
      (Over.homMk b.hom b.over : X.baseChange L ⟶ J.toOver) /
        (toUnit _ ≫ y ≫ (Over.homMk b.hom b.over : X.baseChange L ⟶ J.toOver)) := by
  rw [model_group J] at h
  exact h

/-- The pointed Albanese property for the MixedTate group scheme supplies Jacobian
data in TauCeti's conventions over every field extension. -/
theorem jacobiansExist_of_albaneseModel
    (exists_albaneseModel : ∀ {K : Type} [Field K] (X : SmoothProjCurve K),
      ∃ J₀ : AGp (Sp K), J₀.AbVar ∧ ∀ (L : Type) [Field L] [Algebra K L] {G : AGp (Sp L)}
        (_ : Cart (Sp.map (algebraMap K L)) G J₀) (x₀ : star L ⟶ X.sftBaseChange L),
        ∃ b : X.sftBaseChange L ⟶ G.alg, x₀ ≫ b = G.zeroHom ∧
          ∀ A : AGp (Sp L), A.AbVar → ∀ f : X.sftBaseChange L ⟶ A.alg, x₀ ≫ f = A.zeroHom →
            ∃! ψ : G ⟶ A, b ≫ ψ.alg = f) : JacobiansExist := by
  intro K _ X
  obtain ⟨J₀, hJ₀, H⟩ := exists_albaneseModel X
  have key (L : Type) [Field L] [Algebra K L] (x₀ : X.Point L) :
      ∃ a : X.baseChange L ⟶ ((asTC hJ₀).baseChange L).toOver,
        AbelianVariety.IsAlbanese x₀ a := by
    let J := (asTC hJ₀).baseChange L
    obtain ⟨g⟩ := exists_cart_baseChange hJ₀ L
    let x : star L ⟶ X.sftBaseChange L := ⟨x₀.left, Over.w x₀⟩
    obtain ⟨b, hb, hu⟩ := H L g x
    exact ⟨_, isAlbanese_of_pointed x₀ J b hb hu⟩
  let a (L : Type) [Field L] [Algebra K L] (x₀ : X.Point L) := (key L x₀).choose
  exact ⟨⟨asTC hJ₀, a, fun L _ _ x₀ ↦ (key L x₀).choose_spec⟩⟩

end
end SectionConjecture.JacobianExistence
