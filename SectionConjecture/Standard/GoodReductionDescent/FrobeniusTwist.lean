import SectionConjecture.Standard.GoodReductionDual
import SectionConjecture.AbelianVarieties.GoodModelBaseChangeAV
import SectionConjecture.Standard.IsogenyFactor
import OAI.AlgebraicGeometry.Picard.Homomorphisms.Affine
import OAI.AlgebraicGeometry.Picard.Homomorphisms.Group
import OAI.AlgebraicGeometry.Picard.Homomorphisms.Properties

/-!
# Good reduction and Frobenius twists

Let `O` be a discrete valuation ring of a field `k`, and `A` an abelian variety over `k`.

* `hasGoodReduction_twistBy`: good reduction passes to the base change `twistBy φ A` along any
  homomorphism of fields `φ`.
* `hasGoodReduction_of_isogeny`: if `A → B` is an isogeny and `B` has good reduction, so does `A`.
  An isogeny has a quasi-inverse, so this is the case of one factor of
  `Standard.hasGoodReduction_of_sum_comp_eq`.
* `hasGoodReduction_of_twistBy_pow`: in characteristic `p`, if the base change of `A` along
  `x ↦ x ^ p ^ n` has good reduction, so does `A`, because the relative Frobenius is an isogeny
  from `A` to its Frobenius twist.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.AGp
open OAI.AlgebraicGeometry.Picard.Homomorphisms
open scoped MonObj CategoryTheory.Obj

namespace SectionConjecture.Standard.GoodReductionDescent

open LogBound.Vertical (model model_abVar)
open IsogenyFactor (exists_agpHom)

variable {k : Type} [Field k]

/-- The base change of an abelian variety along a homomorphism of fields. -/
def twistBy {K : Type} [Field K] (φ : k →+* K) (A : SAV.AbVar k) : SAV.AbVar K :=
  letI := φ.toAlgebra
  A.baseChange K

/-- Pullback of group objects along a composite is the iterated pullback. -/
def monPullbackComp {X Y Z : Scheme.{0}} {f : X ⟶ Y} {g : Y ⟶ Z} {c : X ⟶ Z} (h : f ≫ g = c)
    (M : Mon (Over Z)) : (Over.pullback f).mapMon.obj ((Over.pullback g).mapMon.obj M) ≅
      (Over.pullback c).mapMon.obj M :=
  ((Functor.mapMonCompIso (F := Over.pullback g) (G := Over.pullback f)).app M).symm ≪≫
    (Functor.mapMonNatIso (Over.pullbackComp f g)).symm.app M ≪≫ SAVGoodModel.monPullbackCongr h M

private theorem pullbackComp_fst {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (M : Over Z) :
    ((Over.pullbackComp f g).inv.app M).left ≫ pullback.fst M.hom (f ≫ g) =
      pullback.fst (pullback.snd M.hom g) f ≫ pullback.fst M.hom g := by
  simp only [Over.pullbackComp, conjugateIsoEquiv_apply_inv, Iso.symm_inv, conjugateEquiv_apply_app,
    Functor.comp_obj, Over.comp_left, Category.assoc]
  simp [pullback.lift_fst, pullback.lift_fst_assoc, -Over.pullback_obj_left]

/-- The isomorphism `monPullbackComp` is compatible with the projections. -/
theorem monPullbackComp_fst {X Y Z : Scheme.{0}} {f : X ⟶ Y} {g : Y ⟶ Z} {c : X ⟶ Z} (h : f ≫ g = c)
    (M : Mon (Over Z)) : (monPullbackComp h M).hom.hom.left ≫ pullback.fst M.X.hom c =
      pullback.fst (pullback.snd M.X.hom g) f ≫ pullback.fst M.X.hom g := by
  subst h
  refine Eq.trans ?_ (pullbackComp_fst f g M.X)
  change (𝟙 _ ≫ ((Over.pullbackComp f g).inv.app M.X).left ≫ 𝟙 _) ≫ _ = _
  rw [Category.id_comp, Category.comp_id]

/-- Base change of abelian varieties is transitive. -/
def twistByComp {K M : Type} [Field K] [Field M] (φ : k →+* K) (ψ : K →+* M) (χ : k →+* M)
    (h : ψ.comp φ = χ) (A : SAV.AbVar k) :
    Mon.mk (twistBy ψ (twistBy φ A)).sch ≅ Mon.mk (twistBy χ A).sch :=
  monPullbackComp (f := Spec.map (CommRingCat.ofHom ψ)) (g := Spec.map (CommRingCat.ofHom φ))
    (c := Spec.map (CommRingCat.ofHom χ))
    (by rw [← h, CommRingCat.ofHom_comp, Spec.map_comp]) (Mon.mk A.sch)

/-- The isomorphism `twistByComp` is compatible with the projections to `A`. -/
theorem twistByComp_fst {K M : Type} [Field K] [Field M] (φ : k →+* K) (ψ : K →+* M) (χ : k →+* M)
    (h : ψ.comp φ = χ) (A : SAV.AbVar k) :
    (twistByComp φ ψ χ h A).hom.hom.left ≫
        pullback.fst A.sch.hom (Spec.map (CommRingCat.ofHom χ)) =
      pullback.fst (twistBy φ A).sch.hom (Spec.map (CommRingCat.ofHom ψ)) ≫
        pullback.fst A.sch.hom (Spec.map (CommRingCat.ofHom φ)) :=
  monPullbackComp_fst _ (Mon.mk A.sch)

/-- The base change along the identity. -/
def twistByIdIso (A : SAV.AbVar k) : Mon.mk (twistBy (RingHom.id k) A).sch ≅ Mon.mk A.sch :=
  SAVGoodModel.monPullbackCongr (by simp) (Mon.mk A.sch) ≪≫
    (Functor.mapMonNatIso Over.pullbackId).app (Mon.mk A.sch) ≪≫ Functor.mapMonIdIso.app _

/-- Good reduction passes to the base change along a homomorphism of fields. -/
theorem hasGoodReduction_twistBy {K : Type} [Field K] {O : ValuationSubring k}
    {W : ValuationSubring K} (φ : k →+* K) (hW : W.comap φ = O) {A : SAV.AbVar k}
    (hA : A.HasGoodReduction O) {B : SAV.AbVar K} (e : Mon.mk (twistBy φ A).sch ≅ Mon.mk B.sch) :
    B.HasGoodReduction W := by
  obtain ⟨𝒜⟩ := hA
  let e' : (Over.pullback (Spec.map (CommRingCat.ofHom φ))).obj A.sch ≅ B.sch :=
    (Mon.forget _).mapIso e
  have : IsMonHom e'.hom := e.hom.isMonHom_hom
  exact ⟨SAVGoodModel.baseChange 𝒜 φ hW B e'⟩

private theorem model_group (A : SAV.AbVar k) : (model A).overGrp = A.group := by
  have : IsSFT A.sch.hom := AGp.isSFT_of_over_field A.sch
  exact AGp.overGrp_fromCommOver A.sch

private theorem asOver_nsmul_id (A : SAV.AbVar k) {n : ℕ} (hn : 1 ≤ n) :
    (n • 𝟙 (model A)).asOver = AbelianVariety.Hom.toOverHom
      (AbelianVariety.End.toHom (n : AbelianVariety.End A.toTC)) := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [one_smul, asOver_id, Nat.cast_one, AbelianVariety.End.toHom_one,
      AbelianVariety.Hom.toOverHom_id]
    rfl
  | succ n _ ih =>
    rw [succ_nsmul, asOver_add, ih, asOver_id, Nat.cast_succ, AbelianVariety.End.toHom_add,
      AbelianVariety.End.toHom_one, AbelianVariety.Hom.toOverHom_mul,
      AbelianVariety.Hom.toOverHom_id, model_group A]
    rfl

/-- Good reduction passes from the target of an isogeny to its source. -/
theorem hasGoodReduction_of_isogeny (O : ValuationSubring k) [IsDiscreteValuationRing O]
    {A B : SAV.AbVar k} (f : A.sch ⟶ B.sch) [IsMonHom f] [IsFinite f.left] [Surjective f.left]
    (hB : B.HasGoodReduction O) : A.HasGoodReduction O := by
  obtain ⟨F, hF⟩ := exists_agpHom f
  have hs : Surjective F.alg.hom := by
    rw [← AGp.asOver_left, hF]
    exact ‹Surjective f.left›
  have hfin : IsFinite F.alg.hom := by
    rw [← AGp.asOver_left, hF]
    exact ‹IsFinite f.left›
  obtain ⟨n, G, hn, hFG, -⟩ := AGp.IsogenyTheory.quasiInv
    (⟨hfin, AGp.IsogenyTheory.flat (model_abVar A) (model_abVar B) F hs, hs⟩ : AGp.Isogeny F)
  have hG : IsMonHom (M := B.sch) (N := A.sch) G.asOver := by
    have h : @IsMonHom _ _ _ B.sch A.sch (model B).overGrp.toMonObj
        (model A).overGrp.toMonObj G.asOver :=
      (inferInstance : IsMonHom (M := (model B).over) (N := (model A).over) G.asOver)
    rwa [model_group B, model_group A] at h
  let t : A.toTC ⟶ B.toTC := AbelianVariety.Hom.mk' f (IsMonHom.one_hom f) (IsMonHom.mul_hom f)
  let s : B.toTC ⟶ A.toTC :=
    AbelianVariety.Hom.mk' (A := B.toTC) (B := A.toTC) G.asOver hG.one_hom hG.mul_hom
  refine hasGoodReduction_of_sum_comp_eq O (B := A.toTC) (A := fun _ : Unit ↦ B.toTC)
    (fun _ ↦ t) (fun _ ↦ s) (Nat.pos_of_ne_zero hn) ?_ (fun _ ↦ hB)
  rw [Fintype.sum_unique]
  apply AbelianVariety.End.toHom_injective
  apply AbelianVariety.Hom.toOverHom_injective
  rw [AbelianVariety.End.toHom_ofHom, AbelianVariety.Hom.toOverHom_comp,
    ← asOver_nsmul_id A (Nat.pos_of_ne_zero hn), ← hFG, asOver_comp, hF]
  rfl

/-- The relative Frobenius over a field, as an isogeny onto the base change along Frobenius. -/
theorem exists_frobenius_isogeny (p : ℕ) (hp : p.Prime) [CharP k p] (A : SAV.AbVar k) :
    ∃ f : A.sch ⟶ (twistBy (Frobenius.Construction.powerRingHom p hp k (CharP.cast_eq_zero k p))
      A).sch, IsMonHom f ∧ IsFinite f.left ∧ Surjective f.left := by
  have key : ∀ g, g = Frobenius.Construction.absoluteFrobenius p hp (Spec (.of k))
      (Affine.Construction.prime_eq_zero_spec p k (CharP.cast_eq_zero k p)) →
      ∃ f : A.sch ⟶ (Over.pullback g).obj A.sch, IsMonHom f ∧ IsFinite f.left ∧
        Surjective f.left := by
    rintro g rfl
    let f := Frobenius.Construction.relativeFrobenius p hp
      (Affine.Construction.prime_eq_zero_spec p k (CharP.cast_eq_zero k p)) A.sch
    exact ⟨f, (inferInstance : IsMonHom f), (inferInstance : IsFinite f.left),
      (inferInstance : Surjective f.left)⟩
  exact key _ (Affine.Construction.absoluteFrobenius_spec p hp k (CharP.cast_eq_zero k p)).symm

/-- An abelian variety has good reduction if its base change along a power of Frobenius does. -/
theorem hasGoodReduction_of_twistBy_pow (O : ValuationSubring k) [IsDiscreteValuationRing O]
    (p : ℕ) (hp : p.Prime) [CharP k p] (n : ℕ) (A : SAV.AbVar k) (φ : k →+* k)
    (hφ : ∀ x, φ x = x ^ p ^ n) (h : (twistBy φ A).HasGoodReduction O) :
    A.HasGoodReduction O := by
  have hid : O.comap (RingHom.id k) = O := ValuationSubring.ext _ _ fun x ↦ Iff.rfl
  let F := Frobenius.Construction.powerRingHom p hp k (CharP.cast_eq_zero k p)
  have _ : ExpChar k p := ExpChar.prime hp
  induction n generalizing A φ with
  | zero =>
    obtain rfl : φ = RingHom.id k := RingHom.ext fun x ↦ by simp [hφ]
    refine hasGoodReduction_twistBy (RingHom.id k) hid h ?_
    exact twistByComp _ _ (RingHom.id k) (by simp) A ≪≫ twistByIdIso A
  | succ n ih =>
    obtain ⟨f, _, _, _⟩ := exists_frobenius_isogeny p hp A
    refine hasGoodReduction_of_isogeny O f (ih (twistBy F A) (iterateFrobenius k p n)
      (fun x ↦ rfl) ?_)
    refine hasGoodReduction_twistBy (RingHom.id k) hid h ?_
    refine twistByComp _ _ φ (by simp) A ≪≫ (twistByComp _ _ φ ?_ A).symm
    refine RingHom.ext fun x ↦ ?_
    rw [hφ, pow_succ', pow_mul]
    rfl

end SectionConjecture.Standard.GoodReductionDescent
