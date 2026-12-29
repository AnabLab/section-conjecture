import SectionConjecture.Standard.PicardComparison.Extension

/-!
# Comparison of specialization with the Picard action

Use the generic and closed fibre of the relative Picard action from step 5 of
#2313 to compare specialization of the Jacobian action with pullback.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Limits IsLocalRing
open OAI.NumberTheory.Transcendence OAI.AlgebraicGeometry.FunctionFieldBSD
open TauCeti.AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace SectionConjecture.PicardComparison

open SmoothProjCurve
open SmoothProjCurve.GoodModel (comapRingHom spec_map_comp_comapRingHom)

section Models

variable {K : Type} [Field K] {O : ValuationSubring K} {X : SmoothProjCurve K}
  (𝒳 : X.NormalModel O) (𝒥 : X.AbelJacobiSystem) (𝒜 : (ofTC 𝒥.J).GoodModel O)
  {J : AGp (Spec (.of O))} {L : Type} [Field L] [Algebra K L] {O' : ValuationSubring L}
  (hO' : O'.comap (algebraMap K L) = O)

local notation "i" => Spec.map (CommRingCat.ofHom (algebraMap O K))
local notation "u" => Spec.map (CommRingCat.ofHom (comapRingHom (algebraMap K L) hO'))
local notation "v" => Spec.map (CommRingCat.ofHom (algebraMap O' L))
local notation "l" => Sp.map (algebraMap K L)
local notation "ρ" => Spec.map (CommRingCat.ofHom (residue O))

variable {s : SFT.base _ ⟶ 𝒳.toSFT} {P : RelPic.Lines 𝒳.toSFT (RelPic.over J.alg)}
  (r : RelPic.RepresentsZero 𝒳.toSFT s J P)
  (ρ' : O' →+* ResidueField O) (hρ' : ρ'.comp (comapRingHom (algebraMap K L) hO') = residue O)
local notation "w" => Spec.map (CommRingCat.ofHom ρ')

private theorem proj_generic :
    (extendedCurve 𝒳 hO').inv.left ≫ pullback.fst (pullback.snd 𝒳.sch.hom u) v ≫
      pullback.fst 𝒳.sch.hom u = ((X.toSFT.cart l).comp (genericCart 𝒳)).hom := by
  unfold extendedCurve
  exact square_inv_fst (spec_map_comp_comapRingHom (algebraMap K L) hO') 𝒳.generic

private theorem proj_closed :
    𝒳.specialFibreToBaseChange hO' ρ' hρ' ≫ pullback.fst 𝒳.sch.hom u =
      (𝒳.toSFT.cart ρ).hom := by
  unfold NormalModel.specialFibreToBaseChange
  exact (pullback.lift_fst ..).trans (Category.comp_id _)

private theorem proj_closed_snd :
    𝒳.specialFibreToBaseChange hO' ρ' hρ' ≫ pullback.snd 𝒳.sch.hom u =
      (RelPic.specialFibre 𝒳.toSFT).π ≫ w := by
  unfold NormalModel.specialFibreToBaseChange
  exact pullback.lift_snd ..

variable (h7 : IsIntegral (pullback 𝒳.sch.hom
        (Spec.map (CommRingCat.ofHom (FundamentalInequality.toMap hO')))) ∧
      OAI.NumericalDimensionOne.StalkwiseNormal (pullback 𝒳.sch.hom
        (Spec.map (CommRingCat.ofHom (FundamentalInequality.toMap hO')))))

private theorem generic_eq :
    HEq (extendedCurve 𝒳 hO') (𝒳.baseChange hO' h7).generic := by
  unfold extendedCurve NormalModel.baseChange
  rw [square, GoodModel.genericFibreBaseChangeIso]
  exact HEq.rfl

include r hρ' in
/-- Apply the relative Picard action to the two points of the valuation ring above
the generic and closed points of the original base. -/
theorem model_action (h : v ≫ u = l ≫ i) (h₀ : w ≫ u = ρ)
    (x : PicCore.star K ⟶ X.toSFT) (hx : x.hom ≫ (genericCart 𝒳).hom = i ≫ s.hom)
    (τ : Aut (X.baseChange L)) (T : Aut (𝒳.baseChange hO' h7).sch)
    (hT : (genericFibre O').map T.hom ≫ (𝒳.baseChange hO' h7).generic.hom =
      (𝒳.baseChange hO' h7).generic.hom ≫ τ.hom)
    (α : RelPic.specialFibre 𝒳.toSFT ⟶ RelPic.specialFibre 𝒳.toSFT)
    (hα : α.hom ≫ 𝒳.specialFibreToBaseChange hO' ρ' hρ' =
      𝒳.specialFibreToBaseChange hO' ρ' hρ' ≫ T.inv.left) :
    ∃ n : End ((Over.pullback u).obj J.over),
      (let Q := fibreLine ((X.toSFT.cart l).comp (genericCart 𝒳)) J P
       PicCore.specializeLine _ (onFibre h n) Q =
         PicCore.normalize (pointOver L x) (PicCore.restrictLine (curveAut L τ).inv Q)) ∧
      (let Q := fibreLine (𝒳.toSFT.cart ρ) J P
       PicCore.specializeLine _ (onFibre h₀ n) Q =
         PicCore.normalize (closedPointOf 𝒳 s) (PicCore.restrictLine α Q)) := by
  let D := (Over.pullback u).obj 𝒳.sch
  let m := pullback.fst 𝒳.sch.hom u
  have hm : IsPullback m D.hom 𝒳.toSFT.π u := .of_hasPullback _ _
  let b := 𝒳.specialFibreToBaseChange hO' ρ' hρ'
  exact on_both (A := 𝒳.sch) (Y := RelPic.specialFibre 𝒳.toSFT) r
    (genericCart 𝒳) (𝒳.toSFT.cart ρ) h h₀ x hx
    (closedPointOf 𝒳 s) (pullback.lift_fst ..) τ T hm (extendedCurve 𝒳 hO')
    (proj_generic 𝒳 hO') (genericFibre O') rfl (𝒳.baseChange hO' h7).sch rfl T HEq.rfl
    (𝒳.baseChange hO' h7).generic (generic_eq 𝒳 hO' h7) hT
    α b (proj_closed 𝒳 hO' ρ' hρ')
    (proj_closed_snd 𝒳 hO' ρ' hρ') hα

-- Work over the given model and the given identification of its generic fibre
-- before switching to the definitionally equal iterated pullback.
private theorem transport_of_heq {S U V W : Scheme.{0}} {p : U ⟶ S} {q : V ⟶ U}
    {f : W ⟶ S} {a : V ⟶ W} (h : q ≫ p = a ≫ f) {A B : Over S} {Y : Over W}
    (b : (Over.pullback f).obj A ≅ Y) (e : Y ≅ (Over.pullback f).obj B) (θ : A ≅ B)
    (hθ : (Over.pullback f).map θ.hom = b.hom ≫ e.hom)
    {C : Over U} (hC : C = (Over.pullback p).obj A)
    {Z : Over V} (hZ : Z = (Over.pullback a).obj Y)
    (F : Over U ⥤ Over V) (hF : F = Over.pullback q) (d : F.obj C ≅ Z)
    (hd : HEq d.hom ((square h A).hom ≫ (Over.pullback a).map b.hom ≫ 𝟙 _))
    (φ : Z ⟶ Z) (N : C ⟶ C) (hN : F.map N ≫ d.hom = d.hom ≫ φ)
    (ψ : (Over.pullback a).obj Y ⟶ (Over.pullback a).obj Y) (hψ : HEq φ ψ)
    (M : (Over.pullback p).obj A ⟶ (Over.pullback p).obj A) (hM : HEq N M)
    (k : (Over.pullback a).obj Y ≅ (Over.pullback (a ≫ f)).obj B)
    (hk : k = (Over.pullback a).mapIso e ≪≫ tower rfl B) :
    onFibre h (transport p θ M) = k.inv ≫ ψ ≫ k.hom := by
  subst F C Z k
  obtain rfl := eq_of_heq hψ
  obtain rfl := eq_of_heq hM
  exact generic_transport h b e θ hθ d (eq_of_heq hd) φ N hN

private theorem extended_generic (h : v ≫ u = l ≫ i) :
    HEq (goodModelBaseChange 𝒥 𝒜 hO').generic.hom
      ((square h 𝒜.sch).hom ≫ (Over.pullback l).map 𝒜.generic.hom ≫ 𝟙 _) := by
  unfold goodModelBaseChange
  rw [SAVGoodModel.baseChange_generic_hom, GoodModel.genericFibreBaseChangeIso, square]
  exact HEq.rfl

/-- The chosen extension on a good model has the required action under the generic
comparison after scalar extension. -/
theorem transported_action
    (h : v ≫ u = l ≫ i) (e : 𝒥.J.toOver ≅ (genericFibre O).obj J.over)
    (θ : 𝒜.sch ≅ J.over) (hθ : (genericFibre O).map θ.hom = 𝒜.generic.hom ≫ e.hom)
    (φ : 𝒥.J.baseChange L ⟶ 𝒥.J.baseChange L)
    (N : (goodModelBaseChange 𝒥 𝒜 hO').sch ⟶ (goodModelBaseChange 𝒥 𝒜 hO').sch)
    (hN : (goodModelBaseChange 𝒥 𝒜 hO').IsExtension (goodModelBaseChange 𝒥 𝒜 hO') φ N) :
    onFibre h (transport u θ N) =
      (extendIso L e).inv ≫ AbelianVariety.Hom.toOverHom φ ≫ (extendIso L e).hom := by
  exact transport_of_heq h (Y := 𝒥.J.toOver) 𝒜.generic e θ hθ
    (C := (goodModelBaseChange 𝒥 𝒜 hO').sch) rfl (Z := (ofTC (𝒥.J.baseChange L)).sch) rfl
    (genericFibre O') rfl (goodModelBaseChange 𝒥 𝒜 hO').generic
    (extended_generic 𝒥 𝒜 hO' h) (ofTCHom φ) N hN.2
    (AbelianVariety.Hom.toOverHom φ) HEq.rfl N HEq.rfl (extendIso L e) rfl

end Models

variable {K : Type} [Field K] {O : ValuationSubring K} {X : SmoothProjCurve K}

-- The Picard action lives over `Sp κ` and the good model over `Spec (.of κ)`.
-- Identify the bases and the two group schemes before cancelling the comparison.
private theorem special_eq {S U V : Scheme.{0}} {p : U ⟶ S} {q : V ⟶ U} {j : V ⟶ S}
    (h : q ≫ p = j) {D : Over S} {m n : End ((Over.pullback p).obj D)} (hm : m = n)
    {W : Scheme.{0}} {A' B' : Over W} {e' : A' ≅ B'} {b : A' ⟶ A'} {a' : B' ⟶ B'}
    (hc : b ≫ e'.hom = e'.hom ≫ a')
    {B : Over V} {e : (Over.pullback j).obj D ≅ B} {f a : B ⟶ B}
    (hf : f = e.inv ≫ onFibre h m ≫ e.hom) (hW : W = V)
    (hA : HEq A' ((Over.pullback j).obj D)) (hB : HEq B' B)
    (he : HEq e' e) (hb : HEq b (onFibre h n)) (ha : HEq a' a) : f = a := by
  subst W
  obtain rfl := eq_of_heq hA
  obtain rfl := eq_of_heq hB
  obtain rfl := eq_of_heq he
  obtain rfl := eq_of_heq hb
  obtain rfl := eq_of_heq ha
  rw [hf, hm, hc, Iso.inv_hom_id_assoc]

/-- Compatible comparisons of the good models and the closed-fibre representatives.
The only geometric input needed here is that the relative Picard group is an
abelian scheme. -/
theorem exists_comparisons [IsDiscreteValuationRing O] (𝒳 : X.NormalModel O)
    (𝒥X : X.AbelJacobiSystem)
    {s : SFT.base _ ⟶ 𝒳.toSFT} {𝒥 : AGp (Spec (.of O))}
    {P : RelPic.Lines 𝒳.toSFT (RelPic.over 𝒥.alg)} (r : RelPic.RepresentsZero 𝒳.toSFT s 𝒥 P)
    [Smooth 𝒥.alg.π] [IsProper 𝒥.alg.π] [GeometricallyConnected 𝒥.alg.π]
    (𝒜 : (ofTC 𝒥X.J).GoodModel O)
    {x : PicCore.star (ResidueField O) ⟶ RelPic.specialFibre 𝒳.toSFT}
    {P₀ : PicCore.Lines (RelPic.specialFibre 𝒳.toSFT)
      (PicCore.over (𝒥.baseChange (Spec.map (CommRingCat.ofHom (residue O)))).alg)}
    (r₀ : PicCore.RepresentsZero (RelPic.specialFibre 𝒳.toSFT) x
      (𝒥.baseChange (Spec.map (CommRingCat.ofHom (residue O)))) P₀) :
    ∃ (θ : 𝒜.sch ≅ 𝒥.over)
      (e : (Over.pullback (Spec.map (CommRingCat.ofHom (residue O)))).obj 𝒥.over ≅
        (𝒥.baseChange (Spec.map (CommRingCat.ofHom (residue O)))).over),
      IsMonHom θ.hom ∧ IsMonHom e.hom ∧
      ∀ (L : Type) [Field L] [Algebra K L] [FiniteDimensional K L] (O' : ValuationSubring L)
        (hO' : O'.comap (algebraMap K L) = O) [IsDiscreteValuationRing O']
        (ρ' : O' →+* ResidueField O)
        (hρ' : ρ'.comp (comapRingHom (algebraMap K L) hO') = residue O)
        (h7 : IsIntegral (pullback 𝒳.sch.hom
            (Spec.map (CommRingCat.ofHom (FundamentalInequality.toMap hO')))) ∧
          OAI.NumericalDimensionOne.StalkwiseNormal (pullback 𝒳.sch.hom
            (Spec.map (CommRingCat.ofHom (FundamentalInequality.toMap hO')))))
        (y : X.Point L) (τL : Aut (X.baseChange L)) (T : Aut (𝒳.baseChange hO' h7).sch),
        (genericFibre O').map T.hom ≫ (𝒳.baseChange hO' h7).generic.hom =
          (𝒳.baseChange hO' h7).generic.hom ≫ τL.hom →
        ∀ (α : RelPic.specialFibre 𝒳.toSFT ⟶ RelPic.specialFibre 𝒳.toSFT) [IsIso α],
          α.hom ≫ 𝒳.specialFibreToBaseChange hO' ρ' hρ' =
            𝒳.specialFibreToBaseChange hO' ρ' hρ' ≫ T.inv.left →
        ∀ a : 𝒥.baseChange (Spec.map (CommRingCat.ofHom (residue O))) ⟶
            𝒥.baseChange (Spec.map (CommRingCat.ofHom (residue O))),
          PicCore.specializeLine _ (PicCore.toOver a.alg) P₀ =
            PicCore.normalize x (PicCore.restrictLine α P₀) →
          specialEnd 𝒥X 𝒜 θ e hO' ρ' hρ' (AbelianVariety.End.toHom (𝒥X.autAction L y τL)) =
            a.asOver := by
  let i := Spec.map (CommRingCat.ofHom (algebraMap O K))
  let c := genericCart 𝒳
  let z : PicCore.star K ⟶ X.toSFT := (SFT.Cart.base i).liftMap c s
  have hz : z.hom ≫ c.hom = i ≫ s.hom := SFT.Cart.liftMap_hom _ _ _
  obtain ⟨g, hg, hgen⟩ := exists_generic 𝒥X z r c hz
  obtain ⟨θ, hθ, hθg⟩ := exists_model_iso 𝒥X 𝒜 g
  let ρ := Spec.map (CommRingCat.ofHom (residue O))
  let d := 𝒳.toSFT.cart ρ
  have hz₀ : (closedPointOf 𝒳 s).hom ≫ d.hom = ρ ≫ s.hom := pullback.lift_fst ..
  obtain ⟨e, he, hclosed⟩ := exists_iso_closed r d hz₀ r₀
  refine ⟨θ, e, hθ, he, ?_⟩
  intro L _ _ _ O' hO' _ ρ' hρ' h7 y τ T hT α _ hα a ha
  let u := Spec.map (CommRingCat.ofHom (comapRingHom (algebraMap K L) hO'))
  let q := Spec.map (CommRingCat.ofHom (algebraMap O' L))
  let l := Sp.map (algebraMap K L)
  have h : q ≫ u = l ≫ i := spec_map_comp_comapRingHom (algebraMap K L) hO'
  have h₀ := comp_residue hO' ρ' hρ'
  obtain ⟨n, hn, hn₀⟩ := model_action 𝒳 hO' r ρ' hρ' h7 h h₀ z hz τ T hT α hα
  let φ := AbelianVariety.End.toHom (𝒥X.autAction L y τ)
  obtain ⟨N, hN, hsp⟩ := exists_specialization 𝒥X 𝒜 hO' ρ' hρ' h₀ θ e
    (AbelianVariety.End.toHom (𝒥X.autAction L y τ))
  -- Keep the base map explicit here so that the equality matches the one in `hsp`.
  have hmodel :
      transport (Spec.map (CommRingCat.ofHom (comapRingHom (algebraMap K L) hO'))) θ N = n :=
    onFibre_injective (J := 𝒥) hO' h ((transported_action 𝒥X 𝒜 hO' h g θ hθg φ N hN).trans
      (hgen L y τ _ hn).symm)
  have hc := hclosed α _ a.asOver hn₀ ha
  refine special_eq (B := (𝒥.baseChange (Spec.map (CommRingCat.ofHom (residue O)))).over)
    (e := e) h₀ hmodel hc ?_ rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl
  exact hsp

end SectionConjecture.PicardComparison
