import SectionConjecture.Standard.PicardComparison.Models

/-!
# Endomorphisms over a finite extension of the valuation ring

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

variable {K : Type} [Field K] {O : ValuationSubring K} {X : SmoothProjCurve K}
  (𝒳 : X.NormalModel O) (𝒥 : X.AbelJacobiSystem) (𝒜 : (ofTC 𝒥.J).GoodModel O)
  {J : AGp (Spec (.of O))} {L : Type} [Field L] [Algebra K L] {O' : ValuationSubring L}
  (hO' : O'.comap (algebraMap K L) = O)

local notation "i" => Spec.map (CommRingCat.ofHom (algebraMap O K))
local notation "u" => Spec.map (CommRingCat.ofHom (comapRingHom (algebraMap K L) hO'))
local notation "v" => Spec.map (CommRingCat.ofHom (algebraMap O' L))
local notation "l" => Sp.map (algebraMap K L)
local notation "ρ" => Spec.map (CommRingCat.ofHom (residue O))

private theorem inv_comm {U V : Scheme.{0}} (q : V ⟶ U) {A : Over U} {B : Over V}
    (d : (Over.pullback q).obj A ≅ B) (T : A ≅ A) (τ : B ≅ B)
    (h : (Over.pullback q).map T.hom ≫ d.hom = d.hom ≫ τ.hom) :
    τ.inv.left ≫ d.inv.left ≫ pullback.fst A.hom q =
      (d.inv.left ≫ pullback.fst A.hom q) ≫ T.inv.left := by
  have hh : τ.inv ≫ d.inv = d.inv ≫ (Over.pullback q).map T.inv := by
    rw [← cancel_epi d.hom, Iso.hom_inv_id_assoc,
      ← cancel_epi ((Over.pullback q).mapIso T).hom, Functor.mapIso_hom,
      ← Category.assoc, h, Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id,
      ← Functor.map_comp, T.hom_inv_id, CategoryTheory.Functor.map_id]
  rw [← Category.assoc, ← Over.comp_left, hh, Over.comp_left, Category.assoc, Category.assoc]
  exact congrArg (d.inv.left ≫ ·) (pullback.lift_fst ..)

variable (ρ' : O' →+* ResidueField O) (hρ' : ρ'.comp (comapRingHom (algebraMap K L) hO') = residue O)

local notation "w" => Spec.map (CommRingCat.ofHom ρ')

include hρ' in
theorem comp_residue : w ≫ u = ρ := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hρ']

/-- The generic fibre of the extended model, identified with the extended curve. -/
abbrev extendedCurve : (genericFibre O').obj ((Over.pullback u).obj 𝒳.sch) ≅ X.baseChange L :=
  square (spec_map_comp_comapRingHom (algebraMap K L) hO') 𝒳.sch ≪≫
    (Over.pullback l).mapIso 𝒳.generic

/-- The canonical section on the closed fibre. -/
abbrev closedPointOf (s : SFT.base _ ⟶ 𝒳.toSFT) :
    PicCore.star (ResidueField O) ⟶ RelPic.specialFibre 𝒳.toSFT :=
  JacobianExistence.sectionBaseChange s ρ

private theorem closed_transport {S U V : Scheme.{0}} {p : U ⟶ S} {q : V ⟶ U}
    {a : V ⟶ S} (h : q ≫ p = a) {A B : Over S} {D : Over V}
    (θ : A ≅ B) (e : (Over.pullback a).obj B ≅ D)
    {C : Over U} (hc : C = (Over.pullback p).obj A)
    (t : (Over.pullback q).obj C ≅ (Over.pullback a).obj A) (ht : HEq t (tower h A))
    (N : C ⟶ C) (M : (Over.pullback p).obj A ⟶ (Over.pullback p).obj A) (hM : HEq N M) :
    conjugateOnFibre (Over.pullback q) (Over.pullback a) θ e t N =
      e.inv ≫ onFibre h (transport p θ M) ≫ e.hom := by
  subst C
  obtain rfl := eq_of_heq ht
  obtain rfl := eq_of_heq hM
  rw [onFibre_transport]
  simp only [conjugateOnFibre, onFibre, Category.assoc]

private theorem closed_iso (h : w ≫ u = ρ) :
    HEq (goodModelBaseChangeFibreIso 𝒥 𝒜 hO' ρ' hρ') (tower h 𝒜.sch) := by
  rw [goodModelBaseChangeFibreIso, tower]
  exact HEq.rfl

private theorem closed_model (h : w ≫ u = ρ) (θ : 𝒜.sch ≅ J.over)
    (e : (Over.pullback ρ).obj J.over ≅ (J.baseChange ρ).over)
    (N : (goodModelBaseChange 𝒥 𝒜 hO').sch ⟶ (goodModelBaseChange 𝒥 𝒜 hO').sch) :
    conjugateOnFibre (Over.pullback w) (Over.pullback ρ) θ e
        (goodModelBaseChangeFibreIso 𝒥 𝒜 hO' ρ' hρ') N =
      e.inv ≫ onFibre h (transport u θ N) ≫ e.hom :=
  closed_transport h θ e (C := (goodModelBaseChange 𝒥 𝒜 hO').sch) rfl
    _ (closed_iso 𝒥 𝒜 hO' ρ' hρ' h) N N HEq.rfl

/-- Present specialization as the closed fibre of a transported extension. -/
theorem exists_specialization [IsDiscreteValuationRing O'] (h : w ≫ u = ρ)
    (θ : 𝒜.sch ≅ J.over) (e : (Over.pullback ρ).obj J.over ≅ (J.baseChange ρ).over)
    (φ : 𝒥.J.baseChange L ⟶ 𝒥.J.baseChange L) :
    ∃ N, (goodModelBaseChange 𝒥 𝒜 hO').IsExtension (goodModelBaseChange 𝒥 𝒜 hO') φ N ∧
      specialEnd 𝒥 𝒜 θ e hO' ρ' hρ' φ = e.inv ≫ onFibre h (transport u θ N) ≫ e.hom := by
  obtain ⟨N, hsp, hN⟩ := exists_specialEnd_extension 𝒥 𝒜 θ e hO' ρ' hρ' φ
  refine ⟨N, hN, hsp.trans ?_⟩
  rw [specialFibreOfMap.eq_def]
  exact closed_model 𝒥 𝒜 hO' ρ' hρ' h θ e N

section Both

variable {S U : Scheme.{0}} {iK : Sp K ⟶ S} {p : U ⟶ S} {q : Sp L ⟶ U}
  {κ : Type} [Field κ] {g : Sp κ ⟶ S} {j : Sp κ ⟶ U}
  {Z : SFT S} {t : SFT.base _ ⟶ Z} {D : AGp S} {Q : RelPic.Lines Z (RelPic.over D.alg)}
  {Y : SchFT κ} {A : Over S}

/-- The same endomorphism on the extended model classifies normalized pullback on
both fibres. -/
theorem on_both (rD : RelPic.RepresentsZero Z t D Q)
    (c : SFT.Cart iK X.toSFT Z) (c₀ : SFT.Cart g Y Z)
    (h : q ≫ p = l ≫ iK) (h₀ : j ≫ p = g)
    (x : PicCore.star K ⟶ X.toSFT) (hx : x.hom ≫ c.hom = iK ≫ t.hom)
    (y : PicCore.star κ ⟶ Y) (hy : y.hom ≫ c₀.hom = g ≫ t.hom)
    (τ : Aut (X.baseChange L)) (T : Aut ((Over.pullback p).obj A))
    {m : ((Over.pullback p).obj A).left ⟶ Z.X}
    (hm : IsPullback m ((Over.pullback p).obj A).hom Z.π p)
    (d : (Over.pullback q).obj ((Over.pullback p).obj A) ≅ X.baseChange L)
    (hd : d.inv.left ≫ pullback.fst ((Over.pullback p).obj A).hom q ≫ m =
      ((X.toSFT.cart l).comp c).hom)
    (G : Over U ⥤ Over (Spec (.of L))) (hG : G = Over.pullback q)
    (C : Over U) (hC : C = (Over.pullback p).obj A)
    (T' : Aut C) (hT' : HEq T T')
    (d' : G.obj C ≅ (X.baseChangeCurve L).toOver) (hd' : HEq d d')
    (hT : G.map T'.hom ≫ d'.hom = d'.hom ≫ τ.hom)
    (α : Y ⟶ Y) (b : Y.X ⟶ ((Over.pullback p).obj A).left)
    (hb : b ≫ m = c₀.hom) (hb' : b ≫ ((Over.pullback p).obj A).hom = Y.π ≫ j)
    (hα : α.hom ≫ b = b ≫ T.inv.left) :
    ∃ n : End ((Over.pullback p).obj D.over),
      (let F := fibreLine ((X.toSFT.cart l).comp c) D Q
       PicCore.specializeLine _ (onFibre h n) F =
         PicCore.normalize (pointOver L x) (PicCore.restrictLine (curveAut L τ).inv F)) ∧
      (let F := fibreLine c₀ D Q
       PicCore.specializeLine _ (onFibre h₀ n) F =
         PicCore.normalize y (PicCore.restrictLine α F)) := by
  subst G C
  obtain rfl := eq_of_heq hT'
  obtain rfl := eq_of_heq hd'
  let B := (Over.pullback p).obj A
  obtain ⟨n, hn⟩ := exists_onFibre p (Z := B) hm T.inv rD
  refine ⟨n, ?_, hn c₀ j h₀ b hb hb' α hα y hy⟩
  refine hn ((X.toSFT.cart l).comp c) q h
    (d.inv.left ≫ pullback.fst B.hom q) ((Category.assoc ..).trans hd) ?_ (curveAut L τ).inv
    (inv_comm q d T τ hT) (pointOver L x) (pointOver_comp L x _ hx)
  erw [Category.assoc, pullback.condition, ← Category.assoc]
  exact congrArg (· ≫ q) d.inv.w

end Both

end SectionConjecture.PicardComparison
