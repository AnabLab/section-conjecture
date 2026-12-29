import SectionConjecture.Standard.PicardComparison.Generic
import SectionConjecture.Standard.PicardComparison.Square
import SectionConjecture.Standard.CompactTypeAction
import SectionConjecture.AbelianVarieties.GoodReductionUnique

/-!
# Compatibility of the comparisons with good models

In step 5 of #2313, extend the generic comparison over the original DVR and
compute the generic fibre of the transported action over a larger DVR.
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

/-- The generic fibre of the curve, with the model's identification. -/
def genericCart : SFT.Cart i X.toSFT 𝒳.toSFT where
  hom := 𝒳.generic.inv.left ≫ pullback.fst 𝒳.sch.hom i
  pb := by
    let e := (Over.forget _).mapIso 𝒳.generic
    have he : IsPullback e.inv X.toOver.hom (pullback.snd 𝒳.sch.hom i) (𝟙 _) :=
      .of_horiz_isIso ⟨(Over.w 𝒳.generic.inv).trans (Category.comp_id _).symm⟩
    have pb := he.paste_horiz (IsPullback.of_hasPullback 𝒳.sch.hom i)
    rw [Category.id_comp] at pb
    exact pb

/-- Extend the fixed generic comparison over the valuation ring. -/
theorem exists_model_iso [IsDiscreteValuationRing O] [Smooth J.alg.π] [IsProper J.alg.π]
    [GeometricallyConnected J.alg.π] (e : 𝒥.J.toOver ≅ (genericFibre O).obj J.over)
    [IsMonHom e.hom] :
    ∃ θ : 𝒜.sch ≅ J.over, IsMonHom θ.hom ∧ (genericFibre O).map θ.hom = 𝒜.generic.hom ≫ e.hom := by
  let ℬ : (ofTC 𝒥.J).GoodModel O :=
    { sch := J.over
      proper := ‹IsProper J.alg.π›
      smooth := ‹Smooth J.alg.π›
      geometricallyConnected := ‹GeometricallyConnected J.alg.π›
      group := J.overGrp
      comm := J.overIsComm
      generic := e.symm
      isMonHom_generic := inferInstanceAs (IsMonHom e.inv) }
  exact 𝒜.exists_iso ℬ

private theorem compare_generic {S U V W : Scheme.{0}} {p : U ⟶ S} {q : V ⟶ U}
    {f : W ⟶ S} {a : V ⟶ W} (h : q ≫ p = a ≫ f) {A B : Over S} {Y : Over W}
    (b : (Over.pullback f).obj A ≅ Y) (e : Y ≅ (Over.pullback f).obj B) (θ : A ≅ B)
    (hθ : (Over.pullback f).map θ.hom = b.hom ≫ e.hom)
    (d : (Over.pullback q).obj ((Over.pullback p).obj A) ≅ (Over.pullback a).obj Y)
    (hd : d.hom = (square h A).hom ≫ (Over.pullback a).map b.hom ≫ 𝟙 _) :
    d.hom ≫ ((Over.pullback a).mapIso e ≪≫ tower rfl B).hom =
      (Over.pullback q).map ((Over.pullback p).map θ.hom) ≫ (tower h B).hom := by
  rw [hd, Category.comp_id, Category.assoc, Iso.trans_hom, Functor.mapIso_hom]
  exact square_comp h b e θ hθ

/-- Compute the generic fibre of an extension after transport along a comparison
of models. The identification on the extended model is given by the base-change square. -/
theorem generic_transport {S U V W : Scheme.{0}} {p : U ⟶ S} {q : V ⟶ U}
    {f : W ⟶ S} {a : V ⟶ W} (h : q ≫ p = a ≫ f) {A B : Over S} {Y : Over W}
    (b : (Over.pullback f).obj A ≅ Y) (e : Y ≅ (Over.pullback f).obj B) (θ : A ≅ B)
    (hθ : (Over.pullback f).map θ.hom = b.hom ≫ e.hom)
    (d : (Over.pullback q).obj ((Over.pullback p).obj A) ≅ (Over.pullback a).obj Y)
    (hd : d.hom = (square h A).hom ≫ (Over.pullback a).map b.hom ≫ 𝟙 _)
    (φ : End ((Over.pullback a).obj Y)) (N : End ((Over.pullback p).obj A))
    (hN : (Over.pullback q).map N ≫ d.hom = d.hom ≫ φ) :
    let e' := (Over.pullback a).mapIso e ≪≫ tower rfl B
    onFibre h (transport p θ N) = e'.inv ≫ φ ≫ e'.hom :=
  transport_extension h θ N d _ (compare_generic h b e θ hθ d hd) φ hN

private theorem cancel_onFibre {S U V : Scheme.{0}} {p : U ⟶ S} {q : V ⟶ U}
    {a : V ⟶ S} (h : q ≫ p = a) {A : Over S} (f g : End ((Over.pullback p).obj A))
    (hf : onFibre h f = onFibre h g) : (Over.pullback q).map f = (Over.pullback q).map g :=
  (cancel_mono (tower h A).hom).mp ((cancel_epi (tower h A).inv).mp hf)

/-- Equality on the generic fibre determines endomorphisms of the Picard model. -/
theorem onFibre_injective [Smooth J.alg.π] [IsProper J.alg.π] {a : Sp L ⟶ Spec (.of O)}
    (h : v ≫ u = a) : Function.Injective (onFibre h (A := J.over)) := by
  let B := (Over.pullback u).obj J.over
  have : Flat B.hom := inferInstanceAs (Flat (pullback.snd J.alg.π u))
  have : IsSeparated B.hom := inferInstanceAs (IsSeparated (pullback.snd J.alg.π u))
  intro n m he
  exact OAI.AlgebraicGeometry.AbelianScheme.HomExtension.generic_fiber_map_injective
    (K := L) B B (cancel_onFibre h n m he)

end SectionConjecture.PicardComparison
