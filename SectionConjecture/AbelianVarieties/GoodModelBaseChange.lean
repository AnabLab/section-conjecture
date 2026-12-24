import SectionConjecture.AbelianVarieties.GoodReduction

/-!
# Base change of a good model of a curve (#1031, item 1)

Lemma 4.1 starts from `X.HasGoodReduction (placeSubring p σ)` for a curve `X` over a number
field `K`, while step D3 (#869) takes a good model over `𝒪_{ℂ_p}`. This file passes from one to
the other.

Let `φ : k →+* Ω` be a map of fields, `O` a valuation subring of `k` and `W` a valuation subring
of `Ω` with `W.comap φ = O`.

* `SmoothProjCurve.GoodModel.comapRingHom φ hW : O →+* W` is the map induced by `φ`.
* `SmoothProjCurve.GoodModel.baseChange 𝒳 φ hW Y e`: for a good model `𝒳` of `X` over `O` and a
  curve `Y` over `Ω` with `e : X_Ω ≅ Y`, the base change `𝒳 ×_O W` is a good model of `Y`.
  Properness, smoothness and geometric connectedness are stable under base change, and the
  generic fibre of `𝒳 ×_O W` is `(𝒳 ×_O k) ×_k Ω ≅ X_Ω` by pasting pullbacks.
* `SmoothProjCurve.GoodModel.toPadicComplexInt`: the case of `σ : K →+* ℂ_p` and
  `W = 𝒪_{ℂ_p}`, over `O = placeSubring p σ`.

The curve `Y` and the isomorphism `e` are arguments, so that no particular construction of the
base-changed curve is fixed here. With `letI := σ.toAlgebra`, the curve
`X.baseChangeCurve ℂ_[p]` and `e := Iso.refl _` can be used.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace SectionConjecture.SmoothProjCurve.GoodModel

variable {k Ω : Type} [Field k] [Field Ω] {X : SmoothProjCurve k} {O : ValuationSubring k}

/-- The ring map `O → W` given by `φ : k →+* Ω`, for a valuation subring `W` of `Ω` lying over
`O` along `φ`. -/
def comapRingHom (φ : k →+* Ω) {W : ValuationSubring Ω} (hW : W.comap φ = O) : O →+* W :=
  (φ.comp O.subtype).codRestrict W.toSubring fun x => by
    have hx : (x : k) ∈ W.comap φ := hW ▸ x.2
    exact hx

/-- The square of rings `O → W → Ω`, `O → k → Ω` commutes. -/
theorem algebraMap_comp_comapRingHom (φ : k →+* Ω) {W : ValuationSubring Ω}
    (hW : W.comap φ = O) :
    (algebraMap W Ω).comp (comapRingHom φ hW) = φ.comp (algebraMap O k) :=
  RingHom.ext fun _ => rfl

/-- The square `Spec Ω → Spec W → Spec O`, `Spec Ω → Spec k → Spec O` of schemes commutes. -/
theorem spec_map_comp_comapRingHom (φ : k →+* Ω) {W : ValuationSubring Ω}
    (hW : W.comap φ = O) :
    Spec.map (CommRingCat.ofHom (algebraMap W Ω)) ≫
        Spec.map (CommRingCat.ofHom (comapRingHom φ hW)) =
      Spec.map (CommRingCat.ofHom φ) ≫ Spec.map (CommRingCat.ofHom (algebraMap O k)) := by
  rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp,
    algebraMap_comp_comapRingHom]

/-- Pullbacks along equal morphisms agree, whatever the instances providing them. -/
theorem pullback_obj_congr {C : Type*} [Category C] {A B : C} {f g : A ⟶ B}
    [HasPullbacksAlong f] [HasPullbacksAlong g] (h : f = g) (V : Over B) :
    (Over.pullback f).obj V = (Over.pullback g).obj V := by
  subst h
  rfl

/-- The generic fibre of the base change `𝒳 ×_O W` is the base change to `Ω` of the generic
fibre of `𝒳`: pasting of pullbacks. -/
def genericFibreBaseChangeIso (φ : k →+* Ω) {W : ValuationSubring Ω} (hW : W.comap φ = O)
    (V : Over (Spec (.of O))) :
    (genericFibre W).obj
        ((Over.pullback (Spec.map (CommRingCat.ofHom (comapRingHom φ hW)))).obj V) ≅
      (Over.pullback (Spec.map (CommRingCat.ofHom φ))).obj ((genericFibre O).obj V) :=
  ((Over.pullbackComp _ _).app V).symm ≪≫
    eqToIso (pullback_obj_congr (spec_map_comp_comapRingHom φ hW) V) ≪≫
      (Over.pullbackComp _ _).app V

/-- **Base change of a good model** along `O → W`, for a valuation subring `W` of `Ω` over `O`.
The model is `𝒳 ×_O W`; its generic fibre is identified with `Y` through the pasting of
pullbacks, the generic fibre of `𝒳` and the isomorphism `e : X_Ω ≅ Y`. -/
def baseChange (𝒳 : X.GoodModel O) (φ : k →+* Ω) {W : ValuationSubring Ω}
    (hW : W.comap φ = O) (Y : SmoothProjCurve Ω)
    (e : (Over.pullback (Spec.map (CommRingCat.ofHom φ))).obj X.toOver ≅ Y.toOver) :
    Y.GoodModel W where
  sch := (Over.pullback (Spec.map (CommRingCat.ofHom (comapRingHom φ hW)))).obj 𝒳.sch
  proper := inferInstanceAs
    (IsProper (pullback.snd 𝒳.sch.hom (Spec.map (CommRingCat.ofHom (comapRingHom φ hW)))))
  smooth := inferInstanceAs
    (Smooth (pullback.snd 𝒳.sch.hom (Spec.map (CommRingCat.ofHom (comapRingHom φ hW)))))
  geometricallyConnected := inferInstanceAs
    (GeometricallyConnected
      (pullback.snd 𝒳.sch.hom (Spec.map (CommRingCat.ofHom (comapRingHom φ hW)))))
  generic := genericFibreBaseChangeIso φ hW 𝒳.sch ≪≫
    (Over.pullback (Spec.map (CommRingCat.ofHom φ))).mapIso 𝒳.generic ≪≫ e

/-- The scheme of `𝒳.baseChange φ hW Y e` is `𝒳 ×_O W`. -/
theorem baseChange_sch (𝒳 : X.GoodModel O) (φ : k →+* Ω) {W : ValuationSubring Ω}
    (hW : W.comap φ = O) (Y : SmoothProjCurve Ω)
    (e : (Over.pullback (Spec.map (CommRingCat.ofHom φ))).obj X.toOver ≅ Y.toOver) :
    (𝒳.baseChange φ hW Y e).sch =
      (Over.pullback (Spec.map (CommRingCat.ofHom (comapRingHom φ hW)))).obj 𝒳.sch :=
  rfl

/-- **The good model over `𝒪_{ℂ_p}`** obtained from a good model at the place of
`σ : K →+* ℂ_p`, by base change along `placeSubring p σ → 𝒪_{ℂ_p}`. -/
def toPadicComplexInt {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {σ : K →+* ℂ_[p]}
    {X : SmoothProjCurve K} (𝒳 : X.GoodModel (placeSubring p σ)) (Y : SmoothProjCurve ℂ_[p])
    (e : (Over.pullback (Spec.map (CommRingCat.ofHom σ))).obj X.toOver ≅ Y.toOver) :
    Y.GoodModel (PadicComplexInt p) :=
  𝒳.baseChange σ rfl Y e

end SectionConjecture.SmoothProjCurve.GoodModel

namespace SectionConjecture.SmoothProjCurve.HasGoodReduction

variable {k Ω : Type} [Field k] [Field Ω] {X : SmoothProjCurve k} {O : ValuationSubring k}

/-- Good reduction is preserved by base change to a valuation subring `W` of `Ω` over `O`. -/
theorem baseChange (h : X.HasGoodReduction O) (φ : k →+* Ω) {W : ValuationSubring Ω}
    (hW : W.comap φ = O) (Y : SmoothProjCurve Ω)
    (e : (Over.pullback (Spec.map (CommRingCat.ofHom φ))).obj X.toOver ≅ Y.toOver) :
    Y.HasGoodReduction W :=
  ⟨h.some.baseChange φ hW Y e⟩

end SectionConjecture.SmoothProjCurve.HasGoodReduction
