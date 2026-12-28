import SectionConjecture.LogBound.AbelianPanel.OpenSection
import SectionConjecture.LogBound.TorusCharts.PairedPullback
import SectionConjecture.LogBound.TorusExpansion.TranslatedLog

/-!
# Evaluating the descended section at the physical common point

The pulled-back scalar chart uses the translated section itself.
A mark over its lifted evaluation therefore reads the full vector
extension point, before projection to the abelian quotient.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TorusCharts.ScalarOpen

open SAV AV AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open Vertical Division MvPolynomial PeriodBounds MarkedSystems

variable {k : Type} [Field k] {G : AbVar k} {n : ℕ} {W : Universal G n}
    (U : ScalarOpen W.family) {O : OriginChart G} {T : W.family.B k} {a : U.At T}
    {S : W.family.Normalized O} (P : (U.atCentre a).Pullback S)

set_option maxHeartbeats 400000 in
theorem pull_openSection :
    W.family.map P.ψ U.openSection =
      W.family.map (IsScalarTower.toAlgHom k O.R (Localization.Away P.d)) (translate S T) := by
  have ho : U.openSection = (U.atCentre a).fullPoint := by
    rw [ScalarChart.fullPoint, map_add, W.family.comp, W.family.vector] <;> rfl
  rw [ho]
  exact (U.atCentre a).fullPoint_pullback P

variable (x : O.R →ₐ[k] k) (hx : IsUnit (x P.d))

/-- The point of the original open underlying the common lift. -/
def commonEval : Localization.Away U.h →ₐ[k] k :=
  (Fractions.lift P.d x hx).comp P.ψ

theorem commonEval_openSection :
    W.family.map (U.commonEval P x hx) U.openSection = T + W.family.map x S.val := by
  have ho : U.openSection = (U.atCentre a).fullPoint := by
    rw [ScalarChart.fullPoint, map_add, W.family.comp, W.family.vector] <;> rfl
  rw [ho]
  change W.family.map ((Fractions.lift P.d x hx).comp P.ψ) (U.atCentre a).fullPoint = _
  rw [← W.family.comp, (U.atCentre a).fullPoint_pullback P, W.family.comp,
    Fractions.lift_comp, translate_at]
  exact congrArg (· + W.family.map x S.val) (W.family.identity T)

variable {H : Hall} {Y : AGp (Sp H.E)} {u : Sp k ⟶ Sp H.E}
    (b : AGp.Cart u W.E.total Y) {s : (Sp k).pt ℂ} (e : u.pt s = AbelianPanel.base H)
    (f : H.A →+* Localization.Away U.h)
    (h : (Sp.pt (algebraMap H.E H.A)).map f = u.pt (Vertical.base k (Localization.Away U.h)))
    (Z : Y.pt (Sp.pt (algebraMap H.E H.A)))
    (hz : Y.map f h Z = b.pt rfl U.openSection)

include h in
/-- A marked common evaluation forces the comparison of the two
ground points, even when the ambient embedding varies with the draw. -/
theorem commonEval_ground (φ : k →+* ℂ) (hφ : (Vertical.base k k).map φ = s)
    (t : H.Mark) (ht : H.eval t = (φ.comp (U.commonEval P x hx).toRingHom).comp f) :
    u.pt s = AbelianPanel.base H := by
  have eq := AbelianPanel.map_eval t
  rw [ht, ← Scheme.pt.map_map, h, ← Scheme.pt.pt_map,
    ← Scheme.pt.map_map, base_map, hφ] at eq
  exact eq

include h e in
/-- The ground-point comparison of the descended model makes the
common evaluation a genuine point of the Hall. -/
theorem commonEval_exists_mark (φ : k →+* ℂ) (hφ : (Vertical.base k k).map φ = s) :
    ∃ t : H.Mark, H.eval t = (φ.comp (U.commonEval P x hx).toRingHom).comp f := by
  let χ := (φ.comp (U.commonEval P x hx).toRingHom).comp f
  have hχ : (Sp.pt (algebraMap H.E H.A)).map χ = AbelianPanel.base H := by
    unfold χ
    rw [← Scheme.pt.map_map, h, ← Scheme.pt.pt_map,
      ← Scheme.pt.map_map, base_map, hφ, e]
  have hc : χ.comp (algebraMap H.E H.A) = algebraMap H.E ℂ := by
    rw [Sp.pt_map, AbelianPanel.base] at hχ
    simpa only [Sp.toRingHom_pt] using congrArg Scheme.pt.toRingHom hχ
  obtain ⟨t, ht⟩ := H.surjective
    (⟨χ, fun d => DFunLike.congr_fun hc d⟩ : H.Pt)
  exact ⟨t, congrArg (fun q : H.Pt => q.toRingHom) ht⟩

include hz in
set_option maxHeartbeats 400000 in
/-- Apply with the ordinary intermediate division as x. -/
theorem openSection_common (φ : k →+* ℂ) (hφ : (Vertical.base k k).map φ = s)
    (t : H.Mark) (ht : H.eval t = (φ.comp (U.commonEval P x hx).toRingHom).comp f) :
    AbelianPanel.atMark Y Z t =
      b.pt e (W.E.total.map φ hφ (T + W.family.map x S.val)) := by
  rw [← U.commonEval_openSection P x hx]
  change _ = b.pt e (W.E.total.map φ hφ (W.E.total.map (U.commonEval P x hx).toRingHom
    (base_map (U.commonEval P x hx)) U.openSection))
  erw [AGp.map_map, AGp.Cart.pt_map b rfl e _ _ (by
    rw [← h, Scheme.pt.map_map, ← ht, AbelianPanel.map_eval]), ← hz, AGp.map_map]
  exact DFunLike.congr_fun (AGp.map_congr (G := Y) (h := AbelianPanel.map_eval t) ht) Z

/-- Passing through a lift of the finite spread does not change the
evaluation on the original open. -/
theorem commonEval_mark {A : Type} [CommRing A] [Algebra (Localization.Away U.h) A]
    (q : Sol (U.commonEval P x hx).toRingHom A) (φ : k →+* ℂ)
    (t : H.Mark)
    (ht : H.eval t = φ.comp (q.toRingHom.comp ((algebraMap (Localization.Away U.h) A).comp f))) :
    H.eval t = (φ.comp (U.commonEval P x hx).toRingHom).comp f := by
  rw [ht]
  apply RingHom.ext
  intro y
  exact congrArg φ (q.commutes (f y))

/-- Specialize the same identity to a lift on the entire translated
cover, before selecting a connected component. -/
theorem commonEval_cover {A : Type} [CommRing A] [iA : Algebra (Localization.Away (U.atCentre a).h) A]
    (q : Sol (Fractions.lift P.d x hx).toRingHom (P.Cover A)) (φ : k →+* ℂ)
    (t : H.Mark)
    (ht : H.eval t = φ.comp (q.toRingHom.comp ((P.fromSpread A).comp
      ((algebraMap (Localization.Away (U.atCentre a).h) A).comp f)))) :
    H.eval t = (φ.comp (U.commonEval P x hx).toRingHom).comp f := by
  letI : Algebra (Localization.Away U.h) A := iA
  exact U.commonEval_mark P x hx f (P.fibreAt A (Fractions.lift P.d x hx).toRingHom q) φ t ht

end SectionConjecture.LogBound.TorusCharts.ScalarOpen
