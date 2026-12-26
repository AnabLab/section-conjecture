import OAI.NumberTheory.Transcendence.Geo.An.Etale
import OAI.NumberTheory.Transcendence.Geo.An.Polynomial
import SectionConjecture.LogBound.MarkedLimits.HorizontalPeriods
import SectionConjecture.LogBound.TorusExpansion.TranslatedLog
import SectionConjecture.LogBound.TorusExpansion.TaylorRows

/-!
# Logarithm at the ordinary scalar endpoint

Trperiod 946–969. Invert the scalar coordinates at the point obtained
from the marked section. Prescribe the value of the logarithm there,
then take all total jets of that branch in the scalar coordinates.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusCharts

noncomputable section

open SAV AlgebraicGeometry OAI.NumberTheory.Transcendence
open Filter Topology Analytic AV Vertical Division TorusExpansion

attribute [local instance] AGp.ExpTheory.assembled

variable {k : Type} [Field k] [Algebra k ℂ]

open MvPolynomial in
/-- The inverse branch goes through the specified point. All its values
near the centre are taken over the fixed embedding of the ground field. -/
theorem scalar_inverse {E : Type} [CommRing E] [Algebra k E] {h : ℕ}
    (y : Fin h → E) (χ : E →ₐ[k] ℂ)
    (het : (eval₂Hom (algebraMap k E) y).Etale) :
    ∃ b : (Fin h → ℂ) → E →ₐ[k] ℂ,
      b (χ ∘ y) = χ ∧ HolAt (fun z => Sp.pt (b z).toRingHom) (χ ∘ y) ∧
        ∀ᶠ z in 𝓝 (χ ∘ y), ∀ i, b z (y i) = z i := by
  classical
  let f := eval₂Hom (algebraMap k E) y
  let u (z : Fin h → ℂ) := eval₂Hom (algebraMap k ℂ) z
  let x := χ ∘ y
  have : Etale (Sp.map f) := HasRingHomProperty.Spec_iff.mpr het
  have hχ : χ.toRingHom.comp f = u x := by
    ext i <;> simp [f, u, x]
  have hp : (Sp.map f).pt (Sp.pt χ.toRingHom) = Sp.pt (u x) := by
    rw [Sp.map_pt, Sp.toRingHom_pt, hχ]
  obtain ⟨s, hs, hl, hr⟩ := ((Sp.map f).holIsoAt_pt (Sp.pt χ.toRingHom)).exists_inverse
  have hs₀ : s ((Sp.map f).pt (Sp.pt χ.toRingHom)) = Sp.pt χ.toRingHom := hl.self_of_nhds
  rw [hp] at hs hs₀ hr
  have hu : HolAt (fun z => Sp.pt (u z)) x :=
    regAt_pt_mvEval₂Hom (t := x) (f := fun _ => algebraMap k ℂ) (v := id)
      regAt_const regAt_id
  let a (z : Fin h → ℂ) := (s (Sp.pt (u z))).toRingHom
  have ha : ∀ᶠ z in 𝓝 x, (a z).comp f = u z := by
    filter_upwards [hu.continuousAt.tendsto.eventually hr] with z hz
    have he := congrArg (fun p : (Sp (MvPolynomial (Fin h) k)).pt ℂ => p.toRingHom) hz
    simpa only [Function.comp_apply, id_eq, Sp.map_pt, Sp.toRingHom_pt, a] using he
  let b (z : Fin h → ℂ) : E →ₐ[k] ℂ :=
    if hz : (a z).comp f = u z then
      { a z with
        commutes' := fun r => by simpa [f, u] using RingHom.congr_fun hz (C r) }
    else χ
  have hb : ∀ᶠ z in 𝓝 x, (b z).toRingHom = a z := by
    filter_upwards [ha] with z hz
    simp only [b, dite_eq_left hz]
  refine ⟨b, ?_, ?_, ?_⟩
  · apply AlgHom.coe_ringHom_injective
    change (b x).toRingHom = χ.toRingHom
    rw [hb.self_of_nhds]
    dsimp only [a]
    rw [hs₀, Sp.toRingHom_pt]
  · refine (hs.comp (f := fun z => Sp.pt (u z)) hu).congr ?_
    filter_upwards [hb] with z hz
    rw [Function.comp_apply, hz]
    exact (Sp.pt_toRingHom _).symm
  · filter_upwards [ha, hb] with z hz he i
    have h : (b z).toRingHom.comp f = u z := by rw [he, hz]
    simpa [f, u] using RingHom.congr_fun h (X i)

variable {G : AbVar k} {g n : ℕ} (W : Universal G g) {O : OriginChart G}
    {s : W.family.Normalized O} {T : W.family.B k}
    {U : ScalarChart (V := W.family) T (Fin n)}

set_option maxHeartbeats 400000 in
/-- The common branch for the tape. The coordinate identification is the
one from the arity of the native scalar chart. At the ordinary point take
the logarithm of the translated section, with its full constant intact. -/
theorem common_germ (M : U.Pullback s) (e : 2 * g = n)
    (het : (MvPolynomial.eval₂Hom (algebraMap k (Localization.Away U.h))
      (fun i => (U.y i).val)).Etale)
    (q : O.R →ₐ[k] k) (hq : IsUnit (q M.d))
    (D : Module.Basis (Fin (2 * g)) k W.E.total.ratLie)
    (w : W.E.total.Lie (base k ℂ))
    (hw : W.E.total.exp (base k ℂ) w =
      W.family.map (Algebra.ofId k ℂ) (T + W.family.map q s.val)) :
    let x := fun i => algebraMap k ℂ (M.values.atPoint q hq (finCongr e i))
    let H := AGp.extendBasis (base k ℂ) D
    ∃ (b : (Fin (2 * g) → ℂ) → Localization.Away U.h →ₐ[k] ℂ)
      (L : (Fin (2 * g) → ℂ) → Fin (2 * g) → ℂ)
      (common : Fin (2 * g) → MvPowerSeries (Fin (2 * g)) ℂ),
      b x = (Algebra.ofId k ℂ).comp ((Fractions.lift M.d q hq).comp M.ψ) ∧
      HolAt (fun z => Sp.pt (b z).toRingHom) x ∧
      AnalyticAt ℂ L x ∧ L x = H.equivFun w ∧
      (∀ j, TaylorAt (fun z => L z j) x (common j)) ∧
      (∀ j, MvPowerSeries.constantCoeff (common j) = H.equivFun w j) ∧
      ∀ᶠ z in 𝓝 x, (∀ i, b z (U.y (finCongr e i)).val = z i) ∧
        W.E.total.exp (base k ℂ) (H.equivFun.symm (L z)) = W.family.map (b z) U.fullPoint := by
  subst n
  intro x H
  let χ := (Algebra.ofId k ℂ).comp ((Fractions.lift M.d q hq).comp M.ψ)
  obtain ⟨b, hb₀, hb, hcoord⟩ := scalar_inverse (fun i => (U.y i).val) χ het
  change b x = χ at hb₀
  change HolAt (fun z => Sp.pt (b z).toRingHom) x at hb
  let Y : (Fin (2 * g) → ℂ) → W.E.total.pt (base k ℂ) :=
    fun z => W.family.map (b z) U.fullPoint
  have hY : HolAt Y x := by
    let P : W.E.total.pt (base k (Localization.Away U.h)) := U.fullPoint
    apply AGp.regAt_pt_iff.mpr
    change HolAt (fun z => P.val.map (b z).toRingHom) x
    exact (P.val.hom.regAt_pt _).fun_comp (f := fun z => Sp.pt (b z).toRingHom) hb
  have hq' : W.family.map ((Fractions.lift M.d q hq).comp M.ψ) U.fullPoint =
      T + W.family.map q s.val := by
    rw [← W.family.comp, U.fullPoint_pullback, W.family.comp,
      Fractions.lift_comp, translate_at]
    exact congrArg (· + W.family.map q s.val) (W.family.identity T)
  have he : W.E.total.exp (base k ℂ) w = Y x := by
    dsimp only [Y]
    rw [hb₀]
    dsimp only [χ]
    rw [← W.family.comp, hq', hw]
  obtain ⟨L, hL, hL₀, hExp⟩ := MarkedLimits.SharedBox.log_on_chart W D Y x hY w he
  have hLj (j : Fin (2 * g)) : AnalyticAt ℂ (fun z => L z j) x :=
    analyticAt_pi_iff.mp hL j
  choose common ht using fun j => TaylorAt.of_analyticAt (hLj j)
  refine ⟨b, L, common, hb₀, hb, hL, hL₀, ht, fun j =>
    (ht j).constant.trans (congrFun hL₀ j), ?_⟩
  exact hcoord.and hExp

end
end SectionConjecture.LogBound.TorusCharts
