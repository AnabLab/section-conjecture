import SectionConjecture.LogBound.PlaneAnchor.StripLocation
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.PeriodSystem
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Analytic coordinates on a plane chart

The coordinates of a motion in the punctured plane chart determine it. If they
are analytic at zero, so is every regular function along the motion: this holds
for polynomials in the coordinates, and passes through the two localizations
(inverting the equation `F`, then the time) because the denominators are units.
Continuity of the points near zero follows in the same way from
`PlaneChart.coords_continuous`. This is step C2.12 of the plan on issue #2721.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Transport MvPolynomial
open Filter Topology
open scoped KaehlerDifferential

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {ι τ : Type} {S : AffineChart E} {z : ι → S.A} {F : MvPolynomial (Option τ) S.A}
    (P : PlaneChart S z F)

/-- Analyticity on the original ring implies analyticity on its localization,
since each element has a fixed denominator that is nonzero at every point. -/
private lemma ChartAnalytic.analytic_of_away {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] (s : R) [IsLocalization.Away s A] (v : ℂ → A →+* ℂ) {x : ℂ}
    (h : ∀ r, AnalyticAt ℂ (fun t => v t (algebraMap R A r)) x) (a : A) :
    AnalyticAt ℂ (fun t => v t a) x := by
  obtain ⟨n, r, hr⟩ := IsLocalization.Away.surj s a
  have hn (t : ℂ) : v t (algebraMap R A s) ^ n ≠ 0 :=
    pow_ne_zero _ (((IsLocalization.Away.algebraMap_isUnit (S := A) s).map (v t)).ne_zero)
  have he (t : ℂ) : v t a = v t (algebraMap R A r) / v t (algebraMap R A s) ^ n := by
    rw [eq_div_iff (hn t), ← map_pow, ← map_mul, hr]
  simp only [he]
  exact (h r).div ((h s).pow n) (hn x)

/-- A motion in the punctured plane chart which is given near zero by
analytic coordinates is analytic on each ring element. The points vary
continuously on a common neighbourhood. -/
theorem PlaneChart.chart_analytic (u : ℂ → P.star.U.H.Pt)
    (b : ℂ → S.H.Pt) (G : ℂ → τ → ℂ) (w : ℂ → ℂ)
    (hb : ∀ a : S.A, AnalyticAt ℂ (fun t => b t a) 0)
    (hG : ∀ j, AnalyticAt ℂ (fun t => G t j) 0) (hw : AnalyticAt ℂ w 0)
    (hc : ∀ᶠ t in 𝓝 (0 : ℂ), ContinuousAt b t ∧ ContinuousAt G t ∧ ContinuousAt w t)
    (hu : ∀ᶠ t in 𝓝 (0 : ℂ),
      P.coords (u t) = eval₂Hom (b t).toRingHom (splice (G t) (w t))) :
    (∀ a : P.star.U.H.A, AnalyticAt ℂ (fun t => u t a) 0) ∧
      ∀ᶠ t in 𝓝 (0 : ℂ), ContinuousAt u t := by
  constructor
  · have hp (p : MvPolynomial (Option τ) S.A) :
        AnalyticAt ℂ (fun t => P.coords (u t) p) 0 := by
      refine AnalyticAt.congr (f := fun t =>
        eval₂Hom (b t).toRingHom (splice (G t) (w t)) p) ?_ ?_
      · induction p using MvPolynomial.induction_on with
        | C a =>
          simp only [coe_eval₂Hom, eval₂_C]
          exact hb a
        | add p q hp hq =>
          simp only [map_add]
          exact hp.add hq
        | mul_X p i hp =>
          simp only [map_mul, eval₂Hom_X']
          refine hp.mul ?_
          cases i with
          | none => exact hw
          | some j => exact hG j
      · filter_upwards [hu] with t ht
        rw [ht]
    let := P.star.loc.ψ.toAlgebra
    have := P.star.inlet.away
    refine ChartAnalytic.analytic_of_away (P.p (X none)) (fun t => (u t).toRingHom) ?_
    let := P.p.toRingHom.toAlgebra
    have := P.away
    exact ChartAnalytic.analytic_of_away F (fun t => (P.star.loc.pt (u t)).toRingHom) hp
  · obtain ⟨V, hV, hVo, h0⟩ := eventually_nhds_iff.mp (hc.and hu)
    have hcont : Continuous fun t : V => u t := by
      refine P.coords_continuous _ fun p => ?_
      have hbV : Continuous fun t : V => b t := continuous_iff_continuousAt.mpr fun t =>
        (hV t t.2).1.1.comp continuous_subtype_val.continuousAt
      have hGV : Continuous fun t : V => G t := continuous_iff_continuousAt.mpr fun t =>
        (hV t t.2).1.2.1.comp continuous_subtype_val.continuousAt
      have hwV : Continuous fun t : V => w t := continuous_iff_continuousAt.mpr fun t =>
        (hV t t.2).1.2.2.comp continuous_subtype_val.continuousAt
      simp only [fun t : V => (hV t t.2).2]
      induction p using MvPolynomial.induction_on with
      | C a =>
        simp only [coe_eval₂Hom, eval₂_C]
        exact (Sol.continuous_apply a).comp hbV
      | add p q hp hq =>
        simp only [map_add]
        exact hp.add hq
      | mul_X p i hp =>
        simp only [map_mul, eval₂Hom_X']
        refine hp.mul ?_
        cases i with
        | none => exact hwV
        | some j => exact (continuous_apply j).comp hGV
    filter_upwards [hVo.mem_nhds h0] with t ht
    exact (continuousOn_iff_continuous_domRestrict.mpr hcont).continuousAt (hVo.mem_nhds ht)

end SectionConjecture.LogBound.PlaneAnchor
