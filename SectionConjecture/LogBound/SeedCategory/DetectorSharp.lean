import SectionConjecture.LogBound.SeedCategory.DetectorRegular
import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.SharpBound

/-!
# Sharpness on the ordinary detector before transfer

For trperiod 1129–1155 each occurrence has its own fixed order.
Its precision constant may depend on that occurrence. This gives
sharpness for every regauging of the template. The estimate for
a return still needs the low-jump hypothesis on the given pick.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Detector

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Transport Period GrowthBounds SeedCategory Nonstandard FlagRealization
open scoped PowerSeries LaurentSeries

variable [Tangent.Current] {X : SystemData} {n : FI} {Y : HodgeEstimate n}
    {w : DetectorData X Y} {x : X.X.H.Mark} {m d k : ℕ}

theorem sharp_bound (hx : X.X.Good) (hw : w.SatisfiesBounds m d k x) :
    ∃ b, Y.Sharp b := by
  unfold HodgeEstimate.Sharp
  rw [hw.region_eq]
  exact Y.c.sharp hw.good.periodVariation (window hx w.j)

theorem sharp_regauge {b : ℕ} (hb : Y.Sharp b) :
    ∀ᵂ M, ∀ (Z : EstimateFamily ☆n) (g : Gauge Y) (e : SeedCategory.Labels n),
      ☆(Z = regauge Y g e) → Z.Sharp := by
  eventually M =>
  intro Z g e h
  refine ⟨b, standard_natCast b, ?_⟩
  rw [‡(natCast_fixed b)]
  transfer [h]
  subst Z
  exact hb

/-- A bounded gauge and a fixed precision for every ordinary order.
The precision need not be uniform in the order. -/
theorem paired_sharp [HodgeMetric.Rules] (X : SystemData) [Nonempty X.X.n]
    (hx : X.X.Good) (gw : DetectorFamily X.X.V) :
    ∃ (t : GrowthTerm) (k : ℕ), ∀ m, ∃ (n : FI) (Y : HodgeEstimate n) (w : DetectorData X Y),
      PacketsOn w m (t.eval m) ∧
      ∀ x : X.X.H.Mark, ∃ (g : Matrix n n Y.B.A) (e : n → ℤ),
        let Z := regauge Y g e
        let v := regaugeData w g e
        v.SatisfiesBounds m (t.eval m) k x ∧ Z.Good (t.eval m) ∧
        Z.flower.Ready (max (t.eval m) k) ∧
        X.X.H.eval x (denominator v) ≠ 0 ∧ Paired v ∧ ∃ b, Z.Sharp b := by
  obtain ⟨t,k,h⟩ := paired_detectors X hx gw
  refine ⟨t,k,fun m => ?_⟩
  obtain ⟨n,Y,w,packets,hx'⟩ := h m
  refine ⟨n,Y,w,packets,fun x => ?_⟩
  obtain ⟨g,e,hw,hg,hf,hu,hp⟩ := hx' x
  exact ⟨g,e,hw,hg,hf,hu,hp,sharp_bound hx hw⟩

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Detector
