import SectionConjecture.LogBound.SeedCategory.ChartWeights

/-!
# The actual coordinates and readings at internal marks

Trmark 95–111. The chosen step may be on a new gauge. Its
landing still has the coordinates of the original return.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedCategory.GenericArcs.Formula

open Matrix
open scoped Classical PowerSeries LaurentSeries
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open OAI.AlgebraicGeometry.ZilberPink FlagGeneration GeometricDetection
open HodgeMetric Availability Pivot Transport Period Nonstandard

variable {R P : Type} [CommRing R] [Tangent.Current]
    {n : FI} {H : HodgeEstimate n} {φ : P → R →+* ℂ} {j : P → EmbeddingReturn H.B.D}
    {g : GaugeAt φ H j} (c : Formula g)

theorem location (i : H.ι) :
    ∀ᵂ M, ∀ {Y : EstimateFamily ☆n} (d : Gauge H) (w : SeedCategory.Labels n)
      (z : Y.Mark) (t : ★H.B.D.Mark) (a : Ax Y), ☆(Y = regauge H d w) →
      ☆(HEq z t) → ☆(HEq a i) → loc Y z a = ☆(⬡(✧(H.basePt ⬡t)) i) := by
  eventually M =>
  intro Y d w z t a hr hz ha
  transfer [hr,hz,ha]
  subst Y
  obtain rfl := eq_of_heq hz
  obtain rfl := eq_of_heq ha
  rfl

theorem frame_value (g : GaugeAt φ H j) (a b : n) :
    ∀ᵂ M, ∀ {Y : EstimateFamily ☆n} (d : Gauge H) (w : SeedCategory.Labels n)
      (z : Y.Mark) (t : ★H.B.D.Mark) (g₀ : GaugePack Y)
      (x y : Ix.E ☆n), ☆(Y = regauge H d w) → ☆(HEq z t) → ☆(HEq g₀ g.g) →
      ☆(HEq x a) → ☆(HEq y b) →
      FramePack Y g₀ z x y =
        ☆(chartFrame H g.g t a b) := by
  eventually M =>
  intro Y d w z t g₀ x y hr hz hg hx hy
  simp only [FramePack, asMat, of_apply, idIx]
  transfer +merge [hr,hz,hg,hx,hy]
  subst Y
  obtain rfl := eq_of_heq hz
  obtain rfl := eq_of_heq hg
  obtain rfl := eq_of_heq hx
  obtain rfl := eq_of_heq hy
  rfl

theorem connection_value (i : H.ι) (a b : n) :
    ∀ᵂ M, ∀ {Y : EstimateFamily ☆n} (d : Gauge H) (w : SeedCategory.Labels n)
      (z : Y.Mark) (t : ★H.B.D.Mark) (k : Ax Y)
      (x y : Ix.E ☆n), ☆(Y = regauge H d w) → ☆(HEq z t) → ☆(HEq k i) →
      ☆(HEq x a) → ☆(HEq y b) →
      formAt Y k z x y = ☆(connectionEntry H t i a b) := by
  eventually M =>
  intro Y d w z t k x y hr hz hk hx hy
  simp only [formAt, asMat, of_apply, idIx]
  transfer +merge [hr,hz,hk,hx,hy]
  subst Y
  obtain rfl := eq_of_heq hz
  obtain rfl := eq_of_heq hk
  obtain rfl := eq_of_heq hx
  obtain rfl := eq_of_heq hy
  rfl

end SectionConjecture.LogBound.SeedCategory.GenericArcs.Formula
