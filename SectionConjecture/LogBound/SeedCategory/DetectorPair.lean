import SectionConjecture.LogBound.SeedEstimates.GeometricTree
import SectionConjecture.LogBound.SeedCategory.FixedTemplate

/-!
# A fixed ordinary detector and its paired rays

For #2721 and #3672, doubts 2 and 3. See trperiod 1129–1155, [M], Section M3
and OAI GeometricDetection/HodgeDetectors, CoordinateSlopes and SpeedArc.
The two arms of each pair start at the same marked return. The chart uses
an actual bounded gauge from #3677. The analytic conditions at later
displaced marks, including `PairChart.ready`, are separate.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Detector

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Transport Period GrowthBounds SeedCategory
open scoped PowerSeries LaurentSeries

variable [Tangent.Current] {X : SystemData} {n : FI} {Y : HodgeEstimate n}
  {H : Hall} (w : DetectorData X Y) (f : Pass H X.X.H)

/-- The determinant defining the open for this gauge, before further pullback. -/
def denominator (w : DetectorData X Y) : X.X.H.A :=
  (Y.g.map (w.j.ψ.comp Y.B.base.ψ)).det

/-- The actual coordinate line of slope c on the principal open Y.B.face. -/
structure Ray (w : DetectorData X Y) (f : Pass H X.X.H) (a : Y.ι) (c : H.A) where
  line : Y.B.D.A →+* H.A⟦X⟧
  init : PowerSeries.constantCoeff.comp line = f.ψ.comp w.j.ψ
  constants (e : Y.B.D.E) :
    line (algebraMap Y.B.D.E Y.B.D.A e) =
      PowerSeries.C (f.ψ (w.j.ψ (algebraMap Y.B.D.E Y.B.D.A e)))
  along : line (Y.B.face.X a) =
    PowerSeries.C (f.ψ (w.j.ψ (Y.B.face.X a))) + PowerSeries.X * PowerSeries.C c
  fixed (i : Y.ι) : i ≠ a →
    line (Y.B.face.X i) = PowerSeries.C (f.ψ (w.j.ψ (Y.B.face.X i)))

variable {w f} {a : Y.ι} {c : H.A}

/-- Active arm. Pull the frame and connection along the line and multiply
the connection by the velocity, including when the velocity is zero. -/
def Ray.active (r : Ray w f a c) (K : Type) [Field K] (ψ : H.A →+* K) :
    FormalTransport K n where
  ω := PowerSeries.C (ψ c) • (Y.V.ω (some a)).map
    ((PowerSeries.map ψ).comp (r.line.comp Y.B.base.ψ))
  G := Y.g.map ((PowerSeries.map ψ).comp (r.line.comp Y.B.base.ψ))
  e := Y.e

/-- Constant arm on that same face, with the very same adapted frame. -/
def idle (w : DetectorData X Y) (f : Pass H X.X.H)
    (K : Type) [Field K] (ψ : H.A →+* K) : FormalTransport K n where
  ω := 0
  G := Y.g.map (PowerSeries.C.comp (ψ.comp (f.ψ.comp (w.j.ψ.comp Y.B.base.ψ))))
  e := Y.e

/-- One ordinary fuel occurrence, with a single return for both arms. -/
def Ray.input (r : Ray w f a c) : Input H.A (EmbeddingReturn H) :=
  ⟨_, _, _, .pair n Y (fun p => w.give (p.pass f)) r.active (idle w f)⟩

/-- Invertibility of the two series frames at every field specialization.
This concerns formal transport only. -/
def Ray.Regular (r : Ray w f a c) : Prop :=
  ∀ (K : Type) [Field K] (ψ : H.A →+* K),
    (r.active K ψ).Ready ∧ (idle w f K ψ).Ready

/-- Use the detection and speed axes of the selected detector, with any
ordinary slope on any refinement contained in the gauge open. -/
def Paired (w : DetectorData X Y) : Prop :=
  ∀ (H : Hall) (f : Pass H X.X.H), IsUnit (f.ψ (denominator w)) →
    ∀ c : H.A, ∃ (r : Ray w f w.t c) (s : Ray w f w.u c), r.Regular ∧ s.Regular

/-- First target. Choose the ordinary template before all marks. At each
ordinary mark select a bounded gauge and keep both axes on its open.
The good estimate and flower bounds pertain to the regauged estimate. -/
def pairedDetectors [HodgeMetric.Rules] (X : SystemData) [Nonempty X.X.n] : Prop :=
  X.X.Good → DetectorFamily X.X.V →
  ∃ (t : GrowthTerm) (k : ℕ), ∀ m, ∃ (n : FI) (Y : HodgeEstimate n) (w : DetectorData X Y),
    PacketsOn w m (t.eval m) ∧
    ∀ x : X.X.H.Mark, ∃ (g : Matrix n n Y.B.A) (e : n → ℤ),
      let Z := regauge Y g e
      let v := regaugeData w g e
      v.SatisfiesBounds m (t.eval m) k x ∧ Z.Good (t.eval m) ∧
      Z.flower.Ready (max (t.eval m) k) ∧
      X.X.H.eval x (denominator v) ≠ 0 ∧ Paired v

end

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Detector
