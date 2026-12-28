import SectionConjecture.LogBound.SeedCategory.ArcFormula
import SectionConjecture.LogBound.SeedCategory.DetectorRegular
import SectionConjecture.LogBound.SeedEstimates.InputCharts

/-!
# The actual detector input has the prescribed chart

Apply the two formulas to the given line and the constant line.
The resulting identities hold before taking the flags, over every
field specialization. This identifies the ordered input itself.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Detector

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Transport Period GrowthBounds SeedCategory GenericArcs Pivot
open scoped Classical PowerSeries LaurentSeries

variable [Tangent.Current] {X : SystemData} {n : FI} {Y : HodgeEstimate n}
    {H : Hall} {w : DetectorData X Y} {f : Pass H X.X.H} {a : Y.ι} {c : H.A}
    (r : Ray w f a c) (adapt : Y.V.Adapts Y.g Y.e) (unit : IsUnit (f.ψ (denominator w)))

/-- The same pass and gauge in the two presentations. -/
def actualGauge (adapt : Y.V.Adapts Y.g Y.e) (unit : IsUnit (f.ψ (denominator w))) :
    GaugeAt (fun p : EmbeddingReturn H => H.eval p.y) Y (fun p => w.give (p.pass f)) where
  f := f.ψ.comp w.j.ψ
  returnAt p := (Pass.eval_lift (w.j.comp f) p.y).symm
  g := Y.g
  e := Y.e
  original := adapt
  adapted := adapt
  unit := restricted_frame (w := w) (f := f) unit

variable (q : Formula (actualGauge (w := w) (f := f) adapt unit))

theorem Ray.active_face :
    r.active = faceArc q.frame (q.conn a) (f.ψ.comp w.j.ψ) a c Y.e := by
  funext K _ ψ
  symm
  have hx (l) : r.line (Y.B.face.X l) =
      PowerSeries.C ((f.ψ.comp w.j.ψ) (Y.B.face.X l)) +
        PowerSeries.X * PowerSeries.C (Pi.single a c l) := by
    by_cases h : l = a
    · subst l
      simpa using r.along
    · simpa [Pi.single_eq_of_ne h] using r.fixed l h
  exact faceArc_on_line _ r.line r.constants q.frame (q.conn a) a c Y.e hx ψ

theorem idle_face (a : Y.ι) :
    idle w f = faceArc q.frame (q.conn a) (f.ψ.comp w.j.ψ) a 0 Y.e := by
  funext K _ ψ
  let τ : Y.B.D.A →+* H.A⟦X⟧ := PowerSeries.C.comp (f.ψ.comp w.j.ψ)
  have hx (l) : τ (Y.B.face.X l) =
      PowerSeries.C ((f.ψ.comp w.j.ψ) (Y.B.face.X l)) +
        PowerSeries.X * PowerSeries.C (Pi.single a (0 : H.A) l) := by
    simp [τ]
  rw [faceArc_on_line _ τ (fun _ => rfl) q.frame (q.conn a) a 0 Y.e hx ψ]
  simp only [map_zero, zero_smul]
  unfold idle
  congr 1
  ext i j
  simp [sheet, τ, actualGauge]

include adapt unit in
theorem Ray.has_charts : Nonempty (Seed.Charts (fun p : EmbeddingReturn H => H.eval p.y)
    r.input.seed) := by
  obtain ⟨q⟩ := Formula.nonempty (actualGauge (w := w) (f := f) adapt unit)
  unfold Ray.input
  dsimp only
  rw [r.active_face adapt unit q, idle_face adapt unit q a]
  exact ⟨.pair q a a c 0⟩

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Detector
