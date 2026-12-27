import SectionConjecture.LogBound.SeedEstimates.DetectorWindow
import SectionConjecture.LogBound.SeedEstimates.PrimitiveBridge

/-!
# One depth for a requested occurrence over a compact set on the final desk

The refinement chain acts continuously on landing marks. The compact
image on its earlier desk controls the slope and frame at the original
return, before either direction is used.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Transport Period Nonstandard Grid
open scoped Classical

variable {K : IntermediateField ℚ ℂ} {P : Desk K → Prop} {d D E : Subtype P}

/-- The landing point of a pulled return varies continuously with the final mark. -/
theorem RefinementChain.back_lift (l : RefinementChain D E) :
    ∃ f : ContinuousMap E.1.Mark D.1.Mark, ∀ p : EmbeddingReturn E.1, (l.back p).y = f p.y := by
  induction l with
  | nil => exact ⟨ContinuousMap.id _, fun _ => rfl⟩
  | @step D E F i _ ih =>
    obtain ⟨f, hf⟩ := ih
    let g := Desk.arrow (show D.1 ≤ E.1 from i)
    exact ⟨g.lift.comp f, fun p => congrArg g.lift (hf p)⟩

variable [Tangent.Current] {N : Generators d} {B : Tests N}

/-- The selected detector carries the estimates at its own cost, its
gauge open and the precise marked region on which to use them. -/
theorem Tests.Selected.window_data {X : SystemData} {n : FI} {Y : HodgeEstimate n}
    {w : DetectorData X Y} {f : Pass D.1 X.X.H} {a : Y.ι} {c : D.1.A}
    {r : Detector.Ray w f a c} (h : B.Selected D r) :
    Y.Good h.cost ∧ IsUnit (f.ψ (Detector.denominator w)) ∧ Y.S = region X.X w.j := by
  cases h with
  | @mk X f x m D i a c r _ unit =>
    have b := ((B X f x).test m).bounded
    exact ⟨b.good, unit, b.region_eq⟩

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
