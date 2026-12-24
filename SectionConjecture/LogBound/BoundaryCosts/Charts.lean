import SectionConjecture.LogBound.BoundaryCosts.Factors

/-!
# The input to the two-factor inequality

Use the two actual normalized costs separately, even when the
factors are evaluated at dependent phases.
-/

namespace SectionConjecture.LogBound.BoundaryCosts

noncomputable section

open Filter Topology MeasureTheory OAI.Analysis.Harmonic
open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit ShiftedLattice CAT
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost
open Construction JointPlan Flags Flags.PhaseTests
open VolumeComparison HodgeBounds.DiagramBounds
open ProductDisks

local instance : InterpolationSystem := recovery.sky

variable {r : Regime} {d P : ℕ} {k ε : ℝ}

namespace Cost

variable (v : ProductDisks.Chart r k P d)

/-- Error of the actual moving term against the specializing
disk, using the chart's signal. -/
def rim (x : UnitAddTorus (Fin d) × Circle) :=
  dist (v.f x.1 x.2) (sliceAt v.G v.S x.2) / (v.R / √2)

/-- Error of the actual scalar term. The same angular variables
can also enter the moving term. -/
def fixed (z : UnitAddTorus (Fin d)) :=
  dist (v.scalar z) v.split / (v.R / √2)

/-- The boundary expression is continuous on the whole torus. -/
theorem continuous_rim : Continuous (rim v) :=
  (v.cont.dist (v.samples.2.1.comp continuous_snd)).div_const _

/-- The scalar expression is continuous on the whole torus. -/
theorem continuous_fixed : Continuous (fixed v) :=
  (v.varies.dist continuous_const).div_const _

/-- No measurability is needed of the auxiliary, pointwise
bounds that will be used to obtain the two excess estimates. -/
structure Paid (ε : ℝ) : Prop where
  rim : Excess ((law d).prod circleMeasure) (Cost.rim v) 0 ε
  fixed : Excess (law d) (Cost.fixed v) 0 ε
  near (q : ℂ) : ‖q‖ ≤ Real.exp (-(r.C * k)) →
    dist (v.G q) (v.G 0) / (v.R / √2) ≤ ε
  endpoint : dist (v.G 0) v.target / (v.R / √2) ≤ ε

/-- Deduce the two normalized estimates in addendum Proposition
15 before any product inequality is used. -/
theorem estimates (h : Paid v ε) : Nonempty (v.Estimates ε) := by
  have hz := v.signal
  obtain ⟨m, hm, em⟩ := moving _ (continuous_rim v)
    (fun _ => by unfold rim; positivity) le_rfl h.rim
  obtain ⟨s, hs, es⟩ := constant _ (continuous_fixed v)
    (fun _ => by unfold fixed; positivity) le_rfl h.fixed
  refine ⟨⟨m, s, fun x => (em x).symm.le, fun x => (es x).symm.le, ?_, ?_,
    h.near, h.endpoint⟩⟩
  · simpa using hm
  · simpa using hs

end Cost

end
end SectionConjecture.LogBound.BoundaryCosts
