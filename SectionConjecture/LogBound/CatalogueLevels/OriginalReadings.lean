import SectionConjecture.LogBound.CatalogueLevels.JointReading

/-!
# Substituting the actual marked plant on the retained event

Trchoice 348–405. Use the equality of the plant with the array of
issued moving pairs before choosing a cast. This also substitutes the
sampling and full reading witnesses, even though their types depend
on the plant.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound

open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Presentation Circuit CAT
open HodgeBounds HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Filter Construction BoundaryCosts JointPlan Realization PassiveWindows ProductDisks
open Schanuel.ThermalPrice
open OAI.AlgebraicGeometry.ZilberPink.Grid SurfaceEnergy.JetCost
open scoped OAI.AlgebraicGeometry.ZilberPink.Grid Alphabet

local instance : InterpolationSystem := recovery.sky
local instance : GlobalRecentering := GlobalRecentering.holds
local instance : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance : Arena.Facts := Arena.Facts.holds

namespace CatalogueLevels.PhysicalLayer
open SAV AV SmallDivision Counterexample.Coordinates.Prepared PeriodBounds.ExactCosts
open Filter Topology Flags JointPlan Realization RowAssembly.Lists JointInputs RetainedTests
open MeasuredFlags OAI.AlgebraicGeometry.ZilberPink.Nonstandard

attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  {E : IntermediateField f.π.F ℂ_[p]} {l : o.Charts f.π.toProjector}
  {s : l.Multiple} {D : s.Ring c}
  {B : Disk l.T ℂ_[p]} {t : ℕ}

variable [NumberField f.π.F] [Algebra f.π.F ℂ]
  {d : ℕ} {R : Roof qbar Set.univ}

variable {a : RowAssembly.Lists r E D B t d R} {place : Reverse.Place p}
  {ha : r.Affine} {hc : a.Costs place} {z : Construction.Regime} {sel : ℕ → ℕ → ℕ → ℕ}
  (u : ((RowAssembly.Lists.design ha hc z).plan.experiments sel).s.Schedule)

open PeriodBounds

attribute [local instance] JointPlan.Frame.finite JointPlan.Frame.metric
  Wires.mainA Wires.mainB Wires.arcA Wires.arcB

open PassiveWindows ProductDisks

variable {u} {S : MarkedWires.Shape} {width δ Bc : ℝ} {R₀ t₀ N l₀ : ℕ}
  {y : PhysicalLayer u N l₀}
  {σ : ℕ → ℝ} {frame : JointPlan.Frame S (2 * f.π.a) d}
  {L : frame.LayerDistances (ThermalSamples.input u y.V y.free) y.g width r.window.lambda₀ σ t₀}

namespace JointReading

variable {n : ℕ → Request (2 * f.π.a) d → Bool → ℕ+}
  {e : ℕ → Request (2 * f.π.a) d → Test → ℝ}
  (w : JointReading L δ Bc n e) (i : ℕ) (hi : i ∈ w.domain)

/-- Apply the actual signed program comparison on the issued array
before forgetting the original sample in the joint reading. -/
theorem on_plant
    (P : Planted L δ Bc i (fun ν j => n i ν (decide (j = .H))) (e i)) (hp : w.planted i hi = P)
    (K : ∀ p : Planted L δ Bc i (fun ν j => n i ν (decide (j = .H))) (e i),
      letI := (y.V i).c.fuel.regular
      letI := (y.V i).laws
      Plant.Readings (y.V i) p.1 (e i) (L.fullProbe i) (allowance (δ / 100) Bc) → Prop)
    (h : K P (P.readings w.conditions.small
      (JointPlan.Frame.sourceCap_nonneg.trans w.conditions.budget) w.conditions.ordinary)) :
    K (w.planted i hi) (w.readings i hi) := by
  subst P
  exact h

end JointReading
end CatalogueLevels.PhysicalLayer
end SectionConjecture.LogBound
end
