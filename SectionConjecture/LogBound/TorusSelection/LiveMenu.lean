import SectionConjecture.LogBound.TorusSelection.PlanStops
import SectionConjecture.LogBound.SeedEstimates.RequestVariation

/-!
# Grade the desk menu on the actual live plans

Use the coefficient of the original request assembly for each code.
The uniform grade is taken over all codes before any bin is occupied.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusSelection

noncomputable section

open SAV AV Vertical TorusCharts IntermediateField Filter Topology
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV Marking AffinePackets Fibres SmallDivision
open Counterexample.Coordinates.Prepared

attribute [local instance] Counterexample.Coordinates.completedAlgebra

open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open Counterexample.Original.Charts
open AV.Local Vertical.Coefficients RowAssembly
open Counterexample Counterexample.Coordinates
open MarkedSelection TorusCharts MarkedTransfer Vertical Division

namespace Coverage

open TorusLevels OAI.NumberTheory.Transcendence.Groups
open scoped Classical

open CostedLists SeedEstimates PricePlan PriceChange
open TourFormats.ScalarBills MarkedDraws JointPlan.Centres OperandLetters
open OAI.AlgebraicGeometry.ZilberPink Schanuel Presentation CAT Circuit
open HodgeBounds Transport PeriodCalibration ArchSlice Wire.Letters
open TourFormats CircleSeed OrdinaryTree RootedSweep Construction
open scoped Grid Alphabet

local instance instLiveMenuLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance instLiveMenuFacts : Arena.Facts := Arena.Facts.holds

open Availability FlagGeneration GeometricDetection MarkedSystems FormalFlags
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open CircleSeed.GeometricTree.Ordinary CircleSeed.GeometricTree.Ordinary.Requests
open Seating Period Nonstandard Grid PadCalculus
open FlagInterpolation hiding ht Maps
attribute [local instance] Clarity.holds

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [Algebra.IsAlgebraic ℚ k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {l : o.Charts f.π.toProjector}

variable {e : Setup l} {a : StageAt e} {u : RegisterAt a}
    [Algebra f.π.F ℂ] {z : LocalAt u} (q : WorkingAt z)

namespace SeedMenu

variable [Tangent.Current] {Z : Type} [Finite Z]
    {K : IntermediateField ℚ ℂ} {P : Desk K → Prop}
    {d D : Subtype P} {N : CircleSeed.GeometricTree.Ordinary.Generators d}
    {B : CircleSeed.GeometricTree.Ordinary.Tests N}
    (s : Z → LivePlan (CircleSeed.GeometricTree.Ordinary.admissible d B.selection) D)
    (t : ∀ z c, StopColumn (CircleSeed.GeometricTree.Ordinary.Requests.frameAt (s z).plan c))
    (b : MenuBounds) (which : Request (2 * f.π.a) a.d → Z × Z)

/-- One coefficient per code, before choosing an order, an arc or a marking. -/
def feeAt (z : Z) (c : (s z).plan.tree.Code) :=
  (at_code.{0,0} (s z).plan (s z).allowed c).2.fee

/-- A single variation bound for every code on this live plan. -/
def gradeAt (z : Z) := (uniform_variation.{0,0} (s z).plan (s z).allowed).choose

/-- Each occurrence costs at most the variation bound of its plan. -/
theorem fee_le (z : Z) (c : (s z).plan.tree.Code) : feeAt s z c ≤ gradeAt s z :=
  ((uniform_variation.{0,0} (s z).plan (s z).allowed).choose_spec c).1

/-- Each request selects a pair of desks before any alternative or label.
The rank of a page and the doubles of the fees enter the same cutoff. -/
def ofLive : SeedMenu q := ofPlans q s t (feeAt s) (gradeAt s) b which

/-- The common threshold covers both copies of each fee, the scalar probe and every grade. -/
theorem cutoff_at {n : ℕ} (enough : (ofLive q s t b which).menu.list.frames.threshold ≤ n) :
    (∀ z c, feeAt s z c + feeAt s z c < n) ∧
    (ofLive q s t b which).probe < n ∧ ∀ z, gradeAt s z ≤ n := by
  let w := ofLive q s t b which
  let r := w.stops
  obtain ⟨hd, hs, hg⟩ := FrameList.at_stops_bounds w.frames.pages r.y r.design r.steps
    r.size r.weight r.grade (fun _ : Unit => w.probe) enough
  exact ⟨hd, hs (), hg⟩

end SeedMenu
end Coverage
end
end SectionConjecture.LogBound.TorusSelection
