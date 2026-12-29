import SectionConjecture.LogBound.TorusSelection.MenuTerms

/-!
# Bounds on probes at the issued grid

Trcal 194–232 and trsync 99–146. The physical grid reserves all
moving grades and all scalar probes before the choice of an alternative.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusSelection

noncomputable section

open SAV IntermediateField Filter Topology
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV Marking AffinePackets Fibres SmallDivision
open Counterexample.Coordinates.Prepared

attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [Algebra.IsAlgebraic ℚ k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {l : o.Charts f.π.toProjector}

open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open Counterexample.Original.Charts
open AV.Local Vertical.Coefficients RowAssembly
open Counterexample Counterexample.Coordinates
open MarkedSelection TorusCharts MarkedTransfer Vertical Division

namespace Coverage

open TorusLevels OAI.NumberTheory.Transcendence.Groups
open scoped Classical

variable {e : Setup l}

variable {a : StageAt e} {u : RegisterAt a}


open CostedLists SeedEstimates PricePlan PriceChange
open TourFormats.ScalarBills MarkedDraws JointPlan.Centres OperandLetters
open OAI.AlgebraicGeometry.ZilberPink Schanuel Presentation CAT Circuit
open HodgeBounds Transport PeriodCalibration ArchSlice Wire.Letters
open TourFormats CircleSeed OrdinaryTree RootedSweep Construction
open scoped Grid Alphabet

local instance instSeedProbeLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance instSeedProbeFacts : Arena.Facts := Arena.Facts.holds

open Availability FlagGeneration GeometricDetection MarkedSystems FormalFlags
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open CircleSeed.GeometricTree.Ordinary CircleSeed.GeometricTree.Ordinary.Requests
open Seating Period Nonstandard Grid PadCalculus
open FlagInterpolation hiding ht Maps
attribute [local instance] Clarity.holds


open VolumeComparison Puiseux Arith MovingGates JointPlan

variable [Tangent.Current]

variable [Algebra f.π.F ℂ] {z : LocalAt u} {q : WorkingAt z}

namespace SeedMenu

variable (w : SeedMenu q)

/-- Each probe at the issued weight fits in the grid at the reserved
rank. The two copies of a moving weight use the same grid. -/
theorem grid_bounds {N rank : ℕ} (enough : w.menu.list.frames.threshold ≤ N)
    (ranks : w.probe ≤ rank) :
    (∀ z b, w.stops.weight z b + w.stops.weight z b < N) ∧
    (∀ z, w.stops.grade z ≤ N) ∧
    scalarRank u ≤ w.probe ∧ w.probe < N ∧
    (∀ m, m ≤ w.bounds.scalarWeight → m < N) ∧
    ∀ z, w.menu.scalar.rankBound z ≤ rank := by
  let r := w.stops
  obtain ⟨weight, scalar, grade⟩ := FrameList.at_stops_bounds w.frames.pages
    r.y r.design r.steps r.size r.weight r.grade (fun _ : Unit => w.probe) enough
  have h : w.probe < N := scalar ()
  exact ⟨weight, grade, le_max_left _ _, h,
    fun _ hm => (hm.trans (le_max_right _ _)).trans_lt h,
    fun z => (w.probe_covers z).trans ranks⟩

end SeedMenu
end Coverage
end
end SectionConjecture.LogBound.TorusSelection
