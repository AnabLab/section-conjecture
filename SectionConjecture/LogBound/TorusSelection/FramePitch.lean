import SectionConjecture.LogBound.TorusSelection.BudgetRoom
import SectionConjecture.LogBound.CostedLists.PacketPitch
import SectionConjecture.LogBound.SeedEstimates.FramePrices
import SectionConjecture.LogBound.TorusSelection.PriceCert

/-!
# The common lower bound for the billed frames

The minimum pitch for measuredCommon and measuredArc can be taken
at index zero. The coefficient in the depth test is the same cusp
constant as the one used by the grid and the regime.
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
variable [NumberField f.π.F] [Algebra f.π.F ℂ] {z : LocalAt u}
variable {q : WorkingAt z} {v : BudgetAt z}

open SeedEstimates PricePlan OperandLetters

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink Schanuel
open Presentation CAT Circuit VolumeComparison HodgeBounds
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport ShearCalibration AnnularComparison
open Adapter Puiseux MovingGates SurfaceMetric MarkedCharts
open LimitStates Schanuel.MovingFlags HodgeState Transport.PeriodCalibration
open CircleSeed Construction PassiveWindows ProductDisks PriceBounds
open scoped Grid Alphabet

local instance : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance : Arena.Facts := Arena.Facts.holds


open PriceChange.RoleSlots

variable {F : FramePages.{0}} {t : ScalarFormats}
  (cert : PriceCert v (SourceTerms.of_frames z F 6) t)

omit [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k] [NumberField f.π.F] [Algebra f.π.F ℂ] in
include cert in
/-- The cusp witness used by both measured substitutions at the prescribed
pitch. The local index on the lower end of the interval is zero. -/
theorem PriceCert.measured_pitch {δ time κ : ℝ} (α : ℝ) (hδ : 0 < δ) (ht : 0 < time)
    (hκ : 0 < κ) :
    let D := Depths.atPitch v.regime.C δ time κ α v.regime.depth hδ ht hκ
    ∃ z' ∈ Set.Icc (2 * ((0 + 3 : ℕ) : ℝ)) v.regime.C, D.Sm.val = z' * κ := by
  have he : v.regime.C = cert.quote.reservation.cusp :=
    congrArg BudgetAt.C cert.quote.exact_budget
  have h : (6 : ℝ) ≤ v.regime.C := by rw [he]; exact cert.quote.inner
  refine ⟨v.regime.C, ⟨?_, le_rfl⟩, rfl⟩
  norm_num
  exact h

end Coverage
end
end SectionConjecture.LogBound.TorusSelection
