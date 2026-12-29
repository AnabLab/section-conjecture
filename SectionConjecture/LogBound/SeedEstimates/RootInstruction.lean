import SectionConjecture.LogBound.SeedEstimates.ColdEdge
import SectionConjecture.LogBound.SeedEstimates.IssueOnPage

/-!
# The instruction in the recursive bases with the prescribed last arrow

Test A of the experiment, trmark 298–318 and 340–378. At all internal
edges use the two bases from the plan. At the last cold edge use the
displayed lattice itself. The band, leaf resets and plan determine the
pattern before the choice of return, measured disk or phase.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration FlagRealization
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Grid DigitWindows M5 OrdinaryTree LeafSeat Transport
open scoped LaurentSeries Grid Alphabet

universe v

section
variable {R P : Type} [CommRing R] [Tangent.Current] {φ : P → R →+* ℂ} {i : FI}
    {X : P → PointComparison i}
    {F : ∀ (L : Type) [Field L], (R →+* L) → ModuleFlag L⸨X⸩ i}

/-- All inputs retain their original frames. The intermediate bases depend
only on the rational arrows and the bases of their children. -/
def Plan.integralGraph (p : Plan φ i X F) (K : Region) {Λ : Type v} (data : Λ → PairedData) :
    ∀ (node : p.tree.Code → Λ),
      (∀ l, FiniteDiagram (data (node l)) (Band.regionWire K (p.tree.input l).1)) →
      FiniteDiagram ((p.tree.compile node).stdWire K data) (Band.regionWire K i) :=
  p.graphWith (fun a b f =>
    (f.framed (a.basis (fun _ => 1)) (b.basis (fun _ => 1))).cleared.val) K data

end

namespace Ordinary.DisplayColumns
attribute [local instance] Clarity.holds

variable [Tangent.Current] {K : IntermediateField ℚ ℂ} {P : Desk K → Prop}
    {d₀ E : Subtype P} {N : Generators d₀} {B : Tests N}
    {s : LivePlan (admissible d₀ B.selection) E} {h d R : ℕ}
    {F : ModuleFlag K (PeriodFlags.Ix h d R)} {Y : Panel 2 E.1 (PeriodFlags.Ix h d R)}
    {p : CentralPlan (admissible d₀ B.selection) E Y F s} (a : DisplayColumns p) (L : Region)

local notation "index₀" => fun c : OrdinaryTree.Code (Plan.tree s.plan) =>
  Prod.fst (OrdinaryTree.input (Plan.tree s.plan) c)
local notation "data₀" => fun c => pageWire (index₀ c) L
local notation "page₀" => SourceRecipe.stdWire L (data₀) (OrdinaryTree.recipe (Plan.tree a.cold.plan))

/-- The source is exactly the page of the cold plan, including its last
cold block and the hot block of each measured leaf. -/
def rootGraph (reset : ∀ c, Matrix (index₀ c).α (index₀ c).α ℤ_[2]) :
    FiniteDiagram (page₀) (Band.regionWire L a.W) := by
  refine (s.plan.integralGraph L (data₀) id ?_).row (C := Band.regionWire L a.W)
    (copZ L a.coldEdge.cleared.val)
  intro c
  exact (FiniteDiagram.single (Band.regionWire L (index₀ c))).col
    (C := Band.regionWire L (index₀ c)) (copP L (reset c))

/-- The issued maps classify exactly this relation at the displayed root. -/
theorem issue_cold (reset : ∀ c, Matrix (index₀ c).α (index₀ c).α ℤ_[2]) :
    ∃ (C : PairedData) (q : (page₀).W →+ C.W) (j : (Band.regionWire L a.W).W →+ C.W)
      (ψ : DigitWindows.Pattern (page₀).X (Band.regionWire L a.W).X),
      Function.Surjective q ∧ Function.Injective j ∧
        (∀ x y, (a.rootGraph L reset).holds x y ↔ q x = j y) ∧
        IssuedCharts.Presents (page₀) (Band.regionWire L a.W) C q j ψ :=
  (a.rootGraph L reset).issue

end Ordinary.DisplayColumns
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
