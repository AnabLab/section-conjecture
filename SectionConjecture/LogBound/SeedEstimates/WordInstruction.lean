import SectionConjecture.LogBound.SeedEstimates.RootInstruction

/-!
# Reading the fixed page from the finite openings

Trmark 194–211 and 298–318. Each leaf uses the opening at the paid
level. The plan determines the intermediate bases and the last map.
The two cyclic charts are chosen once on this finite relation.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration FlagRealization
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Grid DigitWindows M5 OrdinaryTree LeafSeat Transport
open scoped LaurentSeries Grid Alphabet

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
local notation "page₀" =>
  SourceRecipe.stdWire L (data₀) (OrdinaryTree.recipe (Plan.tree a.cold.plan))

/-- The finite relation in the reference coordinates. At a leaf the hot
input is the argument of the column and the seed input is its image. -/
def wordGraph (code : ∀ c, GL (index₀ c).α (Word L)) :
    FiniteDiagram (page₀) (Band.regionWire L a.W) := by
  refine (s.plan.integralGraph L (data₀) id ?_).row (C := Band.regionWire L a.W)
    (copZ L a.coldEdge.cleared.val)
  intro c
  exact (FiniteDiagram.single (Band.regionWire L (index₀ c))).col
    (C := Band.regionWire L (index₀ c)) (cop (code c).val)

/-- The actual arithmetic relation factors through the entries at the
paid level, including when several occurrences read the same seat. -/
theorem rootGraph_eq_wordGraph (V : ∀ c, GL (index₀ c).α ℤ_[2]) :
    a.rootGraph L (fun c => (V c).val) = a.wordGraph L (fun c => reduceP L (V c)) := by
  unfold rootGraph wordGraph
  simp only [copP_eq]
  rfl

end Ordinary.DisplayColumns
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
