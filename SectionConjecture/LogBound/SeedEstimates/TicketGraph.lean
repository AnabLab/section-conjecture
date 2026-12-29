import SectionConjecture.LogBound.SeedEstimates.FrameActions
import SectionConjecture.LogBound.SeedEstimates.IncidentGraph

/-!
# Reading a whole ticket in the issued coordinates

Trmark 194–211 and 299–318. The same frame is used at a middle
object in both of its incidences. The final row has its own output
change. The hot and seed changes enter the two ends of the column.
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

/-- The central frame data for the actual tree and its last row. -/
structure TicketDiagram where
  frames : s.plan.TicketFrames L
  output : GL a.W.α (Word L)
  last : Matrix a.W s.root.n (Word L)

/-- Compile a residue page with the given edge and endpoint matrices. -/
def diagramPage (edges : s.plan.EdgeWords L) (last : Matrix a.W s.root.n (Word L))
    (code : ∀ c, GL (index₀ c).α (Word L)) : FiniteDiagram (page₀) (Band.regionWire L a.W) := by
  refine (s.plan.incidentGraph L (data₀) edges id ?_).row (C := Band.regionWire L a.W)
    (cop last)
  intro c
  exact (FiniteDiagram.single (Band.regionWire L (index₀ c))).col
    (C := Band.regionWire L (index₀ c)) (cop (code c).val)

/-- For the measured tree the matrices are exactly the reductions of
the cleared integral arrows in its successive bases. -/
theorem diagramPage_eq (code : ∀ c, GL (index₀ c).α (Word L)) :
    a.diagramPage L (s.plan.integralWords L) (dropZ L a.coldEdge.cleared.val) code =
      a.wordGraph L code := by
  let leaf := fun c => (FiniteDiagram.single (Band.regionWire L (index₀ c))).col
    (C := Band.regionWire L (index₀ c)) (cop (code c).val)
  exact congrArg₂ (fun u t => FiniteDiagram.row (C := Band.regionWire L a.W) u t)
    (s.plan.incidentGraph_eq L (data₀) id leaf) (copZ_eq L a.coldEdge.cleared.val).symm

variable (z : a.TicketDiagram L)

/-- Read the raw reference ticket, or the same data in the two changed
frames. All matrices, including the output, come from this ticket. -/
def ticketGraph (applyChanges : Bool) : FiniteDiagram (page₀) (Band.regionWire L a.W) :=
  a.diagramPage L (s.plan.readEdges L applyChanges z.frames)
    (if applyChanges then inFrames z.output z.last (s.plan.topChange L z.frames) else z.last)
    (fun c =>
      let v := s.plan.openingAt L z.frames c
      if applyChanges then v.seed * v.arrow * v.hot⁻¹ else v.arrow)

/-- Pointwise comparison of the actual endpoints identifies the full
relation, including its domain, at the raw reference ticket. -/
theorem ticketGraph_eq (r : a.TicketDiagram L)
    (inside : s.plan.readEdges L true z.frames = s.plan.readEdges L false r.frames)
    (last : inFrames z.output z.last (s.plan.topChange L z.frames) = r.last)
    (openings : ∀ c,
      let v := s.plan.openingAt L z.frames c
      v.seed * v.arrow * v.hot⁻¹ = (s.plan.openingAt L r.frames c).arrow) :
    a.ticketGraph L z true = a.ticketGraph L r false := by
  have leaves := funext openings
  exact (congrArg₂ (fun e t => a.diagramPage L e t (fun c =>
    let v := s.plan.openingAt L z.frames c
    v.seed * v.arrow * v.hot⁻¹)) inside last).trans
      (congrArg (a.diagramPage L (s.plan.readEdges L false r.frames) r.last) leaves)

/-- At the reference ticket all three families of comparisons are
witnessed by trivial changes on that very ticket. -/
theorem ticketGraph_trivial :
    a.ticketGraph L ⟨s.plan.trivialChanges L z.frames, 1, z.last⟩ true =
      a.ticketGraph L z false := by
  obtain ⟨top, inside, leaves⟩ := s.plan.trivialChanges_spec L z.frames
  apply a.ticketGraph_eq L _ _ inside
  · change inFrames 1 z.last (s.plan.topChange L (s.plan.trivialChanges L z.frames)) = z.last
    rw [top]
    simp [inFrames]
  · intro c
    dsimp only
    rw [leaves]
    simp

/-- Changing frames twice gives the same finite diagram as using the
product, including the change on the output of the last cold arrow. -/
theorem ticketGraph_twice (w : a.TicketDiagram L) :
    a.ticketGraph L ⟨s.plan.twice L true z.frames w.frames, w.output * z.output, z.last⟩ true =
      a.ticketGraph L ⟨s.plan.twice L false z.frames w.frames, w.output,
        inFrames z.output z.last (s.plan.topChange L z.frames)⟩ true := by
  obtain ⟨both, second, edges, opens⟩ := s.plan.twice_spec L z.frames w.frames
  have last :
      inFrames (w.output * z.output) z.last
        (s.plan.topChange L (s.plan.twice L true z.frames w.frames)) =
      inFrames w.output (inFrames z.output z.last (s.plan.topChange L z.frames))
        (s.plan.topChange L (s.plan.twice L false z.frames w.frames)) := by
    rw [both, second, inFrames_mul]
  exact (congrArg₂ (fun e t => a.diagramPage L e t (fun c =>
    let v := s.plan.openingAt L (s.plan.twice L true z.frames w.frames) c
    v.seed * v.arrow * v.hot⁻¹)) edges last).trans
      (congrArg (a.diagramPage L _ _) (funext opens))

/-- The separate comparison at the reference is made just once. -/
theorem referenceGraph_eq
    (inside : s.plan.readEdges L false z.frames = s.plan.integralWords L)
    (last : z.last = dropZ L a.coldEdge.cleared.val) :
    a.ticketGraph L z false =
      a.wordGraph L (fun c => (s.plan.openingAt L z.frames c).arrow) := by
  exact (congrArg₂ (fun e t => a.diagramPage L e t
    (fun c => (s.plan.openingAt L z.frames c).arrow)) inside last).trans (a.diagramPage_eq L _)

end Ordinary.DisplayColumns
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
