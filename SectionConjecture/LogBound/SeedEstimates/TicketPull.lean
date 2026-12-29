import SectionConjecture.LogBound.SeedEstimates.PullAnchors
import SectionConjecture.LogBound.SeedEstimates.TicketGraph

/-!
# The ticket relation in the measured coordinates

Trmark 299–318. The measured leaf is already in the translated seed
coordinates. Apply only the inverse hot change on its two input blocks.
The last cold summand and the output use one and the same change.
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

variable (z : a.TicketDiagram L)

/-- Return all anchors to their original frames. The seed block at
each leaf retains the original issued translation. -/
def ticketPull : (page₀).W →+ (page₀).W :=
  (s.plan.pullAnchors L (data₀) z.frames id (fun c =>
    (cop (s.plan.openingAt L z.frames c).hot⁻¹.val).prodMap
      (AddMonoidHom.id (Band.regionWire L (index₀ c)).W))).prodMap (cop z.output⁻¹.val)

omit [Tangent.Current] in
private theorem opening_along {n : FI} (v : OpeningFrames L n) :
    ((FiniteDiagram.single (Band.regionWire L n)).col (C := Band.regionWire L n)
      (cop (v.seed * v.arrow * v.hot⁻¹).val)).Along
    ((FiniteDiagram.single (Band.regionWire L n)).col (C := Band.regionWire L n)
      (cop (v.seed * v.arrow).val))
    ((cop v.hot⁻¹.val).prodMap (AddMonoidHom.id (Band.regionWire L n).W))
    (cop v.hot⁻¹.val) := by
  have e : (FiniteDiagram.single (Band.regionWire L n)).Along
      (FiniteDiagram.single (Band.regionWire L n)) (.id _) (.id _) := fun _ _ => Iff.rfl
  refine e.col (C := Band.regionWire L n) (word_bijective v.hot⁻¹).1 ?_
  rw [AddMonoidHom.id_comp, Units.val_mul, word_comp]

set_option maxHeartbeats 400000 in
/-- The complete normalized relation, including the domain, pulled back
to the measurement. The input in the seed frame already uses G B. -/
theorem ticket_along :
    (a.ticketGraph L z true).Along
      (a.diagramPage L (s.plan.readEdges L false z.frames) z.last (fun c =>
        let v := s.plan.openingAt L z.frames c
        v.seed * v.arrow))
      (a.ticketPull L z) (cop z.output⁻¹.val) := by
  let leaf := fun c (g : GL (index₀ c).α (Word L)) =>
    (FiniteDiagram.single (Band.regionWire L (index₀ c))).col
      (C := Band.regionWire L (index₀ c)) (cop g.val)
  let u := s.plan.openingAt L z.frames
  have inner := s.plan.incident_along L (data₀) z.frames id
    (fun c => leaf c ((u c).seed * (u c).arrow * (u c).hot⁻¹))
    (fun c => leaf c ((u c).seed * (u c).arrow))
    (fun c => (cop (u c).hot⁻¹.val).prodMap (AddMonoidHom.id (Band.regionWire L (index₀ c)).W))
    (fun c => opening_along L (u c))
  exact inner.row (C := Band.regionWire L a.W)
    (word_bijective (s.plan.topChange L z.frames)⁻¹).2 (word_bijective z.output⁻¹).1
    (word_square z.output z.last (s.plan.topChange L z.frames))

/-- Use the same issued opening in the actual arithmetic relation. -/
theorem ticket_along_root (V : ∀ c, GL (index₀ c).α ℤ_[2])
    (inside : s.plan.readEdges L false z.frames = s.plan.integralWords L)
    (last : z.last = dropZ L a.coldEdge.cleared.val)
    (atLeaf : ∀ c, let v := s.plan.openingAt L z.frames c
                   v.seed * v.arrow = reduceP L (V c)) :
    (a.ticketGraph L z true).Along (a.rootGraph L (fun c => (V c).val))
      (a.ticketPull L z) (cop z.output⁻¹.val) := by
  have read := a.ticket_along L z
  rw [inside, last, a.diagramPage_eq, funext atLeaf, ← a.rootGraph_eq_wordGraph] at read
  exact read

end Ordinary.DisplayColumns
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
