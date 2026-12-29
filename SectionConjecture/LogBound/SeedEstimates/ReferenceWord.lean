import SectionConjecture.LogBound.SeedEstimates.ReferencePage
import SectionConjecture.LogBound.PriceChange.ReferenceH

/-!
# One reference word for the moving source of a belt

The finite relation and the ordered pattern belong to the nominated
reference ticket. Keep the installed moving page with its assignment of
seats. Only the wires and the branch of the moving program vary by mark.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.DisplayColumns

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration FlagRealization
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Schanuel Presentation CAT Circuit VolumeComparison HodgeBounds
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport Adapter DigitWindows
open CircleSeed MarkedWires Grid M5 OrdinaryTree LeafSeat
open HodgeState Transport.PeriodCalibration
open MarkedCharts MovingGates ArchSlice ArchSlice.Wire.Letters RootedSweep
open scoped LaurentSeries Grid Alphabet

attribute [local instance] Clarity.holds

variable [Tangent.Current] {K : IntermediateField ℚ ℂ} {P : Desk K → Prop}
    {d₀ E : Subtype P} {N : Generators d₀} {B : Tests N}
    {s : LivePlan (admissible d₀ B.selection) E} {h d R : ℕ}
    {F : ModuleFlag K (PeriodFlags.Ix h d R)} {Y : Panel 2 E.1 (PeriodFlags.Ix h d R)}
    {p : CentralPlan (admissible d₀ B.selection) E Y F s} (a : DisplayColumns p)
    {J : Type} [Fintype J] {I : J → FI} {T : J → ℕ → Type}
    (b : CentralBand) (w : ℕ)

local notation "L₀" => b.preimage w
local notation "tree₀" => Plan.tree a.cold.plan
local notation "index₀" => fun c : OrdinaryTree.Code (tree₀) =>
  Prod.fst (OrdinaryTree.input (tree₀) c)
local notation "data₀" => fun c => pageWire (index₀ c) (L₀)
local notation "A₀" => SourceRecipe.stdWire (L₀) (data₀) (OrdinaryTree.recipe (tree₀))
local notation "Y₀" => Band.regionWire (L₀) a.W

variable
    (seats : Allocation a.cold.plan.tree I T (fun _ : ℕ => b.preimage w)) (π : ℕ)
    (r : a.TicketDiagram (L₀))

set_option genInjectivity false in
set_option genSizeOfSpec false in
set_option maxHeartbeats 400000 in
/-- The quotient, injection and pre-specialization pattern at the
registered reference. Use the two conclusions of
`planTicketAt_reference_of_reads` at the one reference for the entire plan. -/
structure ReferenceWord where
  edges : s.plan.readEdges (L₀) false r.frames = s.plan.integralWords (L₀)
  cold : r.last = dropZ (L₀) a.coldEdge.cleared.val
  C : PairedData
  q : (A₀).W →+ C.W
  i : (Y₀).W →+ C.W
  pattern : DigitWindows.Pattern (A₀).X (Y₀).X
  surjective : Function.Surjective q
  injective : Function.Injective i
  presents : IssuedCharts.Presents (A₀) (Y₀) C q i pattern
  relation : ∀ x y, (a.ticketGraph (L₀) r false).holds x y ↔ q x = i y
  measured : ∀ t : a.TicketDiagram (L₀),
    s.plan.readEdges (L₀) true t.frames = s.plan.readEdges (L₀) false r.frames →
    inFrames t.output t.last (s.plan.topChange (L₀) t.frames) = r.last →
    (∀ c,
      let v := s.plan.openingAt (L₀) t.frames c
      v.seed * v.arrow * v.hot⁻¹ = (s.plan.openingAt (L₀) r.frames c).arrow) →
    ∀ x y, (a.ticketGraph (L₀) t true).holds x y ↔ q x = i y

  opening : ∀ V : ∀ j (K : Region), T j K.len → GL (I j).α ℤ_[2],
    (∀ c, reduceP (L₀) ((seats c).seatShift V π) =
      (s.plan.openingAt (L₀) r.frames c).arrow) →
    ∀ x y, (a.rootGraph (L₀) (fun c => ((seats c).seatShift V π).val)).holds x y ↔
      q x = i y

set_option maxHeartbeats 400000 in
/-- No choice of a new pattern is necessary on a measured table. -/
theorem reference_word
    (edges : s.plan.readEdges (L₀) false r.frames = s.plan.integralWords (L₀))
    (cold : r.last = dropZ (L₀) a.coldEdge.cleared.val) :
    Nonempty (ReferenceWord a b w seats π r) := by
  obtain ⟨C, q, j, φ, surj, inj, charts, rel, measured, op, _⟩ :=
    a.issue_reference b w seats π r
  exact ⟨⟨edges, cold, C, q, j, φ, surj, inj, charts, rel, measured,
    fun V => op V edges cold⟩⟩

variable {a b w seats π r}

set_option maxHeartbeats 400000 in
/-- Literal source clause of the installed-page comparison. The reference
and its pattern are parameters, so this test can be imposed on the same
program for both belts and at every replica. The equality allows transport
from the square scale and the chosen finite block types. -/
def ReferenceWord.Installed (word : ReferenceWord a b w seats π r)
    {M : Type} [Fintype M] {ι : M → Type} [∀ j, Finite (ι j)]
    {κ J₁ ε : ℝ} (v : Moving ι κ J₁ ε) : Prop :=
  ∃ (m : ℕ) (plan : Seating.Plan T m)
    (budget : Budget (cols I) m GridInputs.cap.width J₁
      (wireAmplitude (cols I) m J₁ GridInputs.cap) ε)
    (probe : Probe (Band.regionWire (b.band w) a.W).X) (z : ℝ)
    (anchor : ArchSlice.Family (cols I) plan v.ℓ v.σ),
    HEq v (Moving.ofPage budget b w a.W
      (SourceRecipe.page (L₀) (fun c => LeafSeat.page (seats c) π) (OrdinaryTree.recipe (tree₀)))
      plan word.pattern probe z anchor)

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.DisplayColumns
end
