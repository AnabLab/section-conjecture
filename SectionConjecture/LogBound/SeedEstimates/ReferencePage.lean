import SectionConjecture.LogBound.SeedEstimates.TicketGraph
import SectionConjecture.LogBound.SeedEstimates.TicketWords
import SectionConjecture.LogBound.SeedEstimates.PageMirror

/-!
# The ordered moving program of the reference ticket

Trmark 194–211, 298–318 and basischange 109–116. Use the assigned
leaf of each occurrence, in the original order, and the finite relation
of the plan in the reference coordinates. All tickets with this reading
use the two cyclic charts fixed on that same relation.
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
    (seats : Allocation a.cold.plan.tree I T (fun _ : ℕ => b.preimage w)) (π : ℕ)

local notation "L₀" => b.preimage w
local notation "tree₀" => Plan.tree a.cold.plan
local notation "index₀" => fun c : OrdinaryTree.Code (tree₀) =>
  Prod.fst (OrdinaryTree.input (tree₀) c)
local notation "data₀" => fun c => pageWire (index₀ c) (L₀)
local notation "A₀" => SourceRecipe.stdWire (L₀) (data₀) (OrdinaryTree.recipe (tree₀))
local notation "Y₀" => Band.regionWire (L₀) a.W
local notation "page₀" =>
  SourceRecipe.page (L₀) (fun c => LeafSeat.page (seats c) π) (OrdinaryTree.recipe (tree₀))

set_option maxHeartbeats 400000 in
/-- The quotient, inclusion and pattern are chosen on the reference ticket
before varying the table. All the normalized tables use the same ordered
sample, including its actual feeds and the postcomposition on the output. -/
theorem issue_reference (r : a.TicketDiagram (L₀)) :
    ∃ (C : PairedData) (q : (A₀).W →+ C.W) (j : (Y₀).W →+ C.W)
      (φ : DigitWindows.Pattern (A₀).X (Y₀).X),
      Function.Surjective q ∧ Function.Injective j ∧
      IssuedCharts.Presents (A₀) (Y₀) C q j φ ∧
      (∀ x y, (a.ticketGraph (L₀) r false).holds x y ↔ q x = j y) ∧
      (∀ t : a.TicketDiagram (L₀),
        s.plan.readEdges (L₀) true t.frames = s.plan.readEdges (L₀) false r.frames →
        inFrames t.output t.last (s.plan.topChange (L₀) t.frames) = r.last →
        (∀ c,
          let v := s.plan.openingAt (L₀) t.frames c
          v.seed * v.arrow * v.hot⁻¹ = (s.plan.openingAt (L₀) r.frames c).arrow) →
        ∀ x y, (a.ticketGraph (L₀) t true).holds x y ↔ q x = j y) ∧
      (∀ V : ∀ i (K : Region), T i K.len → GL (I i).α ℤ_[2],
        s.plan.readEdges (L₀) false r.frames = s.plan.integralWords (L₀) →
        r.last = dropZ (L₀) a.coldEdge.cleared.val →
        (∀ c, reduceP (L₀) ((seats c).seatShift V π) =
          (s.plan.openingAt (L₀) r.frames c).arrow) →
        ∀ x y, (a.rootGraph (L₀) (fun c => ((seats c).seatShift V π).val)).holds x y ↔
          q x = j y) ∧
      ∀ {m n det : ℕ} {ρ ε : ℝ} {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ}
        {cover : ∀ i, FrameCover (cols I i) n det} {plan : Seating.Plan T m}
        (t : TicketTable cover plan ℓ σ)
        {pick : ∀ i g h, ArchSlice.Wire.ReservedPick
          (LetterTable.write (t.wire i g h) (t.point i g h).rows)},
        t.FixedPattern pick →
        ∀ (budget : Budget (cols I) m GridInputs.cap.width ρ
          (wireAmplitude (cols I) m ρ GridInputs.cap) ε)
          (probe : Probe (Band.regionWire (b.band w) a.W).X) (z : ℝ),
          let v := Moving.ofPage budget b w a.W (page₀) plan φ probe z t.rows
          v.reframe (v.binShift t.representative) = v ∧
            v.m = SamplePages.moving b w a.W (page₀).blocks (φ.pre (page₀).order) := by
  obtain ⟨C, q, j, φ, surj, inj, rel, charts⟩ := (a.ticketGraph (L₀) r false).issue
  refine ⟨C, q, j, φ, surj, inj, charts, rel, ?_, ?_, ?_⟩
  · intro t inside last opens
    rw [a.ticketGraph_eq (L₀) t r inside last opens]
    exact rel
  · intro V inside last opens
    have bound := (a.rootGraph_eq_wordGraph (L₀) (fun c => (seats c).seatShift V π)).trans
      ((congrArg (a.wordGraph (L₀)) (funext opens)).trans
        (a.referenceGraph_eq (L₀) r inside last).symm)
    rw [bound]
    exact rel
  · intro m n det ρ ε ℓ σ cover plan t pick fixed budget probe z v
    exact ⟨fixed.on_page budget b w a.W (page₀) φ probe z, rfl⟩

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.DisplayColumns
