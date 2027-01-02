import SectionConjecture.LogBound.SeedEstimates.IssuedTop
import SectionConjecture.LogBound.SeedEstimates.AssignedPage
import SectionConjecture.LogBound.SeedEstimates.SeatedIssue

/-!
# One preparation for both inputs at a registered mark

Trmark 298–318 and trcal 104–138, 449–468. The booked pair retains the
moving pattern of the reference ticket and the scalar quotient of the
issued sources. It will be read through the two prescribed band changes.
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

open ScalarColumns

namespace AssignedPage

variable {a} (page : AssignedPage a)
    {M : Type} [Fintype M] {ι : M → Type} [∀ j, Finite (ι j)]
    {k η J ε : ℝ}

set_option maxHeartbeats 400000 in
/-- Read the two programs on their issued charts. The register
identification is supplied by the prefix at the time of application.
The realization predicate refers to this very scalar quotient, so a
different choice of primitive rows cannot stand in for the booked one. -/
def Prepared (Z : Systems) (power : Long Z → ℕ)
    (moving : Moving ι k J ε) (v : Program k η J ε)
    (realized : IssuedTop Z power (page.band.band page.scale) v → Prop) : Prop :=
  page.Names moving ∧
    (∀ ix : Z.moving.α ≃ a.W.α,
      ∃ eM : CTag Z.moving.α (page.band.band page.scale) ≃+ moving.Y,
        HEq eM (JointPlan.ActiveRegister.reindexGate (page.band.band page.scale) ix)) ∧
    ∃ top, realized top

variable {F₀ : OccurrenceFormat} {w : ℕ} {x : F₀.Entry ((w ^ 2 : ℕ) : ℝ) J ε}

set_option maxHeartbeats 400000 in
/-- Match the ordinary occurrence at the original table. These fields
identify the actual seats of the reference diagram, even if the sample
alone would not determine a unique recipe or a unique pattern. -/
def AtIssue (u : IssueAtSeat x) : Prop :=
  page.scale = w ∧ page.band = u.band ∧ page.index = u.grade ∧
  u.Λ = a.cold.plan.tree.Code ∧
  HEq u.n (fun c : a.cold.plan.tree.Code => (a.cold.plan.tree.input c).1) ∧
  HEq u.recipe a.cold.plan.tree.recipe ∧ u.D = a.W ∧
  u.B = page.blocks ∧ HEq u.fin page.finite ∧ HEq u.I page.types ∧ HEq u.R page.tags ∧
  HEq u.seats page.seats ∧ u.m = page.count ∧ HEq u.plan page.plan ∧
  HEq u.budget page.budget ∧ HEq u.pattern page.word.pattern ∧
  HEq u.probe page.probe ∧ u.t = page.height ∧
  u.ℓ = page.branch ∧ u.σ = page.embedding ∧ HEq u.table.rows page.anchor

set_option maxHeartbeats 400000 in
/-- The ordinary entry uses its own coordinate chart through the recorded
ticket table. Compare the raw page before applying the representative
change in `IssueAtSeat.data`. The change preserves the output type. -/
def PreparedAt (Z : Systems) (power : Long Z → ℕ) (u : IssueAtSeat x)
    (realized : IssuedTop Z power (page.band.band page.scale) u.scalar → Prop) : Prop :=
  let moving := Moving.ofPage u.budget u.band w u.D
    (u.recipe.page (u.band.preimage w) (fun l => LeafSeat.page (u.seats l) u.grade))
    u.plan u.pattern u.probe u.t u.table.rows
  page.AtIssue u ∧ page.Prepared Z power moving u.scalar realized

end AssignedPage
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.DisplayColumns
end
