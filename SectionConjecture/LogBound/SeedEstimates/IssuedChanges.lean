import SectionConjecture.LogBound.SeedEstimates.PreparedPages

/-!
# Read the two issued charts on the selected register

The page was issued before a prefix identified the register of the
experiment. Use that identification and the actual band of the common
or arc family. The scalar change comes from the same primitive rows
whose measurement is required at that booking.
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

open JointPlan

variable {page} {Z : Systems} {power : Long Z → ℕ}
    {moving : Moving ι k J ε} {v : Program k η J ε}

set_option maxHeartbeats 400000 in
/-- Read the issued pair on the band selected by the family. The
moving change is the prefix reindexing. The other change keeps the
original order of the two copies of the shared labels. -/
theorem Prepared.changes
    {realized : IssuedTop Z power (page.band.band page.scale) v → Prop}
    (prepared : page.Prepared Z power moving v realized)
    (ix : Z.moving.α ≃ a.W.α) {L : Region} (hL : L = page.band.band page.scale) :
    ∃ (top : IssuedTop Z power (page.band.band page.scale) v)
      (eM : CTag Z.moving.α L ≃+ moving.Y)
      (eA : CTag (ActiveRegister.scalar Z).α L ≃+ v.Y),
      realized top ∧ HEq eM (ActiveRegister.reindexGate L ix) ∧ HEq eA top.eA ∧
      HEq eA (AddEquiv.refl (CTag (ActiveRegister.scalar Z).α L)) := by
  subst L
  obtain ⟨eM, hm⟩ := prepared.2.1 ix
  obtain ⟨top, ht⟩ := prepared.2.2
  exact ⟨top, eM, top.eA, ht, hm, HEq.rfl, top.canonical⟩

variable {F₀ : OccurrenceFormat} {w : ℕ} {x : F₀.Entry ((w ^ 2 : ℕ) : ℝ) J ε}
    {u : IssueAtSeat x}

set_option maxHeartbeats 400000 in
/-- Read an ordinary entry in the two registers of the common family.
The representative of the table acts on the input wires. Both band
changes are those of the raw page, including the scalar realization. -/
theorem PreparedAt.changes
    {realized : IssuedTop Z power (page.band.band page.scale) u.scalar → Prop}
    (prepared : page.PreparedAt Z power u realized)
    (ix : Z.moving.α ≃ a.W.α) {L : Region} (hL : L = u.band.band w) :
    ∃ (top : IssuedTop Z power (page.band.band page.scale) u.scalar)
      (eM : CTag Z.moving.α L ≃+ (Band.regionWire (u.band.band w) u.D).X)
      (eA : CTag (ActiveRegister.scalar Z).α L ≃+ u.scalar.Y),
      realized top ∧ HEq (u.prepared eM eA).eM (ActiveRegister.reindexGate L ix) ∧
      HEq (u.prepared eM eA).eA top.eA ∧
      HEq (u.prepared eM eA).eA (AddEquiv.refl (CTag (ActiveRegister.scalar Z).α L)) := by
  have band : L = page.band.band page.scale := by
    rw [prepared.1.1, prepared.1.2.1, hL]
  exact prepared.2.changes ix band

end AssignedPage
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.DisplayColumns
end
