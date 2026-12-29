import SectionConjecture.LogBound.PriceChange.OrderTickets

/-!
# Register H readings before inserting the terminal units

Trchoice 371–425. The ticket table belongs to the moving reading and
its chart, independently of the last permutation and the scalar program.
Read that same table at the ordinal prescribed by the belt.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds HodgeBounds Transport PeriodCalibration MarkedCharts
open DiagramBounds FourierGates VolumeComparison Puiseux MovingGates
open Schanuel Presentation CAT Circuit Seating Arena SeedCompilation
open HodgeState Matrix RootedSweep PriceChange
open Wire.Letters
open scoped Grid Alphabet

variable {Sd : Type} {hall : Sd → MarkedSystems.Hall}
    {B : Type} [Fintype B] {ι : B → Type} [∀ b, Finite (ι b)]
    {k J α : ℝ} {v : Moving ι k J α} {Y : Type} [Fintype Y]

/-- Ticket data for a measured row, still indexed by the original plan. -/
structure HRead.Registered (frames : ∀ s, SeedFrames (hall s)) (levels : Sd → ℕ)
    (r : Σ p : HRead v, p.moving.Chart Y) where
  [decEq : ∀ b, DecidableEq (ι b)]
  [fintype : ∀ b, Fintype (ι b)]
  N : ℕ
  bound : ℕ
  Q : ∀ b, FrameCover (ι b) N bound
  table : TicketTable Q v.p r.1.ℓ r.1.σ
  line : B → Sd
  ledger : table.Over frames levels line
  written : r.1.r = table.rows
  chart : table.OnChart written r.2
  tips : ∀ b g h, Wire.ReservedPick (LetterTable.write (table.wire b g h) (table.point b g h).rows)
  fixed : table.FixedPattern tips

end SectionConjecture.LogBound.SeedEstimates.ArchSlice
end

namespace SectionConjecture.LogBound

noncomputable section

open Filter OAI.Analysis.Harmonic OAI.NumberTheory.Transcendence
open PeriodBounds VolumeComparison Puiseux Groups
open Schanuel Presentation Circuit CAT Window
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost Construction JointPlan Flags
open HodgeBounds.DiagramBounds ProductDisks BoundaryCosts HodgeBounds
open FinitePanels Schanuel.Pairing FullRows LeafLinks LeafPlacement LeafTemplates
open BoundaryCosts.Physical LeafGates ArchOutput
open scoped Alphabet Classical OAI.Analysis.Harmonic

attribute [local instance] beltDaySky

attribute [local instance] WindowErrors.Arch.nonzero

namespace SeedEstimates.ArchSlice

open OAI.AlgebraicGeometry.ZilberPink
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open ShearCalibration AnnularComparison
open Schanuel.ThermalPrice PriceChange PriceBounds
open scoped Grid

attribute [local instance] mask_full Sampling.full

open OperandSheets CostedLists PriceRows MarkedCatalogue
open OperandLetters PlacementMean RowLaws InternalSheets TraceCharts Topology
open MovingGates SignedSamples Pivot TraceRows

variable {B : Type} [Fintype B] {ι : B → Type} [∀ z, Finite (ι z)]
    {k J α η' : ℝ} (v : Moving ι k J α) (η : ℝ) (s : Program k η' J α)
    (n : ℕ) (M : Reg ℕ) (P : ℕ) [NeZero P] (d : ℕ → ℕ) [∀ i, NeZero (d i)]
    {R : Type} {m m' : Menu} (hm : v.prep.meal.menu = m) (hm' : s.prep.meal.menu = m')
    {t C ζ : ℝ} {r : R → List ℝ} (fit : Fits (Sum.elim (pairSites k m m') r) t)
    (F : SignalTerms.Tree R) (q : ℕ) (hc : 0 < C) (K : ℝ) (hz : 0 < ζ)
    (D : DigitLayout (v.page η n) M (scalarPage s n) (pairSites k m m') r)
    (hw : ((v.page η n).prod (M.prod (scalarPage s n))).Dyadic)
    (i : ℕ)


variable {v η s n M P d hm hm' fit F q hc K hz D hw i}
    {c₀ : RowLaws.Parameters} {hk : 2 ≤ k} {j N : ℕ} {cap δ : ℝ} {env : Envelope}

namespace BeltRows

variable (a : BeltRows v η s n M P d hm hm' fit F q hc K hz D hw i c₀ N hk j cap δ env)
    (units₀ : a.A → Air a.Y a.L (M i × scalarPage s n i))
    (ρ : a.A → Equiv.Perm v.Y)


open TorusLevels.PreparedPlan.DirectCommon

variable {C₁ : ℕ} (index : Fin C₁ ≃ a.A) (he : a.depth ∘ a.ξ = s.ℓ.e) (hs : a.S ∘ a.ξ = s.ℓ.S)
    {Sd : Type} {hall : Sd → MarkedSystems.Hall} {frames : ∀ x, MarkedCharts.SeedFrames (hall x)}
    {levels : Sd → ℕ}

set_option maxHeartbeats 400000 in
/-- The terminal units and the permutation do not change the ticket, its
central frame or its auxiliary columns. -/
def fixed_entry (l : Fin C₁)
    (r : HRead.Registered frames levels (v := v) (Y := a.Y)
      ⟨a.p (index l), a.b (index l)⟩) :
    OccurrenceTicket.Fixed frames levels (a.dayEntry units₀ ρ index l) := by
  exact OccurrenceTicket.of_table (a.dayEntry units₀ ρ index l)
    (dec := r.decEq) (fin := r.fintype) (cover := r.Q) r.table r.line r.ledger
    r.written r.chart r.tips r.fixed

set_option maxHeartbeats 400000 in
/-- A registered H order with the table of each raw reading at its own mark. -/
def registeredRows
    (records : ∀ z, HRead.Registered frames levels (v := v) (Y := a.Y) ⟨a.p z, a.b z⟩) :
    HOrder frames levels (a.dayOrder units₀ ρ index he hs) :=
  a.registeredOrder units₀ ρ index he hs fun l =>
    a.fixed_entry units₀ ρ index l (records (index l))

end BeltRows
end SeedEstimates.ArchSlice
end
end SectionConjecture.LogBound
