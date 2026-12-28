import SectionConjecture.LogBound.TorusLevels.IssuedDay
import SectionConjecture.LogBound.PriceChange.BeltPacket
import SectionConjecture.LogBound.PriceChange.IssuedSlotsBelt

/-!
# The issued H occurrences on the packet alphabet

Trchoice 371–425 and trsync 100–131. Read the actual moving family, chart
and scalar program of each row at the original mark. The field, trajectory
and resets agree with the bank registered for this level and day.
-/

set_option autoImplicit false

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

local instance beltDaySky : InterpolationSystem := recovery.sky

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

local notation "design₀" => pairDesign fit F q hc K hz
open Plant.Readings (packetOrder)

variable {B₁ C₁ : ℕ} (size : N = B₁ * P) (marks : B₁ = C₁) (index : Fin C₁ ≃ a.A)


/-- Keep the digit format and the original chart and coefficient types. -/
abbrev dayFormat : OccurrenceFormat where
  η := η
  n := n
  M := M
  day := i
  m := m
  m' := m'
  R := R
  r := r
  Y := a.Y
  L := a.L

/-- Read the two programs at the actual raw mark before the change of embedding. -/
def dayEntry (l : Fin C₁) : a.dayFormat.Entry k J α :=
  resetEntry (a.p (index l)).moving ((a.p (index l)).scalar s) hm hm' D hw (a.b (index l))
    a.ξ (units₀ (index l)) (ρ (index l))

set_option maxHeartbeats 400000 in
/-- The field covers the whole route. The order and depth of the scalar branch
refer to the issued scalar program, including its cusp coordinate. -/
def dayRoute (he : a.depth ∘ a.ξ = s.ℓ.e) (hs : a.S ∘ a.ξ = s.ℓ.S) :
    DayRoute a.dayFormat (a.dayEntry units₀ ρ index) where
  K := a.L
  φ := a.φ
  p := a.depth
  S := a.S
  depth := a.paid.depth
  x₀ := a.ax false
  y₀ := a.ξ false
  o := c₀.ordinary + c₀.privateDim
  slot := a.slot
  wind := a.wind
  shift := a.shift
  he l := a.order_eq (index l)
  hx l := congrArg (fun e => e false) (a.axis (index l))
  he' _ := he
  hd' _ := hs
  hy _ := rfl
  covers l := ⟨a.routes (index l), a.cover, a.inputs (index l)⟩

/-- Format, both programs at every issued mark, and the actual chart route,
in the numbering of the packet before taking a reading. -/
def dayOrder (he : a.depth ∘ a.ξ = s.ℓ.e) (hs : a.S ∘ a.ξ = s.ℓ.S) :
    Σ F₀ : OccurrenceFormat, Σ x : Fin C₁ → F₀.Entry k J α, DayRoute F₀ x :=
  ⟨a.dayFormat, a.dayEntry units₀ ρ index, a.dayRoute units₀ ρ index he hs⟩

set_option maxHeartbeats 400000 in
/-- This is the original bank on the packet order, with both final actions. -/
theorem dayEntry_banks
    (first : ∀ f, index (packetOrder size marks f).1 = (a.order f).1)
    (second : ∀ f, (packetOrder size marks f).2 = (a.order f).2) :
    ResetEntry.banks P d fit F q hc K hz a.φ a.S a.last a.slot a.wind a.shift
      (packetOrder size marks) (a.dayEntry units₀ ρ index) = a.resetRaw units₀ ρ :=
  a.onPacket_eq units₀ ρ size marks index first second

variable {Δ : Type} {layout : RoleSlots.Slots Δ c₀.ordinary c₀.privateDim}
    {wind : RoleSlots.Arc Δ → ℕ+} {shift : RoleSlots.Arc Δ → Circle}
    {ord : RoleSlots.Orders} {dep : RoleSlots.Depths} {σ : ℝ}

set_option maxHeartbeats 400000 in
/-- The reading of this row at the sample uses the two depths of the issued
branch. The phase is the one on the chart, including on repeated visits. -/
def dayRead (view : a.RoleView layout wind shift ord dep σ) (τ : qbar →+* ℂ)
    (l : Fin C₁) (ψ : a.Y → Circle)
    (order : a.depth (a.ax false) = (a.p (index l)).ℓ.d) :
    ReadAt (a.dayEntry units₀ ρ index l) (issuedBranch τ ord dep k σ) a.S where
  hd := view.moving_data.2.1.symm.trans order
  W t := a.S ∘ (a.b (index l)).wire t
  hW t b := by
    refine (congrArg a.S (((a.b (index l)).active t b).trans
      (congrArg (fun e : Bool ↪ a.Y => e b) (a.axis (index l))))).trans ?_
    cases b
    · exact view.moving_data.2.2.2
    · exact view.moving_data.2.2.1
  phase t := ψ ∘ (a.b (index l)).wire t
  ψ := ψ
  hS _ := rfl
  hψ _ _ _ := rfl

/-- At the H slot, even the two active phases are taken from the issued
chart. This is the full phase equation for the observed ticket table. -/
theorem dayRead_phases (view : a.RoleView layout wind shift ord dep σ) (τ : qbar →+* ℂ)
    (l : Fin C₁) (ψ : a.Y → Circle)
    (order : a.depth (a.ax false) = (a.p (index l)).ℓ.d) :
    let x := a.dayEntry units₀ ρ index l
    let rd := a.dayRead units₀ ρ index view τ l ψ order
    ∀ t u, rd.phase t u = rd.ψ (x.chart.wire t u) :=
  fun _ _ => rfl

set_option maxHeartbeats 400000 in
/-- Every occurrence has the same two invoices even though the raw tickets
and the evaluation of each program can differ. -/
def dayBills {vT : TourFormats} {h d₀ : ℕ} {bd : Scales.Band} {δ₀ Bc L₀ : ℝ}
    {hδ : 0 < δ₀} {hB : 0 ≤ Bc} {Rv : vT.Reservation h d₀ bd hδ hB L₀}
    {sF : ScalarFormats} (p : TourFormats.ScalarBills Rv sF) (bill : vT.Z × sF.Z)
    (mv : v.budget.invoice.recipe = (Rv.bill bill.1).invoice.recipe)
    (hmv : v.budget.invoice.budget ≤ (Rv.bill bill.1).invoice.budget)
    (sc : s.budget.invoice.recipe = (p.bill bill.2).invoice.recipe)
    (hsc : s.budget.invoice.budget ≤ (p.bill bill.2).invoice.budget)
    (hm₀ : v.t ≤ 0) (hs₀ : s.t ≤ 0) :
    DayBills (a.dayEntry units₀ ρ index) p where
  bill := bill
  moving_bill _ := ⟨mv, hmv⟩
  scalar_bill _ := ⟨sc, hsc⟩
  probes _ := ⟨hm₀, hs₀⟩

end BeltRows
end SeedEstimates.ArchSlice
end
end SectionConjecture.LogBound
