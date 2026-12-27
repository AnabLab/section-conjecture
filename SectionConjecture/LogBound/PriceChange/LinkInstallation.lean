import SectionConjecture.LogBound.PriceChange.RayLayout
import SectionConjecture.LogBound.PriceChange.Installation
import SectionConjecture.LogBound.PriceChange.FinitePairs
import SectionConjecture.LogBound.PriceChange.ArrayReference

/-!
# Installing the finite plan at the paid links

Trcal 153–189 and trmark 269–273. At the chosen depth every
marking displays the widths assigned to this test at scale one,
multiplied by the physical scale. The plan and reference position
survive unchanged in the installed panel.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.MarkedArray.Installation

noncomputable section

open Filter OAI.Analysis.Harmonic
open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit CAT Window
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost Construction JointPlan Flags
open VolumeComparison HodgeBounds.DiagramBounds
open ProductDisks BoundaryCosts HodgeBounds
open ArchProducts FinitePanels PassiveWindows Schanuel.Pairing
open scoped Alphabet Classical

local instance linkSky : InterpolationSystem := recovery.sky

attribute [local instance] WindowErrors.Arch.nonzero

open LeafLinks HodgeBounds LeafPlacement LeafTemplates

open BoundaryCosts.Physical

open OAI.AlgebraicGeometry.ZilberPink
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Schanuel.ThermalPrice PriceChange PriceBounds PeriodBounds.ExactCosts Arith
open Flags.PhaseTests ScalarSteps
open scoped Grid

local instance linkRecentering : GlobalRecentering := GlobalRecentering.holds
attribute [local instance] mask_full Sampling.full Arena.Facts.holds

variable {Z : Type} {B : Z → Type} [∀ z, Fintype (B z)]
    {k η J α G : ℝ} {w : Regime} {U : Ultrafilter ℕ} {τ : ℕ → ℕ}
    {T : ∀ i, Thermal (VolumeComparison.tick (τ i))}
    {h d : ℕ} {Γ : Type} [Fintype Γ] [Nonempty Γ] {m : Request h d → Test → ℕ+}
    {a : ThermalSamples.Sample k U τ T} [a.c.fuel.Policy]
    [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]
    {ι : ∀ z, B z → Type} [∀ z b, Finite (ι z b)]
    {e : Request h d → Test → ℝ} {M : Z → ℕ}
    {entry : ∀ ν j, Γ → Fin (m ν j) → Z}
    (v : MarkedArray a ι w η J α e G M entry)
    (ha : 0 < α)
    (inner : ∀ β ≤ w.βmax, ∀ z : ℂ, ‖z‖ ≤ Real.exp (-w.C * k) → z ∈ specDom (k ^ β))
    (i : Request h d × Test)

open Plant.Readings (count)

variable {r n : ℕ} (cal : WindowCalendar w k (e i.1 i.2))
    {b : (fest a.c.fuel.ink (melodies k η)).Cast} (hb : b.n = r + 3)
    (φ : Fin (count Γ m i) → Phases n)
    (D : ∀ j, ((v.pairAt i j).seed ha inner).Disk b)
    {N : ℕ} (order : Fin N ≃ Fin (count Γ m i) × Fin (a.priceBoard cal r).board.P)

variable {X : Γ → ℝ} {ξ : ℝ}
    (A : ∀ j, Installed ((v.arrayGroup ha inner i cal hb φ D order).v j)
      r ξ (X (Plant.Readings.entry Γ m i j).1))
    {E : ℕ} {β : ℝ} (jobs : v.JobsWithin i E)
    {R₀ : Roof qbar Set.univ} (d₀ : ThermalSamples.Companion R₀ a)
    (hs : 0 < PeriodBounds.signal k r)
    (z : UnitAddTorus (Fin n)) (hξ : 0 < ξ)
    {L : ℕ} (orders : SharedOrders k L) (extra : ℕ)
    (gate :
      let H := transportModes a.c orders r extra
      ∀ j, H.post ◇ ((v.arrayGroup ha inner i cal hb φ D order).v j).Y.post ⇝
        H.post ◇ ((v.arrayGroup ha inner i cal hb φ D order).v j).Y.post)

variable (input : PairPlan.Input)
    (hm : ∀ j, (v.pairAt i j).moving.prep.meal.menu = input.moving)
    (hm' : ∀ j, (v.pairAt i j).scalar.prep.meal.menu = input.scalar)
    (hl : ∀ j, (v.pairAt i j).moving.prep.anc.form = input.left)
    (hr : ∀ j, (v.pairAt i j).scalar.prep.anc.form = input.right)
    {s time : ℕ} {Y : Fin (count Γ m i) → Type} [∀ j, PeriodBounds.Alphabet (Y j)]
    [∀ j, AddCommGroup (Y j)] {x y : ∀ j, a.c.fuel.A (Y j)}
    (link : ∀ j, Link ((v.pairAt i j).seed ha inner) (x j) ξ)
    (ray : ∀ j, ProbeReadings.AtDepth (PairPlan.rayDepth s i.2) time (y j))
    (href : ∀ j, let seed := (v.pairAt i j).seed ha inner
      (A j).ref = JointCast.warm (fest a.c.fuel.ink (melodies k η))
        (fest a.c.fuel.ink seed.M') seed.d seed.d' b.n ((link j).test (ray j)).expr)

/-- Install externally prescribed coordinates at every marking.
The point equations are checked at the selected sample. -/
def ofDigits {R : Type} {u : R → List ℝ}
    (p : PairPlan input.moving input.scalar u E E β) (pick : R)
    (inputs : ∀ j, PanelDigits (v.pairAt i j) ha inner cal hb (φ j) (D j)
      (hm j) (hm' j) (fun l => (u l).map (k * ·)) pick
      (transportModes a.c orders r extra) (A j)) :
    Installation v i r n N X β ξ where
  ha := ha
  inner := inner
  cal := cal
  b := b
  hb := hb
  φ := φ
  D := D
  order := order
  A := A
  m₀ := input.moving
  m₁ := input.scalar
  R := R
  u := u
  E := E
  p := p
  jobs := jobs
  roof := R₀
  d₀ := d₀
  hs := hs
  z := z
  hξ := hξ
  hm := hm
  hm' := hm'
  pick := pick
  L := L
  orders := orders
  extra := extra
  inputs := inputs
  gate := gate

/-- Install the prescribed plan with the actual marked references.
Only the chosen leaf is constrained by the list of the present test. -/
def ofLink {R : Type} {u : R → List ℝ}
    (p : PairPlan input.moving input.scalar u E E β) (pick : R)
    (hp : u pick = input.widths s time J i.2 ()) :
    Installation v i r n N X β ξ := by
  refine ofDigits v ha inner i cal hb φ D order A jobs d₀ hs z hξ orders extra gate
    input hm hm' p pick fun j => ?_
  let seed := (v.pairAt i j).seed ha inner
  have hk := zero_lt_one.trans (one_lt_two.trans_le a.c.large)
  let layouts := ray_layout hk (pageLen a.c.fuel.B b.n) (melodies k η b.n) (seed.M' b.n)
    (transportModes a.c orders r extra).toReg seed.d seed.d' (hm j) (hm' j)
    (link j).e.toEquiv (ray j).choose J time (ray j).choose_spec.1 (hl j) (hr j) p.fit pick hp
  refine ⟨layouts.choose, ?_⟩
  apply DigitLayout.Represents.testAt (link j) (ray j).choose (ray j).choose_spec.2
    b.n (hm j) (hm' j) layouts.choose_spec
  rw [link_testAt_expr, ← link_reference_expr (link j) (ray j)]
  exact href j

local notation "install₀" => ofLink v ha inner i cal hb φ D order A jobs d₀ hs z hξ orders extra
  gate input hm hm' hl hr link ray href

variable {other : PairPlan.Input}

/-- The selected ordinary leaf reads the corresponding position of
the shared four-way instruction. -/
theorem ofLink_design_ordinary (o : input.Main s time J E β) (arc : other.Arc s time J E β)
    (ht : i.2 ≠ .H) :
    (install₀ o ⟨i.2, ht⟩ rfl).design = (PairPlan.five o arc).reading i.2 :=
  (design_eq _).trans (PairPlan.ordinary o arc ⟨i.2, ht⟩).symm

/-- H uses the sole reference digit list of its separate preparation. -/
theorem ofLink_design_H (o : other.Main s time J E β) (arc : input.Arc s time J E β)
    (ht : i.2 = .H) :
    (install₀ arc () (by rw [ht])).design = (PairPlan.five o arc).reading i.2 :=
  (design_eq _).trans (congrArg (PairPlan.five o arc).reading ht.symm)

end
end SectionConjecture.LogBound.SeedEstimates.ArchSlice.MarkedArray.Installation
