import SectionConjecture.LogBound.PriceChange.ArithmeticBanks
import SectionConjecture.LogBound.PriceChange.SelectedCharts

/-!
# The digit array at a fixed replica

Trchoice 371–425. Select every digit layout using the issued chart
and its link before the cast, disk, phase and terminal choices.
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

local instance layoutSky : InterpolationSystem := recovery.sky

attribute [local instance] WindowErrors.Arch.nonzero

open LeafLinks HodgeBounds LeafPlacement LeafTemplates

open BoundaryCosts.Physical

open OAI.AlgebraicGeometry.ZilberPink
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Schanuel.ThermalPrice PriceChange PriceBounds PeriodBounds.ExactCosts Arith
open Flags.PhaseTests ScalarSteps
open Grid (ScaleCap)
open scoped Grid

local instance layoutRecentering : GlobalRecentering := GlobalRecentering.holds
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
    (chart : ∀ j, FlagMetric.RayCharts (Y j))
    (depth : ∀ j, (chart j).depth = PairPlan.rayDepth s i.2)
    (ray : ∀ j, (chart j).ray a.c.fuel.A ScaleCap.l (time * ScaleCap.width) = y j)
    (href : ∀ j, let seed := (v.pairAt i j).seed ha inner
      (A j).ref = JointCast.warm (fest a.c.fuel.ink (melodies k η))
        (fest a.c.fuel.ink seed.M') seed.d seed.d' b.n
        (.perm (link j).e.toEquiv ((chart j).expr seed.J (time * ScaleCap.width))))


variable {R : Type} {u : R → List ℝ}
    (p : PairPlan input.moving input.scalar u E E β) (pick : R)
    (hp : u pick = input.widths s time J i.2 ())

set_option maxHeartbeats 400000 in
/-- The array at height `t` uses only the two preparations, the
prescribed restriction charts and the layout of the reference leaf. -/
def referenceDigits (t : ℕ) (j : Fin (count Γ m i)) :
    DigitLayout ((v.pairAt i j).moving.page η t) (transportModes a.c orders r extra).toReg
      (scalarPage (v.pairAt i j).scalar t) (pairSites k input.moving input.scalar)
      (fun z => (u z).map (k * ·)) := by
  let seed := (v.pairAt i j).seed ha inner
  have hk := zero_lt_one.trans (one_lt_two.trans_le a.c.large)
  exact (ray_layout hk (pageLen a.c.fuel.B t) (melodies k η t) (seed.M' t)
    (transportModes a.c orders r extra).toReg seed.d seed.d' (hm j) (hm' j)
    (link j).e.toEquiv (chart j) J time (depth j) (hl j) (hr j) p.fit pick hp).choose

private theorem height_eq {F : ℕ → Type*} (f : ∀ j, F j) {t t' : ℕ} (e : t = t') :
    HEq (f t) (f t') := by
  subst t'
  rfl

local notation "specified" => ofReference v ha inner i cal hb φ D order A jobs d₀ hs z hξ orders extra
  gate input hm hm' hl hr link chart depth ray href p pick hp

set_option maxHeartbeats 400000 in
/-- The installed charts retain this entire array in its initial order. -/
def HasReferenceDigits : Prop :=
  HEq (fun j => ((specified).inputs j).digits)
    (referenceDigits (r := r) v ha inner i orders extra input hm hm' hl hr link chart depth
      p pick hp (r + 3))

set_option maxHeartbeats 400000 in
/-- Only the cast height enters the digit assignment. -/
theorem ofReference_digits :
    HasReferenceDigits v ha inner i cal hb φ D order A jobs d₀ hs z hξ orders extra
      gate input hm hm' hl hr link chart depth ray href p pick hp :=
  height_eq (referenceDigits (r := r) v ha inner i orders extra input hm hm' hl hr link
    chart depth p pick hp) hb

end
end SectionConjecture.LogBound.SeedEstimates.ArchSlice.MarkedArray.Installation
