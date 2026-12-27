import SectionConjecture.LogBound.PriceChange.ArrayDesign
import SectionConjecture.LogBound.PriceChange.JointFive

/-!
# The marked source in the prescribed arithmetic order

Trmark 269–273 and trchoice 425–438. Count the lifts before
repeating the measurements over copies.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.MarkedArray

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

local instance arraySourceSky : InterpolationSystem := recovery.sky

attribute [local instance] WindowErrors.Arch.nonzero

open LeafLinks HodgeBounds LeafPlacement LeafTemplates

open BoundaryCosts.Physical

open OAI.AlgebraicGeometry.ZilberPink
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Schanuel.ThermalPrice PriceChange PriceBounds PeriodBounds.ExactCosts Arith
open Flags.PhaseTests ScalarSteps
open scoped Grid

local instance sourceRecentering : GlobalRecentering := GlobalRecentering.holds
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

open Plant.Readings (count count_pos)

local notation "entries" => Plant.Readings.entry Γ m i

variable {r n : ℕ} (cal : WindowCalendar w k (e i.1 i.2))
    {b : (fest a.c.fuel.ink (melodies k η)).Cast} (hb : b.n = r + 3)
    (φ : Fin (count Γ m i) → Phases n)
    (D : ∀ j, ((v.pairAt i j).seed ha inner).Disk b)
    {N : ℕ} (order : Fin N ≃ Fin (count Γ m i) × Fin (a.priceBoard cal r).board.P)

local notation "group₀" => arrayGroup v ha inner i cal hb φ D order

variable {X : Γ → ℝ} {ξ : ℝ}
    (A : ∀ j, Installed ((v.arrayGroup ha inner i cal hb φ D order).v j)
      r ξ (X (Plant.Readings.entry Γ m i j).1))
    {m₀ m₁ : Menu} {R : Type} {u : R → List ℝ} {E : ℕ} {β : ℝ}
    (p : PairPlan m₀ m₁ u E E β) (jobs : v.JobsWithin i E)
    {R₀ : Roof qbar Set.univ} (d₀ : ThermalSamples.Companion R₀ a)
    (hs : 0 < PeriodBounds.signal k r)

    (z : UnitAddTorus (Fin n)) (hξ : 0 < ξ)
    (hm : ∀ j, (v.pairAt i j).moving.prep.meal.menu = m₀)
    (hm' : ∀ j, (v.pairAt i j).scalar.prep.meal.menu = m₁)
    (pick : R) {L : ℕ} (orders : SharedOrders k L) (extra : ℕ)
    (inputs : ∀ j, PanelDigits (v.pairAt i j) ha inner cal hb (φ j) (D j)
      (hm j) (hm' j) (fun l => (u l).map (k * ·)) pick
      (transportModes a.c orders r extra) (A j))

local notation "hk₀" => zero_lt_one.trans (one_lt_two.trans_le a.c.large)
local notation "panels" => arrayPanels v ha inner i cal hb φ D order A
  (scaled_pair_fits p.fit hk₀) p.q p.hc p.K p.hz d₀ hs z hξ hm hm' pick orders extra inputs
  (fun j => And.left (jobs j b.n)) (fun j => And.right (jobs j b.n)) (p.rate k hk₀) p.gates

open WindowErrors Volume OperandTests
attribute [local instance] Operands.lattice Operands.book Operands.metric Operands.priced

set_option maxHeartbeats 400000 in
/-- Construct the marked source of one test, using the prescribed
reference position on the shared pair of menus. The two actual terms
are the ones fixed at scale one, with the strike at the chosen scale.
The counts and indices are those before repeating over copies. -/
def arraySource {N' : ℕ} (perm : Fin N' ≃ Fin N) (hn : 0 < N') :
    letI : NeZero (group₀).P := inferInstanceAs (NeZero (a.priceBoard cal r).board.P)
    let H := transportModes a.c orders r extra
    ∀ g : ∀ j, H.post ◇ ((group₀).v j).Y.post ⇝ H.post ◇ ((group₀).v j).Y.post,
      let endpoint := fun j => displacement (A j) H (g j)
      let op := Panel.prices (g := group₀) (D := fun j => X ((entries) j).1)
        (endpoint := endpoint) ((panels) g) perm hn
      Flags.rms endpoint ≤ (7 * ξ / 128) * PeriodBounds.signal k r →
        {s : MarkedSource (group₀) r z X op β ξ //
          (∀ x : Γ, (Finset.univ.filter (fun j => s.lift j = x)).card = m i.1 i.2) ∧
          (∀ l, s.index l = ((entries) (order (perm l)).1).1) ∧
          (⟨s.α, s.u, s.v⟩ : Σ α : Type, Term α × Term α) =
            let B := p.design pick
            ⟨B.α, B.pair.term (PeriodBounds.signal k r) false,
              B.pair.term (PeriodBounds.signal k r) true⟩} := by
  intro H g endpoint op h
  letI : NeZero (group₀).P := inferInstanceAs (NeZero (a.priceBoard cal r).board.P)
  refine ⟨Panel.marked (g := group₀) (endpoint := endpoint) X (fun j => ((entries) j).1)
    ((panels) g) perm hn hξ p.close h, fun x => Plant.index_card (m i.1 i.2) x,
    fun _ => rfl, ?_⟩
  exact congrArg (fun B : OperandLetters.Design =>
    (⟨B.α, B.pair.term (PeriodBounds.signal k r) false,
      B.pair.term (PeriodBounds.signal k r) true⟩ : Σ α : Type, Term α × Term α))
    (p.scaled hk₀ pick)


end
end SectionConjecture.LogBound.SeedEstimates.ArchSlice.MarkedArray
