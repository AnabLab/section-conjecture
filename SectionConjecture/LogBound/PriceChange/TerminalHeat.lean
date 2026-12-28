import SectionConjecture.LogBound.PriceChange.HeatedPanel

/-!
# The heat bound with arbitrary installed terminal actions

Trchoice 371–425. The calendar and both dimensions use the actual
pair of jobs. No part of the temperature bound uses a scalar-only
last gate. One constant works over all bounded strikes on this panel.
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

local instance terminalHeatSky : InterpolationSystem := recovery.sky

attribute [local instance] WindowErrors.Arch.nonzero

open LeafLinks HodgeBounds LeafPlacement LeafTemplates

open BoundaryCosts.Physical



open OAI.AlgebraicGeometry.ZilberPink
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Schanuel.ThermalPrice PriceChange PriceBounds PeriodBounds.ExactCosts Arith
open Flags.PhaseTests ScalarSteps
open scoped Grid

local instance terminalHeatRecentering : GlobalRecentering := GlobalRecentering.holds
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
    {m₀ m₁ : Menu} {R : Type} {u : R → List ℝ} {t C ζ : ℝ}
    (fit : Fits (Sum.elim (pairSites k m₀ m₁) u) t)
    (q : ℕ) (hc : 0 < C) (K : ℝ) (hz : 0 < ζ)
    {R₀ : Roof qbar Set.univ} (d₀ : ThermalSamples.Companion R₀ a)
    (hs : 0 < PeriodBounds.signal k r)

open CostedLists PriceRows MarkedCatalogue OperandLetters

local instance terminalPanelPositive : NeZero (v.arrayGroup ha inner i cal hb φ D order).P :=
  inferInstanceAs (NeZero (a.priceBoard cal r).board.P)

variable {endpoint : Fin (count Γ m i) → ℝ} {z : UnitAddTorus (Fin n)} (pick : R)
    (panel : ∀ j : Fin (count Γ m i),
      PriceChange.Panel ((v.arrayGroup ha inner i cal hb φ D order).v j) z fit
      (.leaf pick) q hc K hz r hs ξ (X (Plant.Readings.entry Γ m i j).1) (endpoint j))
    {E E' : ℕ}
    (hE : ∀ j, (job (v.pairAt i j).moving.ℓ (v.pairAt i j).move.gates
      (v.pairAt i j).moving.prep (v.pairAt i j).moving.q J (v.pairAt i j).moving.t b.n).Form k b.n E)
    (hE' : ∀ j, (job (v.pairAt i j).scalar.ℓ (v.pairAt i j).scalar.gates
      (v.pairAt i j).scalar.prep (v.pairAt i j).scalar.q J (v.pairAt i j).scalar.t b.n).Form k b.n E')
    (modes : ∀ j, (panel j).j.M.HasRate 0)
    {N' : ℕ} (perm : Fin N' ≃ Fin N) (hn : 0 < N')
    {β : ℝ} (hξ : 0 < ξ) (close : ζ + C / √(2 ^ q) ≤ β)
    (he : Flags.rms endpoint ≤ 7 * ξ / 128 * PeriodBounds.signal k r)
    (p₀ : ℕ) (δ : ℝ)

local notation "dim₀" => (((1 + 2 ^ q) * (E + E') : ℕ) + 1 : ℝ)
local notation "lift₀" => (fun j => Prod.fst ((entries) j))
local notation "source₀" => Panel.marked (g := group₀) (endpoint := endpoint)
  (hs := hs) X lift₀ panel perm hn hξ close he
local notation "terms₀" => MarkedSource.roundedTerms (source₀)
  (Panel.marked_sealed_left (g := group₀) (endpoint := endpoint) X lift₀ panel perm hn hξ close he)
  (Panel.marked_sealed_right (g := group₀) (endpoint := endpoint) X lift₀ panel perm hn hξ close he)
  (Panel.marked_clip (g := group₀) (endpoint := endpoint) X lift₀ panel perm hn hξ close he) p₀ δ
local notation "run₀" => PassiveWindows.programs (terms₀) perm

include d₀ hE hE' modes in
set_option maxHeartbeats 400000 in
/-- Use the original two jobs to heat both directions at every slot. -/
theorem terminal_heat {N₀ : ℝ} (one : 1 ≤ N₀)
    (hl : ((pairDesign fit (.leaf pick) q hc K hz).pair.letters : ℝ) + 2 ≤ N₀)
    (ht : t ≤ k * N₀) (cutoff : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ f, ∀ y : ℝ, |y| ≤ cutoff →
      ((run₀) f).forward.HeatedAt a.c.large r dim₀ N₀ L (PeriodBounds.signal k r * y) ∧
      ((run₀) f).backward.HeatedAt a.c.large r dim₀ N₀ L (PeriodBounds.signal k r * y) := by
  refine eventually_all.mpr fun f => ?_
  let u₀ := PassiveWindows.labels (group₀) perm f
  let j := u₀.1
  let P := panel j
  let _ : ∀ l : ℕ, NeZero (((group₀).v j).w.m l) := ((group₀).v j).w.wide
  have hm : ((terms₀) j).A.OnCalendar a.c.large r dim₀ N₀ K := by
    refine ⟨fun l => congrFun a.c.tick l, ?_,
      fun l => ⟨_, P.charts.plain_leg hs l⟩, P.bounds.gates⟩
    have heat := seed_bank_bounds (a := a) (v := (v.pairAt i j).seed ha inner)
      (f := P.f) (j := P.j) (B := ⟨N₀, 0, 0, one, le_rfl⟩)
      ((v.pairAt i j).sampling ha inner) cal hb (φ j) (D j)
      P.charts hs d₀ hl ht (modes j) (η' := (v.pairAt i j).η') rfl (hE j) (hE' j)
    refine Filter.Eventually.filter_mono (le_of_eq (congrArg Ultrafilter.toFilter a.filter)) ?_
    exact ThermalSamples.days.mpr (heat.mono fun _ h => h.2)
  let prog := ((terms₀) j).program
  exact hm.both u₀.2 prog.T (prog.Q u₀.2) cutoff

end
end SectionConjecture.LogBound.SeedEstimates.ArchSlice.MarkedArray
