import SectionConjecture.LogBound.PriceChange.ChartBanks
import SectionConjecture.LogBound.PriceChange.ScalarPort

/-!
# The paired block at the issued port

Trwindow 209–221. Keep the moving sampling angle and the private
scalar angle on the same physical page.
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

local instance chartEvalSky : InterpolationSystem := recovery.sky

attribute [local instance] WindowErrors.Arch.nonzero

open LeafLinks HodgeBounds LeafPlacement LeafTemplates

open BoundaryCosts.Physical

open OAI.AlgebraicGeometry.ZilberPink
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Schanuel.ThermalPrice PriceChange PriceBounds PeriodBounds.ExactCosts Arith
open Flags.PhaseTests ScalarSteps
open scoped Grid

local instance chartEvalRecentering : GlobalRecentering := GlobalRecentering.holds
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
    {v : MarkedArray a ι w η J α e G M entry} {i : Request h d × Test}
    {r n N : ℕ} {X : Γ → ℝ} {β ξ : ℝ}

open Plant.Readings (count count_pos)
open WindowErrors Volume OperandTests
attribute [local instance] Operands.lattice Operands.book Operands.metric Operands.priced

open CostedLists PriceRows MarkedCatalogue Puiseux FullRows OperandSheets Groups

variable (s : Installation v i r n N X β ξ)
    {Y K : Type} [Fintype Y] [Field K] [NumberField K] {o : ℕ}

open LeafGates ArchOutput

variable (d₁ : ChartRoute v i Y K o)

/-- At a retained port the active pair and the scalar pair are
prescribed. Only the coordinates of one wire need to be compared
at a time. -/
def ChartPorts (l : ℕ) (j : Fin (count Γ m i))
    (p : Port Y K .arch) (σ : qbar →+* ℂ) : Prop :=
  let d := v.pairAt i j
  let f := s.φ j
  p.σ = σ.comp d₁.φ ∧ σ = d.moving.σ ∧
    (∀ t, p.z ∘ (d₁.q j).wire t = (d.moving.r t).palette
      (BoundaryCosts.angles f.u f.j (s.z, f.α s.z * f.τ (τ l)))) ∧
    d.scalar.ℓ.port d.scalar.place (BoundaryCosts.angles f.u' f.j' (s.z, f.θ)) =
      ⟨σ.comp d.scalar.φ, p.z ∘ d₁.χ j⟩

/-- The readings on a retained day, for any terminal gate evaluated
at the issued port of the marking. -/
def ChartReadsAt (l : ℕ) : Prop :=
  ∀ (u : s.Terminal Y K l) (j : Fin (count Γ m i))
      (p : Port Y K .arch) (σ : qbar →+* ℂ),
      s.ChartPorts d₁ l j p σ →
      AbsoluteGate p.σ p.z (u j) → (s.gate j).mat (τ l) = p.evalM (u j).val →
      (s.chartBlocks d₁ l u j).ReadAt p (s.gate j)

set_option maxHeartbeats 400000 in
/-- The two physical input readings feed the terminal evaluation
on the very same retained day. -/
theorem chartBlocks_eval (fixed : ∀ j x y,
    (s.φ j).u.shift x (s.φ j).j = (s.φ j).u.shift y (s.φ j).j) :
    ∀ᶠ l in U, s.ChartReadsAt d₁ l := by
  have retain {P : ℕ → Prop} (hp : ∀ᶠ t in a.c.pod.b.U, P t) : ∀ᶠ l in U, P (τ l) := by
    rw [a.filter] at hp
    exact ThermalSamples.days.mp hp
  have h := eventually_all.mpr fun j =>
    let w := v.pairAt i j
    retain (w.fullUnit_seed s.ha s.inner s.cal s.hb (s.φ j) s.z (s.hm j) (s.hm' j)
      (w.rates s.b.n) w.gateModulus (scalar_rates w.scalar w.fixed s.b.n) (s.D j) (fixed j))
  filter_upwards [h] with l hl
  intro u j p σ hport hu hG
  let q := d₁.q j
  let p₀ : Port Y qbar .arch := ⟨σ, p.z⟩
  refine (v.pairAt i j).chartUnits_eval s.ha s.inner s.cal s.hb (s.φ j) (s.D j)
    (s.hm j) (s.hm' j) (s.panel j).charts s.hs (s.day l j) q (d₁.χ j) d₁.φ (u j)
    (d₁.he j) (d₁.he' j) (d₁.covers j).1 (d₁.cover.inputs j) (d₁.covers j).2
    p σ p₀ ⟨hport.1, rfl, hport.2.2.2⟩ ?_ (s.gate j) hu hG
  exact ⟨(hl j).1 q.wire p₀ (q.axis true) (q.axis false) hport.2.1 hport.2.2.1
    (fun t => q.active t true), (hl j).2⟩

end
end SectionConjecture.LogBound.SeedEstimates.ArchSlice.MarkedArray.Installation
