import SectionConjecture.LogBound.PriceChange.ChartInputs
import SectionConjecture.LogBound.PriceChange.ResetBlocks

/-!
# Four physical readings at a reset H window

Trmean 190–222 and Proof-PrescribedRows §§3–4. Read the rounded pair
and its reverse at the arithmetic label of the same issued observation.
The full moving identification applies on the false side, next to the
scalar displacement. The true side has the identity last gate.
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

local instance resetWindowSky : InterpolationSystem := recovery.sky

attribute [local instance] WindowErrors.Arch.nonzero

open LeafLinks HodgeBounds LeafPlacement LeafTemplates

open BoundaryCosts.Physical

open OAI.AlgebraicGeometry.ZilberPink
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Schanuel.ThermalPrice PriceChange PriceBounds PeriodBounds.ExactCosts Arith
open Flags.PhaseTests ScalarSteps
open scoped Grid

local instance resetWindowRecentering : GlobalRecentering := GlobalRecentering.holds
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

open LeafGates ArchOutput SignedSamples RowLaws InternalSheets

variable {c : Parameters} (s : Installation v i r c.privateDim N X β ξ)
    {Y K : Type} [Fintype Y] [Field K] [NumberField K] {o : ℕ}

attribute [local instance] MarkedRows.fintype MarkedRows.field MarkedRows.number
attribute [local instance] GateBlock.fintype GateBlock.field GateBlock.number

variable (input : ∀ j, s.ResetDigits j) {N' : ℕ} (perm : Fin N' ≃ Fin N) (hn : 0 < N')
    (he : Flags.rms s.endpoint ≤ 7 * ξ / 128 * PeriodBounds.signal k r)

local notation "lift₀" => (fun j => Prod.fst (Plant.Readings.entry Γ m i j))

variable {ρ : Type} (l : ℕ) (x : PriceRows.Arch c (τ l) ρ)
    {M₀ δ y : ℝ} {E : Envelope}
    (b : ChartRoute v i Y K (c.ordinary + c.privateDim)) (u : s.Terminal Y K l)
    (last : GrowthBudget K b.p)
    (paid : (s.resetBanks input b l u perm last).Fits a.c.large (τ l) r
      (M₀ + δ / (units a.c.large (τ l) r).R) E)
    (p₀ : ℕ) [Fact p₀.Prime] (hδ : 0 < δ) (C₁ C₂ : ℝ) (hy : |y| ≤ M₀)
    (f : Fin N')

local notation "F₀" => gridRows (c := c) (paid.price false) p₀ hδ C₁ C₂ hy true
local notation "port₀" => issuedPort (F₀) x
local notation "rows₀" => (fun t => resetBlocks s input b l u (Prod.fst (labels (group s) perm t)))

set_option maxHeartbeats 400000 in
/-- Both signs and both orders of the actual issued window. The raw
strike is `signal k r * y` throughout. -/
def reset_observations : Prop :=
    Panel.Observations (g := s.group) (endpoint := s.endpoint)
      (l := r) (n := N') (β := β) (ε := ξ) (fit := scaled_pair_fits s.p.fit s.positive)
      (F := .leaf s.pick) (q := s.p.q) (hc := s.p.hc) (hz := s.p.hz) (K := s.p.K)
      (hs := s.hs) (z := s.z) (P₀ := c) (ρ := ρ) (b := τ l) (M := M₀) (δ := δ)
      (y := y) (E := E) (hk := a.c.large) (J := Y) (L := K) (depth := b.p)
      X (lift₀) (s.resetPanel input) perm hn s.hξ s.p.close he (s.day l) x b.φ b.S
      (s.chartPrice b l last)
      b.slot b.wind b.shift (rows₀) paid p₀ hδ C₁ C₂ hy f

set_option maxHeartbeats 400000 in
/-- Apply the retained readings to one marked window. The original slots,
the palette and both terminal matrices are read on the same day. -/
theorem reset_windows (reads : s.ResetReadsAt input b l)
    (hp : T l = (palette (F₀) x).1.2)
    (hx : x.2 = s.z) (hslot : s.AtChartSlots b x.1.1.2 x.1.2.1)
    (hu : ∀ j, AbsoluteGate (port₀).σ (port₀).z (u j))
    (hg : ∀ j, (s.gate j).mat (τ l) = (port₀).evalM (u j).val) :
    s.reset_observations input perm hn he l x b u last paid p₀ hδ C₁ C₂ hy f := by
  let j := (labels s.group perm f).1
  have hport : (port₀) = b.port x.1.2.1 x.2 x.1.1.2 := rfl
  have ports : s.ChartPorts b l j (port₀) x.1.1.2 := by
    rw [hport, hx]
    exact hslot.ports j l
  have hread := reads u j (port₀) x.1.1.2 ports (hu j) (hg j)
  exact Panel.marked_windows (g := s.group) (endpoint := s.endpoint)
    (l := r) (n := N') (β := β) (ε := ξ) (fit := scaled_pair_fits s.p.fit s.positive)
    (F := .leaf s.pick) (q := s.p.q) (hc := s.p.hc) (hz := s.p.hz) (K := s.p.K)
    (hs := s.hs) (z := s.z) (P₀ := c) (ρ := ρ) (b := τ l) (M := M₀) (δ := δ)
    (y := y) (E := E) (hk := a.c.large) (J := Y) (L := K) (depth := b.p)
    X (lift₀) (s.resetPanel input) perm hn s.hξ s.p.close he (s.day l) x b.φ b.S
    (s.chartPrice b l last) b.slot b.wind b.shift (rows₀) paid p₀ hδ C₁ C₂ hy f
    (a.bell_palette l (F₀) x hp) hread.1
    (s.reset_lastAt input b l u j (port₀) (hu j) (hg j))

end
end SectionConjecture.LogBound.SeedEstimates.ArchSlice.MarkedArray.Installation
