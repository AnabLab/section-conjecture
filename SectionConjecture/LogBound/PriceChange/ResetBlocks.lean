import SectionConjecture.LogBound.PriceChange.ChartEval
import SectionConjecture.LogBound.PriceChange.PhysicalReset
import SectionConjecture.LogBound.PriceChange.ResetSource

/-!
# The H output change on the actual chart blocks

Trmean 23–35 and 190–222. The digit layout belongs to the nominated
reference. Read the sampled and scalar motions on those same digits.
The output is changed only on the first operand, independently of
frequency and trivially on the amplifier copies.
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

local instance resetBlocksSky : InterpolationSystem := recovery.sky

attribute [local instance] WindowErrors.Arch.nonzero

open LeafLinks HodgeBounds LeafPlacement LeafTemplates

open BoundaryCosts.Physical

open OAI.AlgebraicGeometry.ZilberPink
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Schanuel.ThermalPrice PriceChange PriceBounds PeriodBounds.ExactCosts Arith
open Flags.PhaseTests ScalarSteps
open scoped Grid

local instance resetBlocksRecentering : GlobalRecentering := GlobalRecentering.holds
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

variable (input : ∀ j, s.ResetDigits j) (b : ChartRoute v i Y K o)

/-- Extend the internal-to-nominated identification on each active
replica of this moving page. -/
def resetChange (j : Fin (count Γ m i)) : ∀ t, Equiv.Perm ((s.group.v j).X t) :=
  fun t => (v.pairAt i j).moving.activeReset η s.b.n t (input j).ρ

set_option maxHeartbeats 400000 in
/-- The two terminal gates after moving the inverse reference change
to the other side of the comparison. -/
theorem resetPanel_last (j : Fin (count Γ m i)) :
    let post := MatrixIso.perm (X := (s.group.v j).X.post) (Y := (s.group.v j).X.post)
      (s.resetChange input j)
    (s.resetPanel input j).T =
      fun d => if d then idG else (post ⨷ s.gate j) ⨷ idG := rfl

set_option maxHeartbeats 400000 in
/-- Keep the ordinary paired motion on the actual nominated digits
before setting the two last units. -/
def resetBase (l : ℕ) (u : s.Terminal Y K l) (j : Fin (count Γ m i)) :
    Columns.Charts.Units (s.resetPanel input j).charts s.hs (s.day l j) Y K :=
  (v.pairAt i j).chartUnits s.ha s.inner s.cal s.hb (s.φ j) (s.D j)
    (s.hm j) (s.hm' j) (s.resetPanel input j).charts s.hs (s.day l j)
    (b.q j) (b.χ j) b.φ (u j)

set_option maxHeartbeats 400000 in
/-- Install the actual final units, retaining the whole motion and
the port order of this marking. -/
def resetBlocks (l : ℕ) (u : s.Terminal Y K l) (j : Fin (count Γ m i)) :
    Columns.Charts.Units (s.resetPanel input j).charts s.hs (s.day l j) Y K :=
  { s.resetBase input b l u j with
    last := (s.resetPanel input j).charts.panelReset s.hs (s.day l j)
      (s.resetChange input j) (u j) }

set_option maxHeartbeats 400000 in
/-- Rows in the original order, with one physical bank per observation. -/
def resetBanks (l : ℕ) (u : s.Terminal Y K l) {N' : ℕ} (perm : Fin N' ≃ Fin N)
    (last : GrowthBudget K b.p) : Banks s.design N' o :=
  physicalBanks (g := s.group) (p := fun j => (s.resetPanel input j).f)
    (j := fun j => (s.resetPanel input j).j) (fun j => (s.resetPanel input j).charts) s.hs
    perm (s.day l) b.φ b.S (s.chartPrice b l last) b.slot b.wind b.shift
    (fun f => s.resetBlocks input b l u (labels s.group perm f).1)

set_option maxHeartbeats 400000 in
/-- The actual last units on the full belt at the selected port.
Both the inserted Taylor modes and the amplifier copies are present. -/
theorem reset_lastAt (l : ℕ) (u : s.Terminal Y K l) (j : Fin (count Γ m i))
    (p : Port Y K .arch) (hu : AbsoluteGate p.σ p.z (u j))
    (hg : (s.gate j).mat (τ l) = p.evalM (u j).val) :
    ∀ d, LastAt (W := (s.group.v j).F.W) (X := (s.resetPanel input j).j.register)
      (k := s.day l j) (n := s.group.P * (s.group.v j).w.m (s.day l j))
      p ((s.resetPanel input j).charts.leg s.hs (s.day l j))
      ((s.resetPanel input j).T d) ((s.resetBlocks input b l u j).last d) := by
  rw [s.resetPanel_last input j]
  exact (s.resetPanel input j).charts.panelReset_eval s.hs (s.day l j)
    (s.resetChange input j) (u j) p (s.gate j) hu hg

set_option maxHeartbeats 400000 in
/-- Read the two pre-gate inputs on the nominated digit panels at the
issued port. The motion component is used unchanged in the final banks. -/
def ResetReadsAt (l : ℕ) : Prop :=
  ∀ (u : s.Terminal Y K l) (j : Fin (count Γ m i))
      (p : Port Y K .arch) (σ : qbar →+* ℂ),
      s.ChartPorts b l j p σ →
      AbsoluteGate p.σ p.z (u j) → (s.gate j).mat (τ l) = p.evalM (u j).val →
      (s.resetBase input b l u j).ReadAt p (s.gate j)

set_option maxHeartbeats 400000 in
/-- Retain one set of days before evaluating any terminal unit. -/
theorem resetBase_eval (fixed : ∀ j x y,
    (s.φ j).u.shift x (s.φ j).j = (s.φ j).u.shift y (s.φ j).j) :
    ∀ᶠ l in U, s.ResetReadsAt input b l := by
  have retain {P : ℕ → Prop} (hp : ∀ᶠ t in a.c.pod.b.U, P t) : ∀ᶠ l in U, P (τ l) := by
    rw [a.filter] at hp
    exact ThermalSamples.days.mp hp
  have h := eventually_all.mpr fun j =>
    let w := v.pairAt i j
    retain (w.fullUnit_seed s.ha s.inner s.cal s.hb (s.φ j) s.z (s.hm j) (s.hm' j)
      (w.rates s.b.n) w.gateModulus (scalar_rates w.scalar w.fixed s.b.n) (s.D j) (fixed j))
  filter_upwards [h] with l hl
  intro u j p σ hport hu hG
  let q := b.q j
  let p₀ : Port Y qbar .arch := ⟨σ, p.z⟩
  refine (v.pairAt i j).chartUnits_eval s.ha s.inner s.cal s.hb (s.φ j) (s.D j)
    (s.hm j) (s.hm' j) (s.resetPanel input j).charts s.hs (s.day l j) q (b.χ j) b.φ (u j)
    (b.he j) (b.he' j) (b.covers j).1 (b.cover.inputs j) (b.covers j).2
    p σ p₀ ⟨hport.1, rfl, hport.2.2.2⟩ ?_ (s.gate j) hu hG
  exact ⟨(hl j).1 q.wire p₀ (q.axis true) (q.axis false) hport.2.1 hport.2.2.1
    (fun t => q.active t true), (hl j).2⟩

end
end SectionConjecture.LogBound.SeedEstimates.ArchSlice.MarkedArray.Installation
