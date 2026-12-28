import SectionConjecture.LogBound.PriceChange.ArrayEval
import SectionConjecture.LogBound.PriceChange.ArrayRouting

/-!
# The bank before choosing a strike

Trwindow 209–221. Use the angles of the ordinary point on all
passive slots and the same private point on both preparations.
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

local instance portsSky : InterpolationSystem := recovery.sky

attribute [local instance] WindowErrors.Arch.nonzero

open LeafLinks HodgeBounds LeafPlacement LeafTemplates

open BoundaryCosts.Physical

open OAI.AlgebraicGeometry.ZilberPink
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Schanuel.ThermalPrice PriceChange PriceBounds PeriodBounds.ExactCosts Arith
open Flags.PhaseTests ScalarSteps
open scoped Grid

local instance portsRecentering : GlobalRecentering := GlobalRecentering.holds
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
    {K : Type} [Field K] [NumberField K] {o : ℕ}

open LeafGates ArchOutput

variable (slots : v.Slots i o n) (profile : v.CommonCusps i)
    (φ : K →+* qbar) (cover : v.FieldCover i φ)
    (σ : qbar →+* ℂ) (x : UnitAddTorus (Fin o))

local notation "route" => MarkedArray.routing v i φ cover profile slots

/-- All the original passive slots, before varying the private point.
The phase family of the installation must use the same ordinary angles. -/
structure AtSlots (s : Installation v i r n N X β ξ) (slots : v.Slots i o n)
    (σ : qbar →+* ℂ) (x : UnitAddTorus (Fin o)) : Prop where
  phases : s.φ = v.phases i slots x
  moving : ∀ j, (v.pairAt i j).moving.σ = σ
  scalar : ∀ j, (v.pairAt i j).scalar.place = σ.comp (v.pairAt i j).scalar.φ
  passive : ∀ j t (u : (v.pairAt i j).moving.Passive t),
    ((v.pairAt i j).moving.r t).phase u.val = slots.read x ⟨j, some ⟨t, u⟩⟩

variable (hslot : s.AtSlots slots σ x)

include hslot

set_option maxHeartbeats 400000 in
/-- The same bank port reads the two input preparations at every
marking and every retained observation. -/
theorem at_slots (l : ℕ) (j : Fin (count Γ m i)) :
    s.Ports (route) l j (v.bankPort i slots profile φ σ x s.z) σ := by
  unfold Ports
  rw [hslot.phases]
  exact v.bankPort_reads i slots profile φ σ x s.z j (τ l) (hslot.moving j)
    (hslot.scalar j) (hslot.passive j)

set_option maxHeartbeats 400000 in
/-- Vary the terminal unit after fixing the common event. -/
theorem slot_readings :
    ∀ᶠ l in U, ∀ (u : s.Terminal (v.layout i) K l) (j : Fin (count Γ m i)),
      let p := v.bankPort i slots profile φ σ x s.z
      AbsoluteGate p.σ p.z (u j) → (s.gate j).mat (τ l) = p.evalM (u j).val →
      (s.blocks (route) l u j).ReadAt p (s.gate j) := by
  have read := s.blocks_eval (route) (by rw [hslot.phases]; exact v.phases_fixed i slots x)
  filter_upwards [read] with l hl
  intro u j
  exact hl u j _ σ (s.at_slots slots profile φ cover σ x hslot l j)


end
end SectionConjecture.LogBound.SeedEstimates.ArchSlice.MarkedArray.Installation
