import SectionConjecture.LogBound.PriceChange.Installation
import SectionConjecture.LogBound.PriceChange.ResetRef
import SectionConjecture.LogBound.PriceChange.HReset

/-!
# Reissuing the marked source on the nominated layout

Trmark 269–273 and trchoice 425–438. Use the given installation for the
calendar and the internal reference in each marking. Compile fresh prices
from the nominated digits and the corresponding final moving changes.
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

local instance resetSourceSky : InterpolationSystem := recovery.sky

attribute [local instance] WindowErrors.Arch.nonzero

open LeafLinks HodgeBounds LeafPlacement LeafTemplates

open BoundaryCosts.Physical

open OAI.AlgebraicGeometry.ZilberPink
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Schanuel.ThermalPrice PriceChange PriceBounds PeriodBounds.ExactCosts Arith
open Flags.PhaseTests ScalarSteps
open scoped Grid

local instance resetSourceRecentering : GlobalRecentering := GlobalRecentering.holds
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

namespace Installation

variable (s : Installation v i r n N X β ξ)

local notation "pair₀" => v.pairAt i
local notation "entry₀" => Plant.Readings.entry Γ m i
local notation "K₀" => RecoveryOrders.K (fest a.c.fuel.ink (melodies k η)) s.b.n

/-- Digits for the nominated axes of one marked pair, with the internal
joint reference carried to those axes at the last gate. -/
structure ResetDigits (j : Fin (count Γ m i)) where
  digits : DigitLayout (s.group.v j).X.toReg s.H.toReg (s.group.v j).Y.toReg
    (pairSites k s.m₀ s.m₁) (fun l => (s.u l).map (k * ·))
  ρ : Equiv.Perm ((pair₀) j).moving.Y
  points : digits.Matches (C := a.c.pod.C)
    (fun l => LeafPlacement.before (K₀) a.c.pod.C
      (atSlot ((pair₀) j).moving.prep.meal (same ((pair₀) j).moving.prep.meal (s.hm j)) l))
    (fun l => LeafPlacement.before
      (RecoveryOrders.K (fest a.c.fuel.ink (melodies k ((pair₀) j).η')) s.b.n) a.c.pod.C
      (atSlot ((pair₀) j).scalar.prep.meal (same ((pair₀) j).scalar.prep.meal (s.hm' j)) l))
    s.pick (run (R := Safe a.c.pod.C.mood) (X := Hall a.c.pod.C)
      (AdmissibleGate.perm (X := (s.group.v j).X) (Y := (s.group.v j).X)
        (fun l => ((pair₀) j).moving.activeReset η s.b.n l ρ) ⨷
        (idG : (s.group.v j).Y ⇝ (s.group.v j).Y)) (s.A j).ref)

set_option maxHeartbeats 400000 in
/-- Retain the installed split and scalar transport and use the replacement
digits throughout the issued motion and reference. -/
def resetPanel (input : ∀ j, s.ResetDigits j) (j : Fin (count Γ m i)) :
    Panel (s.group.v j) s.z (scaled_pair_fits s.p.fit s.positive) (.leaf s.pick)
      s.p.q s.p.hc s.p.K s.p.hz r s.hs ξ (X ((entry₀) j).1) (s.endpoint j) := by
  let : ∀ i, NeZero (Calendar.width s.orders r i) :=
    fun _ => ⟨(Calendar.positive s.orders).ne'⟩
  have ht := Calendar.tuned (w := a.c.pod.W.thermalScale) s.orders a.c.large one_pos r id
    (tendsto_id.mono_left a.c.free) (.of_forall (congrFun a.c.tick))
  have hr := mode_hasRate ht
    (.of_forall (congrFun (a.c.tick.trans (a.c.step.symm.trans s.d₀.step))))
  have hw := hr.warm (Calendar.dyadic s.orders r id)
  have hM := modes_ok a.c _ (mode_ok a.c ht) hw hr s.extra
  exact fixedResetPanel ((pair₀) j) s.ha s.inner s.cal s.hb (s.φ j) s.z (s.D j)
    (s.hm j) (s.hm' j) (scaled_pair_fits s.p.fit s.positive) s.p.q s.p.hc s.p.K s.p.hz
    s.d₀ s.hs s.hξ (s.A j) s.pick s.H (input j).digits
    (fun l => ((pair₀) j).moving.activeReset η s.b.n l (input j).ρ) (input j).points
    hM.1 hM.2.1 hM.2.2 (s.gate j) (s.jobs j s.b.n).1 (s.jobs j s.b.n).2
    (s.p.rate k s.positive) s.p.gates

variable (input : ∀ j, s.ResetDigits j) {N' : ℕ} (perm : Fin N' ≃ Fin N) (hn : 0 < N')

/-- Use the fresh prices in the unchanged issued order. -/
abbrev resetPrices : Operands.{1} N' :=
  Panel.prices (g := s.group) (D := fun j => X ((entry₀) j).1)
    (endpoint := s.endpoint) (s.resetPanel input) perm hn

set_option maxHeartbeats 400000 in
/-- The marked source on these prices, with the original lifts and
multiplicity and the common plan at the original strike. -/
def resetSource (he : Flags.rms s.endpoint ≤ 7 * ξ / 128 * PeriodBounds.signal k r) :
    {t : MarkedSource s.group r s.z X (s.resetPrices input perm hn) β ξ //
      (∀ x : Γ, (Finset.univ.filter (fun j => t.lift j = x)).card = m i.1 i.2) ∧
      (∀ l, t.index l = ((entry₀) (s.order (perm l)).1).1) ∧
      (⟨t.α, t.u, t.v⟩ : Σ α : Type, Term α × Term α) =
        let B := s.p.design s.pick
        ⟨B.α, B.pair.term (PeriodBounds.signal k r) false, B.pair.term (PeriodBounds.signal k r) true⟩} := by
  refine ⟨Panel.marked (g := s.group) (endpoint := s.endpoint) X (fun j => ((entry₀) j).1)
    (s.resetPanel input) perm hn s.hξ s.p.close he, fun x => Plant.index_card (m i.1 i.2) x,
    fun _ => rfl, ?_⟩
  exact congrArg (fun B : OperandLetters.Design =>
    (⟨B.α, B.pair.term (PeriodBounds.signal k r) false,
      B.pair.term (PeriodBounds.signal k r) true⟩ : Σ α : Type, Term α × Term α)) s.design_eq

end Installation

end
end SectionConjecture.LogBound.SeedEstimates.ArchSlice.MarkedArray
