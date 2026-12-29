import SectionConjecture.LogBound.PriceChange.ArraySource
import SectionConjecture.LogBound.PriceChange.ArrayReadings
import SectionConjecture.LogBound.PriceChange.ArrayBank

/-!
# A planned test on all markings of one cast

Trmark 269–273 and trchoice 425–438. Retain the data determining
the groups and the charts through the passage to arithmetic prices.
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

local instance installedSky : InterpolationSystem := recovery.sky

attribute [local instance] WindowErrors.Arch.nonzero

open LeafLinks HodgeBounds LeafPlacement LeafTemplates

open BoundaryCosts.Physical

open OAI.AlgebraicGeometry.ZilberPink
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Schanuel.ThermalPrice PriceChange PriceBounds PeriodBounds.ExactCosts Arith
open Flags.PhaseTests ScalarSteps
open scoped Grid

local instance installRecentering : GlobalRecentering := GlobalRecentering.holds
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

/-- One installed test of the array. The format, calibration and
digit plan are shared by all markings. Each individual marking has
a terminal action on its own transport modes. -/
structure Installation (v : MarkedArray a ι w η J α e G M entry)
    (i : Request h d × Test) (r n N : ℕ) (X : Γ → ℝ) (β ξ : ℝ) where
  ha : 0 < α
  inner : ∀ γ ≤ w.βmax, ∀ z : ℂ, ‖z‖ ≤ Real.exp (-w.C * k) → z ∈ specDom (k ^ γ)
  cal : WindowCalendar w k (e i.1 i.2)
  b : (fest a.c.fuel.ink (melodies k η)).Cast
  hb : b.n = r + 3
  φ : Fin (count Γ m i) → Phases n
  D : ∀ j, ((v.pairAt i j).seed ha inner).Disk b
  order : Fin N ≃ Fin (count Γ m i) × Fin (a.priceBoard cal r).board.P
  A : ∀ j, Installed ((v.arrayGroup ha inner i cal hb φ D order).v j)
    r ξ (X (Plant.Readings.entry Γ m i j).1)
  m₀ : Menu
  m₁ : Menu
  R : Type
  u : R → List ℝ
  E : ℕ
  p : PairPlan m₀ m₁ u E E β
  jobs : v.JobsWithin i E
  roof : Roof qbar Set.univ
  d₀ : ThermalSamples.Companion roof a
  hs : 0 < PeriodBounds.signal k r
  z : UnitAddTorus (Fin n)
  hξ : 0 < ξ
  hm : ∀ j, (v.pairAt i j).moving.prep.meal.menu = m₀
  hm' : ∀ j, (v.pairAt i j).scalar.prep.meal.menu = m₁
  pick : R
  L : ℕ
  orders : SharedOrders k L
  /-- Additional fresh mode registers after the first independent step. -/
  extra : ℕ
  /-- Preassigned digits and their evaluation on the two inputs. -/
  inputs : ∀ j, PanelDigits (v.pairAt i j) ha inner cal hb (φ j) (D j)
      (hm j) (hm' j) (fun l => (u l).map (k * ·)) pick
      (transportModes a.c orders r extra) (A j)
  gate :
    let H := transportModes a.c orders r extra
    ∀ j, H.post ◇ ((v.arrayGroup ha inner i cal hb φ D order).v j).Y.post ⇝
      H.post ◇ ((v.arrayGroup ha inner i cal hb φ D order).v j).Y.post

namespace Installation

variable (s : Installation v i r n N X β ξ)

abbrev group := v.arrayGroup s.ha s.inner i s.cal s.hb s.φ s.D s.order

instance nonzero : NeZero s.group.P := inferInstanceAs (NeZero (a.priceBoard s.cal r).board.P)

abbrev H := transportModes a.c s.orders r s.extra

abbrev endpoint (j : Fin (count Γ m i)) := displacement (s.A j) s.H (s.gate j)

abbrev positive (_s : Installation v i r n N X β ξ) : 0 < k :=
  zero_lt_one.trans (one_lt_two.trans_le a.c.large)

set_option maxHeartbeats 400000 in
/-- The two charts and their terminal actions on each marking. -/
def panel (j : Fin (count Γ m i)) :
    Panel (s.group.v j) s.z (scaled_pair_fits s.p.fit s.positive) (.leaf s.pick)
      s.p.q s.p.hc s.p.K s.p.hz r s.hs ξ (X (Plant.Readings.entry Γ m i j).1)
      (s.endpoint j) :=
  v.arrayPanels s.ha s.inner i s.cal s.hb s.φ s.D s.order s.A
    (scaled_pair_fits s.p.fit s.positive) s.p.q s.p.hc s.p.K s.p.hz s.d₀ s.hs s.z s.hξ
    s.hm s.hm' s.pick s.orders s.extra s.inputs (fun j => (s.jobs j s.b.n).1)
    (fun j => (s.jobs j s.b.n).2) (s.p.rate k s.positive) s.p.gates s.gate j

variable {N' : ℕ} (perm : Fin N' ≃ Fin N) (hn : 0 < N')

abbrev prices : Operands.{1} N' :=
  Panel.prices (g := s.group) (D := fun j => X (Plant.Readings.entry Γ m i j).1)
    (endpoint := s.endpoint) s.panel perm hn

set_option maxHeartbeats 400000 in
/-- The marked source with the prescribed order and the two terms
computed from the plan at unit scale. -/
def source (he : Flags.rms s.endpoint ≤ 7 * ξ / 128 * PeriodBounds.signal k r) :
    {t : MarkedSource s.group r s.z X (s.prices perm hn) β ξ //
      (∀ x : Γ, (Finset.univ.filter (fun j => t.lift j = x)).card = m i.1 i.2) ∧
      (∀ l, t.index l = (Plant.Readings.entry Γ m i (s.order (perm l)).1).1) ∧
      (⟨t.α, t.u, t.v⟩ : Σ α : Type, Term α × Term α) =
        let B := s.p.design s.pick
        ⟨B.α, B.pair.term (PeriodBounds.signal k r) false, B.pair.term (PeriodBounds.signal k r) true⟩} :=
  v.arraySource s.ha s.inner i s.cal s.hb s.φ s.D s.order s.A s.p s.jobs s.d₀ s.hs s.z s.hξ
    s.hm s.hm' s.pick s.orders s.extra s.inputs perm hn s.gate he


open CostedLists PriceRows MarkedCatalogue

/-- Dimension coefficient before the final affine allowance in the
definition of `Banks.Fits`. -/
abbrev dimension : ℝ := (((1 + 2 ^ s.p.q) * (s.E + s.E) : ℕ) + 1 : ℝ)

/-- The actual design carried by the physical panels. -/
abbrev design := pairDesign (scaled_pair_fits s.p.fit s.positive) (.leaf s.pick)
  s.p.q s.p.hc s.p.K s.p.hz

theorem design_eq : s.design = s.p.design s.pick :=
  s.p.scaled s.positive s.pick

set_option maxHeartbeats 400000 in
/-- One event gives the temperature and dimension requirements for
every marking, with both constants supplied at unit scale. -/
theorem bank_bounds {B₀ : Envelope}
    (hl : ((s.p.design s.pick).pair.letters : ℝ) + 2 ≤ B₀.F) (ht : s.p.T ≤ B₀.F) :
    ∀ᶠ l in U, ∀ j,
      let day : (s.group.v j).ι := τ l
      let P := s.panel j
      ((P.charts.code s.hs).bank day).Heated (units a.c.large (τ l) r) B₀.F ∧
      P.j.SizedAt day (τ l) r s.dimension := by
  have h := v.array_bank_bounds s.ha s.inner i s.cal s.hb s.φ s.D s.order s.A
    (scaled_pair_fits s.p.fit s.positive) s.p.q s.p.hc s.p.K s.p.hz s.d₀ s.hs s.z s.hξ
    s.hm s.hm' s.pick s.orders s.extra s.inputs (fun j => (s.jobs j s.b.n).1)
    (fun j => (s.jobs j s.b.n).2) (s.p.rate k s.positive) s.p.gates
    (B₀ := B₀) (by rw [s.p.scaled s.positive s.pick]; exact hl) (mul_le_mul_of_nonneg_left ht s.positive.le)
    s.gate
  exact h.mono fun l hl j => (hl j).2

end Installation

end
end SectionConjecture.LogBound.SeedEstimates.ArchSlice.MarkedArray
