import SectionConjecture.LogBound.PriceChange.PhysicalCost
import SectionConjecture.LogBound.PriceChange.ScalarSpool
import SectionConjecture.LogBound.PriceChange.SeedTrays
import SectionConjecture.LogBound.PriceChange.SeedRate
import SectionConjecture.LogBound.SeedEstimates.SliceSturdy

/-!
# Simultaneous extensions for the sampled pair

Trcal 153–189, 449–495. The two pages use the same added modes.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceChange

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

local instance traySky : InterpolationSystem := recovery.sky

attribute [local instance] WindowErrors.Arch.nonzero

open LeafLinks HodgeBounds LeafPlacement LeafTemplates

open BoundaryCosts.Physical


open ShiftedLattice SourceReference

/-- Install both pages above a fixed reference. The free slots of the
moving tray hold the amplified pair. The scalar extension leaves the
old vector cold under the specified order of the modes. -/
structure TransportTrays {w : Regime} {k : ℝ} {P n : ℕ}
    {c : ProductDisks.Chart w k P n} (W : SourceReference c) (δ : ℝ)
    (M : Safe c.F.C.mood) (q : ℕ) where
  s : ScalarInputs W δ
  t : c.s.Tray
  b : c.v.Tray
  ht : W.t ≤ t
  hq : s.q ≤ b
  hd : t.reg.post = ampR (c.X.post ◇ M.post ◇ c.Y.post) q ◇ W.t.reg.post
  o : M.post ◇ s.q.reg.post ⇝ b.reg.post
  origin : run o (cellO c.F.W M.post ⊠ cellO c.F.W s.q.reg.post) = cellO c.F.W b.reg.post
  fixed : ∀ a : Hall c.F.C (c.Y ◇ s.q.reg),
    (thru hq a).toCell = run (R := ThermalReg c.F.W.thermalScale)
      (scalarOrder (W := c.F.W) c.Y.post o) (cold (c := c) (q₀ := s.q) M.post a)

namespace TransportTrays

variable {w : Regime} {k : ℝ} {P n : ℕ} {c : ProductDisks.Chart w k P n}
    {W : SourceReference c} {δ : ℝ} {M : Safe c.F.C.mood} {q : ℕ}
    (l : TransportTrays W δ M q)

/-- Extend the moving reference and the scalar split approximation. -/
def centres : Centres c :=
  PriceChange.centres (q := l.b) W l.ht (thru l.hq l.s.split)

theorem split_bound : dist c.split (c.v.place l.b l.centres.b) ≤ δ := by
  change dist c.split (c.v.place l.b (thru l.hq l.s.split)) ≤ δ
  rw [place_thru]
  exact l.s.split_le

end TransportTrays

open OAI.AlgebraicGeometry.ZilberPink
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Schanuel.ThermalPrice SeedEstimates PriceBounds PeriodBounds.ExactCosts Arith
open scoped Grid

attribute [local instance] mask_full Sampling.full

variable [OriginalSpaceLaws] [Arena.Facts] {k η J ε e : ℝ} {w : Regime}
    {U : Ultrafilter ℕ} {τ : ℕ → ℕ} {T : ∀ i, Thermal (VolumeComparison.tick (τ i))}
    {a : ThermalSamples.Sample k U τ T} [a.c.fuel.Policy]
    [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]
    {I : a.c.fuel.SynchronizedShift a.c.fuel.A}
    {B₀ : Type} [Fintype B₀] {ι : B₀ → Type} [∀ j, Finite (ι j)]
    {H : ℝ} {M₀ : ℕ} (v : ArchSlice.Paired a ι I w η J ε e H M₀)
    (he : 0 < ε)
    (inner : ∀ β ≤ w.βmax, ∀ z : ℂ, ‖z‖ ≤ Real.exp (-w.C * k) → z ∈ specDom (k ^ β))
    {r n : ℕ} (cal : WindowCalendar w k e)
    {b : (fest I (melodies k η)).Cast} (hb : b.n = r + 3) (φ : Phases n)
    (D : (v.seed he inner).Disk b)

local notation "p₀" => ArchSlice.Paired.sampling v he inner
local notation "mark" => SamplingData.sample (p₀) cal r b hb φ
local notation "chart₀" => Seeds.Realized.chart (mark) D

set_option maxHeartbeats 400000 in
/-- Make both extensions once for an entire marking, keeping the
scalar array exact at every phase. -/
theorem exists_transport_trays (W : SourceReference (chart₀)) {δ : ℝ} (hδ : 0 < δ)
    (M : Safe a.c.pod.C.mood) (ho : (chart₀).c.l.Radius.ok M) (q : ℕ) :
    ∃ l : TransportTrays W δ M q, ∀ z, l.s.scalar z = scalarPoint (p₀) cal hb φ z l.s.q := by
  obtain ⟨s, hs, _⟩ := exists_scalar_spool (p₀) cal hb φ D W hδ
  obtain ⟨u, hu, o, h₀, h⟩ := install_mode s ho
  have hy := table_ok (c := a.c) I v.η' b.n (v.scalar.Y × v.scalar.prep.W) v.scalar.prep.pile
  have hX := (chart₀).c.l.Radius.pair (sample_radius (p₀) cal r b hb φ D)
    ((chart₀).c.l.Radius.pair ho hy)
  obtain ⟨t, ht, _, hd⟩ := exists_active_tray (chart₀) hX q W.t
  exact ⟨⟨s, t, u, ht, hu, hd, o, h₀, h⟩, hs⟩



end
end SectionConjecture.LogBound.PriceChange
