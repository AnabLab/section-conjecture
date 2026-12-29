import SectionConjecture.LogBound.PriceChange.SlicePump

/-!
# Two leaf readings of the paired moving slice

Trcal 60–63 and trwindow 209–221. Select a single event for both
seeds before fixing the alphabet of variables on that page. The
arithmetic moving unit is read at all rotations of the sample.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.Paired

noncomputable section

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel
open Presentation CAT Circuit VolumeComparison HodgeBounds
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Construction BoundaryCosts Schanuel.ThermalPrice
open LeafGates Filter PriceChange LeafPlacement LeafTemplates PriceBounds BoundaryCosts.Physical
open FullRows ProductDisks
open scoped Grid Alphabet

local instance pairedPumpSky : InterpolationSystem := recovery.sky

attribute [local instance] mask_full Sampling.full WindowErrors.Arch.nonzero

private theorem belt_of_samples {P d : ℕ} [NeZero P] {w : Regime} {k : ℝ}
    {c : ProductDisks.Chart w k P d} {V : Type} [Fintype V] [DecidableEq V]
    {s : LeafColumns.Source c.F c.X} {θ : Circle → Spin} {z : UnitAddTorus (Fin d)}
    {i : c.ι} {js jc : V} {p : Port V qbar .arch} {g : Air V qbar (c.X i)}
    {q : Port Bool ℂ .arch} {u : Air Bool ℂ (c.X i)} (h : ReadsBelt c s θ z i true false q u)
    (he : ∀ N, AbsoluteGate p.σ p.z g ∧ ∀ a : Fin N,
      (LeafLinks.samplePort N js jc p a).evalM g.val =
        (LeafLinks.samplePort N true false q a).evalM u.val) :
    ReadsBelt c s θ z i js jc p g :=
  ReadsBelt.of_samples s z h (he 1).1 (he (P * c.w.m i)).2

variable [OriginalSpaceLaws] {k η T ε t H : ℝ} {w : Regime}
    {U : Ultrafilter ℕ} {τ : ℕ → ℕ} {price : ∀ i, Thermal (VolumeComparison.tick (τ i))}
    {a : ThermalSamples.Sample k U τ price} [a.c.fuel.Policy]
    [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]
    {I : a.c.fuel.SynchronizedShift a.c.fuel.A}
    {B : Type} [Fintype B] {ι : B → Type} [∀ z, Finite (ι z)]
    {M : ℕ} (v : ArchSlice.Paired a ι I w η T ε t H M)

variable [Arena.Facts]
    (he : 0 < ε)
    (inner : ∀ β ≤ w.βmax, ∀ z : ℂ, ‖z‖ ≤ Real.exp (-w.C * k) → z ∈ specDom (k ^ β))
    (cal : WindowCalendar w k t) {r d₀ : ℕ} {b : (fest I (melodies k η)).Cast}
    (hb : b.n = r + 3) (φ : Phases d₀) (z : UnitAddTorus (Fin d₀))
    {m m' : Menu} (hm : v.moving.prep.meal.menu = m) (hm' : v.scalar.prep.meal.menu = m')
    (hr : Rates ((fest I (melodies k η)).K b.n)
      a.c.pod v.moving.ℓ (RingHom.id ℂ) (v.move.gates b.n))
    (hv : GateModulus a.c v.moving.ℓ (RingHom.id ℂ) v.move.gates)
    (hr' : Rates ((fest I (melodies k v.η')).K b.n)
      a.c.pod v.scalar.ℓ v.scalar.place (v.scalar.gates b.n))
    (D : (v.seed he inner).Disk b)

local notation "info" => ArchSlice.Paired.sampling v he inner
local notation "mark" => SamplingData.sample info cal r b hb φ
local notation "chart₀" => Seeds.Realized.chart (mark) D
local notation "θ₀" => (fun u => BoundaryCosts.angles φ.u φ.j (z, u))
local notation "θ₁" => BoundaryCosts.angles φ.u' φ.j' (z, φ.θ)
local notation "src₀" => seedSource (a := a) (s := ArchSlice.Paired.seed v he inner)
  (b := b) hm hr hv
local notation "slot₀" => atSlot v.moving.prep.meal (same v.moving.prep.meal hm)
local notation "slot₁" => atSlot v.scalar.prep.meal (same v.scalar.prep.meal hm')
local notation "g₁" => (fun l i => collect (counter k (melodies k v.η') b.n) i
  (fun j => v.scalar.gates b.n j i) ((slot₁) l))

set_option maxHeartbeats 400000 in
/-- Both leaf inputs to `Columns.Charts.motion_eval`, on a single event before
the alphabet, embeddings, or common port of that page are selected. -/
theorem fullUnit_seed (fixed : ∀ u v, φ.u.shift u φ.j = φ.u.shift v φ.j) :
    ∀ᶠ i in (chart₀).F.W.U,
      (∀ {V : Type} [Fintype V] [DecidableEq V]
        (f : ∀ j, (v.moving.r j).A ↪ V) (p : Port V qbar .arch) (js jc : V),
        p.σ = v.moving.σ →
        (∀ j, p.z ∘ f j = (v.moving.r j).palette (θ₀ ((chart₀).angles z i))) →
        (∀ j, f j ((v.moving.r j).axis true) = js) →
        ∀ l, ReadsBelt chart₀ (src₀ l) θ₀ z i js jc p (v.fullUnit f b.n i (slot₀ l))) ∧
      (∀ l, LeafGates.Reads (X := (chart₀).Y i)
        (v.scalar.ℓ.port v.scalar.place θ₁) (g₁ l i)
        ((scalarGate hr' θ₁ (slot₁ l)).mat i) ((scalarGate hr' θ₁ (slot₁ l)).back i)) := by
  filter_upwards [seed_readings info cal hb φ z hm hm' hr hv hr' D fixed] with i hi
  refine ⟨?_, hi.2⟩
  intro V _ _ f p js jc hp he hj l
  exact belt_of_samples (hi.1 l)
    (v.fullUnit_samples f b.n i (slot₀ l) p (θ₀ ((chart₀).angles z i)) jc hp he hj)

end
end SectionConjecture.LogBound.SeedEstimates.ArchSlice.Paired
