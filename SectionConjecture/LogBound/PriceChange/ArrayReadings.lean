import SectionConjecture.LogBound.PriceChange.ArrayGroup
import SectionConjecture.LogBound.PriceChange.CommonPort

/-!
# Moving and scalar readings in physical order

Trcal 60–63 and trwindow 209–221. The moving argument
is shared over all gates of a single marking.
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

local instance readingSky : InterpolationSystem := recovery.sky

attribute [local instance] WindowErrors.Arch.nonzero

open LeafLinks HodgeBounds LeafPlacement LeafTemplates

open BoundaryCosts.Physical



open OAI.AlgebraicGeometry.ZilberPink
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Schanuel.ThermalPrice PriceChange PriceBounds PeriodBounds.ExactCosts Arith
open Flags.PhaseTests ScalarSteps
open scoped Grid

local instance readRecentering : GlobalRecentering := GlobalRecentering.holds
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
    {m₀ m₁ : Menu} {R : Type} {u : R → List ℝ} {t C ζ : ℝ}
    (fit : Fits (Sum.elim (pairSites k m₀ m₁) u) t)
    (q : ℕ) (hc : 0 < C) (K : ℝ) (hz : 0 < ζ)
    {R₀ : Roof qbar Set.univ} (d₀ : ThermalSamples.Companion R₀ a)
    (hs : 0 < PeriodBounds.signal k r)

    (z : UnitAddTorus (Fin n)) (hξ : 0 < ξ)
    (hm : ∀ j, (v.pairAt i j).moving.prep.meal.menu = m₀)
    (hm' : ∀ j, (v.pairAt i j).scalar.prep.meal.menu = m₁)
    (pick : R) {L : ℕ} (orders : SharedOrders k L) (extra : ℕ)
    (inputs : ∀ j, PanelDigits (v.pairAt i j) ha inner cal hb (φ j) (D j)
      (hm j) (hm' j) u pick (transportModes a.c orders r extra) (A j))
    {E E' : ℕ} (hE : ∀ j, (job (v.pairAt i j).moving.ℓ (v.pairAt i j).move.gates
      (v.pairAt i j).moving.prep (v.pairAt i j).moving.q J (v.pairAt i j).moving.t b.n).Form k b.n E)
    (hE' : ∀ j, (job (v.pairAt i j).scalar.ℓ (v.pairAt i j).scalar.gates
      (v.pairAt i j).scalar.prep (v.pairAt i j).scalar.q J (v.pairAt i j).scalar.t b.n).Form k b.n E')
    (hC : rateConstant k t (E + E') = C) (hK : gateAllowance m₀ + gateAllowance m₁ ≤ K)

local notation "panels" => arrayPanels v ha inner i cal hb φ D order A fit q hc K hz d₀ hs
  z hξ hm hm' pick orders extra inputs hE hE' hC hK

open LeafGates

set_option maxHeartbeats 400000 in
/-- All readings of both inputs to the Fourier motion hold on one
event of retained pages. They use precisely the modes, leaves and
angles of the issued panels. -/
theorem array_readings (fixed : ∀ j x y, (φ j).u.shift x (φ j).j = (φ j).u.shift y (φ j).j) :
    letI : NeZero (group₀).P := inferInstanceAs (NeZero (a.priceBoard cal r).board.P)
    let H := transportModes a.c orders r extra
    ∀ g : ∀ j, H.post ◇ ((group₀).v j).Y.post ⇝ H.post ◇ ((group₀).v j).Y.post,
      ∀ᶠ l in U, ∀ j,
        let day := τ l
        let j₀ := ((panels) g j).j
        let c := (group₀).v j
        let w := v.pairAt i j
        letI : Fintype (c.Y.post day) := c.Y.post.toFrame.fintype day
        letI : DecidableEq (c.Y.post day) := c.Y.post.toFrame.decidableEq day
        let θ := BoundaryCosts.angles (φ j).u' (φ j).j' (z, (φ j).θ)
        (∀ x, ReadsBelt c (j₀.src x) j₀.θ z day (.inl true) (.inl false)
          (w.moving.commonPort (j₀.θ (c.angles z day)))
          (w.fullUnit w.moving.wireEmbedding b.n day
            (atSlot w.moving.prep.meal (same w.moving.prep.meal (hm j)) x))) ∧
        (∀ y, LeafGates.Reads (X := c.Y.post day) (w.scalar.ℓ.port w.scalar.place θ)
          (collect (counter k (melodies k w.η') b.n) day (fun j => w.scalar.gates b.n j day)
            (atSlot w.scalar.prep.meal (same w.scalar.prep.meal (hm' j)) y))
          ((j₀.g y).mat day) ((j₀.g y).back day)) := by
  intro H g
  rw [Filter.eventually_all]
  intro j
  let w := v.pairAt i j
  have h := w.fullUnit_common ha inner cal hb (φ j) z (hm j) (hm' j) (w.rates b.n)
    w.gateModulus (scalar_rates w.scalar w.fixed b.n) (D j) (fixed j)
  have retain {P : ℕ → Prop} (hp : ∀ᶠ l in a.c.pod.b.U, P l) : ∀ᶠ l in U, P (τ l) := by
    rw [a.filter] at hp
    exact ThermalSamples.days.mp hp
  exact retain h



end
end SectionConjecture.LogBound.SeedEstimates.ArchSlice.MarkedArray
