import SectionConjecture.LogBound.CatalogueLevels.SignedWindows
import SectionConjecture.LogBound.PriceChange.Installation
import SectionConjecture.LogBound.PriceChange.ArrayGroup

/-!
# Original readings of the installed programs

Trchoice 348–425. Each arithmetic source is the one on the paid
physical book with the selected marking and window order.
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

local instance bookGroupSky : InterpolationSystem := recovery.sky

attribute [local instance] WindowErrors.Arch.nonzero

open LeafLinks HodgeBounds LeafPlacement LeafTemplates

open BoundaryCosts.Physical

open OAI.AlgebraicGeometry.ZilberPink
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Schanuel.ThermalPrice PriceChange PriceBounds PeriodBounds.ExactCosts Arith
open Flags.PhaseTests ScalarSteps
open scoped Grid

local instance bookRecentering : GlobalRecentering := GlobalRecentering.holds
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

open Plant.Readings

variable {r n : ℕ} {b : (fest a.c.fuel.ink (melodies k η)).Cast}
  {ε : ℝ} {X : Request h d → Test → Γ → ℝ}

/-- The selected cast, disks and calendars are shared with the original
comparison. The comparison itself can use the prescribed expression. -/
theorem book_group
    (R : Plant.Readings a (v.issue ha inner) e X ε)
    (hb : b.n = r + 3)
    (D : ∀ c (j : Fin (count Γ m c)), ((v.pairAt c j).seed ha inner).Disk b)
    (V : ∀ c : Request h d × Test, WindowCalendar w k (e c.1 c.2))
    (φ : ∀ c, Fin (count Γ m c) → Phases n) (N : Request h d → ℕ)
    (order : ∀ c : Request h d × Test,
      Fin (N c.1) ≃ Fin (count Γ m c) × Fin (a.priceBoard (V c) r).board.P) :
    R.physicalBook b hb D V φ N order i =
      v.arrayGroup ha inner i (V i) hb (φ i) (D i) (order i) := rfl

namespace Installation

open WindowErrors Volume OperandTests
attribute [local instance] Operands.lattice Operands.book Operands.metric Operands.priced

variable {v i} {N N' : ℕ} {β ξ : ℝ} {Y : Γ → ℝ}
  (s : Installation v i r n N Y β ξ)
  (perm : Fin N' ≃ Fin N) (hn : 0 < N')
  (he : Flags.rms s.endpoint ≤ 7 * ξ / 128 * PeriodBounds.signal k r)

/-- The full source, before copies, uses the submitted permutation. -/
theorem source_order : (s.source perm hn he).1.e = perm := rfl

/-- The lift is the book projection, including away from the good set. -/
theorem source_label (l : Fin (count Γ m i)) :
    (s.source perm hn he).1.lift l = (Plant.Readings.entry Γ m i l).1 := rfl

end Installation
end
end SectionConjecture.LogBound.SeedEstimates.ArchSlice.MarkedArray

namespace SectionConjecture.LogBound.Plant.Readings
noncomputable section

open Filter Topology OAI.NumberTheory.Transcendence PeriodBounds
open HodgeBounds HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Schanuel.ThermalPrice Construction JointPlan Flags BoundaryCosts
open ProductDisks PriceBounds PassiveWindows
open OAI.AlgebraicGeometry.ZilberPink
open scoped Grid Alphabet Classical

local instance : InterpolationSystem := recovery.sky
local instance : GlobalRecentering := GlobalRecentering.holds
attribute [local instance] Physical.mask_full BoundaryCosts.Sampling.full Arena.Facts.holds

variable {h d : ℕ} {w : Regime} {n : Request h d → Test → ℕ+}
  {e : Request h d → Test → ℝ}

open Volume SectionConjecture.LogBound.Sampling Planning RowLaws Hubs RecoveredTables JointInputs

variable {Bm : Model} {q N i p : ℕ} [Fact p.Prime] {v : RowLaws.Batch Bm h N q}
  {sel : ℕ → ℕ} {u : (v.stage.T.retain sel).experiment.Outcome}
  {Γ : ℕ → Type} [∀ l, Fintype (Γ l)] {k : ℕ → ℕ} {σ B : ℝ}
  {X : Request h d → Test → Γ i → ℝ}
  {T : ∀ l, Thermal (VolumeComparison.tick ((sel ∘ u.index) l))}
  {a : ThermalSamples.Sample (((k i) ^ 2 : ℕ) : ℝ) u.cloud (sel ∘ u.index) T}
  [a.c.fuel.Policy] [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]
  {Z : Type} {E : Z → Type} [∀ z, Fintype (E z)]
  {ι : ∀ z, E z → Type} [∀ z y, Finite (ι z y)]
  {η J G : ℝ} {M : Z → ℕ} {entry₀ : ∀ ν j, Γ i → Fin (n ν j) → Z}

open SeedEstimates.ArchSlice BoundaryCosts.Physical MeasuredFlags

set_option maxHeartbeats 400000 in
/-- One installed family of actual warm references and all three
endpoints, indexed in the issued physical order. -/
theorem prepared_array
  (V : MarkedArray a ι w η J
    (Book.accuracy (PassiveWindows.allowance σ B / 4 / 2) (5 * Request.count h d)) e G M entry₀)
  (ha : 0 < (Book.accuracy (PassiveWindows.allowance σ B / 4 / 2) (5 * Request.count h d)))
  (inner : ∀ β ≤ w.βmax, ∀ z : ℂ,
    ‖z‖ ≤ Real.exp (-w.C * (((k i) ^ 2 : ℕ) : ℝ)) → z ∈ specDom ((((k i) ^ 2 : ℕ) : ℝ) ^ β))
  [Nonempty (Γ i)]
  {m : ℕ} {Y : Type}
  {alt : Request h d → Y} {len : ℕ → Request h d → Y → ℕ}
  (R : Readings a (V.issue ha inner) e X (PassiveWindows.allowance σ B))
  (s : Positions (w := w) (k := k) (Γ := Γ) (n := n) (a := a) (u := u) (e := e) m alt len)
  (b : Charts (a := a) (u := u) (k := k) (Γ := Γ) (i := i) (σ := σ) (B := B)
    (n := n) (w := w) (p₀ := V.issue ha inner) (m := m))
  (φ : ∀ c, Fin (count (Γ i) n c) → Physical.Phases v.stage.B.d)
  (hp : Prepared (u := u) (a := a) (Γ := Γ) (k := k) (i := i) (σ := σ) (B := B)
    (p₀ := V.issue ha inner) R s b) (c : Request h d × Test) :
    ∃ z : ∀ j, Installed
        ((V.arrayGroup ha inner c (s.V c) b.height (φ c) (b.disks c) (s.order c)).v j)
        m (PassiveWindows.allowance σ B) (X c.1 c.2 (entry (Γ i) n c j).1),
      ∀ j, let x := entry (Γ i) n c j
           let seed := (V.pairAt c j).seed ha inner
           let test := R.test c.1 c.2 x.1 x.2
           (z j).ref = JointCast.warm (fest a.c.fuel.ink (V.issue ha inner).M)
             (fest a.c.fuel.ink seed.M') seed.d seed.d' b.cast.n test.expr ∧
           (z j).x = (fest a.c.fuel.ink (V.issue ha inner).M).target seed.d seed.J b.cast
             (seed.y 0) ∧
           (z j).y = (fest a.c.fuel.ink seed.M').target seed.d' seed.J b.cast
             (R.target c.1 c.2 x.1 x.2) ∧
           (z j).z = (fest a.c.fuel.ink seed.M').target seed.d' seed.J' b.cast seed.y' :=
  ⟨fun j => (hp φ c j).2.2.choose, fun j => (hp φ c j).2.2.choose_spec⟩


end
end SectionConjecture.LogBound.Plant.Readings
