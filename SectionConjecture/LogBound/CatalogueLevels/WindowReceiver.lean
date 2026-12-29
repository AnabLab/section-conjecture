import SectionConjecture.LogBound.CatalogueLevels.WindowReading
import SectionConjecture.LogBound.MarkedWindows.PhysicalReceiver

/-!
# One receiver transport with the actual complex sources

Trchoice 348–425 and trsync 100–164. The paid receiver uses the
same physical programs, scales and positions as the complex tests.
The geometric witness keeps the original full products.
-/

set_option autoImplicit false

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

local notation "A" => Request h d × Test

open Volume SectionConjecture.LogBound.Sampling Planning RowLaws Hubs RecoveredTables JointInputs

variable {Bm : Model} {q N i p : ℕ} [Fact p.Prime] {v : RowLaws.Batch Bm h N q}
  {sel : ℕ → ℕ} {u : (v.stage.T.retain sel).experiment.Outcome}
  {Γ : ℕ → Type} [∀ l, Fintype (Γ l)] {k : ℕ → ℕ} {σ B : ℝ}
  {X : Request h d → Test → Γ i → ℝ}
  {T : ∀ l, Thermal (VolumeComparison.tick ((sel ∘ u.index) l))}
  {a : ThermalSamples.Sample (((k i) ^ 2 : ℕ) : ℝ) u.cloud (sel ∘ u.index) T}
  [a.c.fuel.Policy] [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]
  {p₀ : Plant a.c w (Book.accuracy (allowance σ B / 4 / 2) (5 * Request.count h d)) (Γ i) n}

open MeasuredFlags

variable {m : ℕ} {Y : Type}
  {alt : Request h d → Y} {len : ℕ → Request h d → Y → ℕ}
  (R : Readings a p₀ e X (allowance σ B))
  (s : Positions (w := w) (k := k) (Γ := Γ) (n := n) (a := a) (u := u) (e := e) m alt len)
  (b : Charts (p₀ := p₀) (m := m))
  (φ : ∀ c, Fin (count (Γ i) n c) → Physical.Phases v.stage.B.d)

open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights
open UnitGrid Realization

local notation "Q" => groups R s b φ
local notation "Q₁" => copied R s b φ
local notation "copies" => (fun ν => WindowCopies.common (s.positive ν) (alt ν))
local notation "slots" => copiedSlot R s b φ
local notation "L" => (fun ν => s.L ν (alt ν))

variable [HasFullValueGroup] {j D : ℕ} {r : Reports v} (P : ℕ → Flags.Presentation)
  (t : ℝ) (receivers : Lists p h d u.cloud (u.ok m))
  (v₀ : ∀ l ν, Torus p (receivers.dim l ν)) (ν : Request h d)
  (pairs : ∀ j₁, Pair r.book sel u m j j₁ D σ)

open MarkedWindows

/-- Use the transport and the five comparisons produced together by
`LeafRows.physical_receivers`. Its length equality transports both
orders, all the original programs and the arithmetic copies together. -/
theorem of_receiver {J : ℕ} (copy : WindowCopies D J)
    (pr : ∀ z, OperandTests.Physical copy (pairs z) receivers v₀ ν)
    (src : ∀ z, MarkedSource (Q (ν, z)) m (angle v.stage.setup sel u j) (X ν z)
      (pr z).source (σ / 2) (allowance σ B))
    (hl : ∀ z (l : Fin (count (Γ i) n (ν, z))), (src z).lift l =
      (entry (Γ i) n (ν, z) l).1)
    (he : ∀ z, z ≠ .H → (src z).e = (src .F).e)
    (hp : ReceiverFields (fun z => (pr z).receiver) σ (fun z =>
      RaySizes.raw (k i) ((k i : ℝ) / 2) t (m + 4) *
        RaySizes.energy ((P i).registers.reference z) (2 * ((P i).s + 4)))) :
    Nonempty (WindowReading (r := r) R s b φ P t receivers v₀ ν pairs) := by
  obtain ⟨g, rfl, pt, hpt, hd, hc⟩ := hp
  exact ⟨⟨g, copy, pr, pt, src, hl, he, hpt, hd, hc⟩⟩

end
end SectionConjecture.LogBound.Plant.Readings
