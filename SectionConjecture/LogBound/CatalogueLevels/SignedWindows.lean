import SectionConjecture.LogBound.PassiveWindows.PhysicalSource
import SectionConjecture.LogBound.CatalogueLevels.WindowReceiver

/-!
# Actual signed programs on the source and receiver

Trchoice 348–425. Use the program of each installed source on the
actual physical pair, retaining its lift and its own permutation.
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

open OAI.NumberTheory.Transcendence.Schanuel
open Schanuel.Presentation Schanuel.Pairing OperandTests

/-- Combine the receiver calculation with the exact programs at
infinity. All the source labels are the original book labels. -/
theorem of_signed {J : ℕ} (copy : WindowCopies D J)
    (pr : ∀ z, OperandTests.Physical copy (pairs z) receivers v₀ ν)
    {op : Test → Operands.{1} J}
    (src : ∀ z, MarkedSource (Q (ν, z)) m (angle v.stage.setup sel u j) (X ν z)
      (op z) (σ / 2) (allowance σ B))
    (terms : ∀ z, (⟨(pr z).β, (pr z).x, (pr z).y⟩ : Σ α : Type, Term α × Term α) =
      ⟨(src z).α, (src z).u, (src z).v⟩)
    (width : ∀ z, (pr z).D = (Q (ν, z)).P)
    (prog : ∀ z, letI := (src z).nz; HEq (pr z).src (PassiveWindows.programs (src z).a (src z).e))
    (scale : ∀ z, (pairs z).Rc = signal (((k i) ^ 2 : ℕ) : ℝ) m)
    (hl : ∀ z (l : Fin (count (Γ i) n (ν, z))), (src z).lift l =
      (entry (Γ i) n (ν, z) l).1)
    (he : ∀ z, z ≠ .H → (src z).e = (src .F).e)
    (hp : ReceiverFields (fun z => (pr z).receiver) σ (fun z =>
      RaySizes.raw (k i) ((k i : ℝ) / 2) t (m + 4) *
        RaySizes.energy ((P i).registers.reference z) (2 * ((P i).s + 4)))) :
    Nonempty (WindowReading (r := r) R s b φ P t receivers v₀ ν pairs) := by
  exact of_receiver R s b φ P t receivers v₀ ν pairs copy pr
    (fun z => (src z).at_physical (pr z) (terms z) (width z) (prog z) (scale z)) hl he hp

end
end SectionConjecture.LogBound.Plant.Readings
