import SectionConjecture.LogBound.CatalogueLevels.WindowReading
import SectionConjecture.LogBound.CatalogueLevels.SelectedCast

/-!
# Original windows at the selected cast

Trchoice 348–425. Use the selected expressions and common cast before
choosing the private rotations and receivers. Only the physical
comparisons on the unpadded programs are needed at successful phases.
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

variable {Y : Type} [Fintype Y]
  (R : Readings a p₀ e X (allowance σ B))
  {alt : Request h d → Y} {len : ℕ → ℕ → Request h d → Y → ℕ}
  (place : Reverse.Place p) (r : Reports v) (P : ℕ → Flags.Presentation) (t : ℝ)
  (G : ∀ i, Set (Γ i)) (x : ∀ i, Γ i → MeasuredFlags.Reference h d → ℝ)
  (price : ℕ → ℕ → Request h d → Test → ℝ)

local notation "position" => Positions (w := w) (k := k) (Γ := Γ) (n := n)
  (a := a) (u := u) (e := e)

open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights
open UnitGrid Realization

/-- Keep each witness until after choosing the test phase. In
particular the price equality uses every index of a successful cell. -/
def WindowComparison (ok : ∀ m, position m alt (len m) → Prop) : Prop :=
  ∃ (tests : ∀ ν j x y, {t : Physical.CentreTest (p₀.seed ν j x y) (allowance σ B) (X ν j x) //
        t.y = R.target ν j x y})
    (extra : (fest p₀.I p₀.M).Cast → Prop),
    (∀ᶠ b in p₀.I.season.L, extra b) ∧
    ∀ᶠ m in atTop, u.success m → ∀ (s : position m alt (len m))
      (b : Charts (p₀ := p₀) (m := m)), ok m s → extra b.cast →
      Prepared (R.usingTests tests) s b →
      ∃ (φ : ∀ c, Fin (count (Γ i) n c) → Physical.Phases v.stage.B.d)
        (receivers : Hubs.Lists p h d u.cloud (u.ok m)),
        ∀ j, (∀ c, Flags.rms ((groups R s b φ c).read (angle v.stage.setup sel u j)) <
              allowance σ B / 4 / 2) →
            (∀ᶠ l in u.cloud, u.ok m l j) →
            let _ := place.valuation
            ∃ M : Menu r sel u d m j σ,
              (∀ ν z, M.Rp ν z = signal ((k i : ℝ) ^ 2) m) ∧
              ∀ c : M.Cell, c.n = (fun ν => WindowCopies.length (s.L ν)) ∧
                (∀ l ∈ c.S, c.W = price m (sel (u.index l))) ∧
                ∀ v₀, receivers.Chosen j v₀ → ∀ ν,
                  Nonempty (WindowReading (r := r) R s b φ P t receivers v₀ ν (c.pair ν))

/-- Pass the prescribed full probes to the comparison at each replica.
Only the earlier retained filter supplies the bounds. -/
theorem WindowComparison.replicas
    {ok : ∀ m, position m alt (len m) → Prop}
    (hw : WindowComparison R place r P t price ok)
    (hs : ∀ m, ∃ s, ok m s)
    (hb : ∀ ν, (∀ z γ, γ ∈ G i →
        |X ν z γ - x i γ (Reference.probe ν z)| ≤ allowance σ B / 2) ∧
      (∀ z γ, |X ν z γ| ≤ B)) :
    ∀ᶠ m in atTop, u.success m → IssuedReplica (Γ := Γ) (i := i) (k := k)
      R place r P t G x m alt (len m) (price m) := by
  obtain ⟨tests, extra, he, menu⟩ := hw
  refine issue_selected R tests place r P t G x price he hs ?_
  filter_upwards [menu] with m hm
  intro success s b ho hex hp
  obtain ⟨φ, receivers, live⟩ := hm success s b ho hex hp
  exact ⟨φ, receivers, paid_menu R s b φ place r P t G x (price m) receivers hb live⟩

end
end SectionConjecture.LogBound.Plant.Readings
