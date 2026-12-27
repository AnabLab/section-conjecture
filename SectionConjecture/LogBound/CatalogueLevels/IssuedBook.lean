import SectionConjecture.LogBound.BoundaryCosts.PaidMarkings
import SectionConjecture.LogBound.CatalogueLevels.MarkedReplica
import SectionConjecture.LogBound.MarkedCatalogue.MarkedOrder

/-!
# One phase test on the paid charts of the full population

Trchoice 348–425 and trsync 100–164. Use a single cast and the original
sample of each seed. Copy the entire group with the issued lengths.
Each phase is tested on these charts and the same receiver lists.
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

section Book

variable {Γ : Type} [Fintype Γ] {k ε α : ℝ}
  {U : Ultrafilter ℕ} {τ : ℕ → ℕ} {T : ∀ i, Thermal (VolumeComparison.tick (τ i))}
  {a : ThermalSamples.Sample k U τ T} [a.c.fuel.Policy]
  [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]
  {X : Request h d → Test → Γ → ℝ} {p : Plant a.c w α Γ n}
  (R : Readings a p e X ε)

/-- The actual unpadded groups. Both the length of the selected
alternative and the number of angular coordinates are explicit. -/
def issuedBook {m D : ℕ} (b : (fest p.I p.M).Cast) (hb : b.n = m + 3)
    (disks : ∀ i (j : Fin (count Γ n i)),
      (p.seed i.1 i.2 (entry Γ n i j).1 (entry Γ n i j).2).Disk b)
    (V : ∀ i : A, WindowCalendar w k (e i.1 i.2))
    (φ : ∀ i, Fin (count Γ n i) → Physical.Phases D) (N : Request h d → ℕ)
    (order : ∀ i : A, Fin (N i.1) ≃ Fin (count Γ n i) × Fin (a.priceBoard (V i) m).board.P) :
    A → Grouped w k D :=
  let := R.inhabited
  fun i => Seeds.grouped (fun j =>
    (R.sample i.1 i.2 (entry Γ n i j).1 (entry Γ n i j).2).sample (V i) m b hb (φ i j))
    (disks i) (count_pos Γ n i) (N i.1) (order i)

end Book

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

/-- The phase test on the original reports. Every cell reads the designated
weights at all its indices. -/
def PricedMenu (place : Reverse.Place p) (r : Reports v) (P : ℕ → Flags.Presentation) (t : ℝ)
    (G : ∀ i, Set (Γ i)) (x : ∀ i, Γ i → MeasuredFlags.Reference h d → ℝ)
    (m : ℕ) (σ B : ℝ) (len : Request h d → ℕ)
    (price : ℕ → Request h d → Test → ℝ)
    (Q : A → Grouped w (((k i) ^ 2 : ℕ) : ℝ) v.stage.B.d)
    (receivers : Hubs.Lists p h d u.cloud (u.ok m)) : Prop :=
    ∀ j, (∀ c, Flags.rms ((Q c).read (angle v.stage.setup sel u j)) < allowance σ B / 4 / 2) →
      (∀ᶠ l in u.cloud, u.ok m l j) →
      let _ := place.valuation
      ∃ M : Menu r sel u d m j σ,
        (∀ ν a, M.Rp ν a = signal ((k i : ℝ) ^ 2) m) ∧
        ∀ c : M.Cell, c.n = len ∧ (∀ l ∈ c.S, c.W = price (sel (u.index l))) ∧
        ∀ v₀, receivers.Chosen j v₀ → ∀ ν,
          ∃ (g : Flags.Transport) (h₀ : g.arc.n = c.n ν),
            MarkedTests P k t G x (σ / 2) (allowance σ B) (allowance σ B / 2) B i receivers
              v₀ ν g (h₀.symm ▸ c.pair ν) Q (angle v.stage.setup sel u j)

/-- A single cast, the full product order, the issued prices and the actual
charts, before the phase and before the cell. -/
def IssuedReplica (R : Readings a p₀ e X (allowance σ B))
    (place : Reverse.Place p) (r : Reports v) (P : ℕ → Flags.Presentation) (t : ℝ)
    (G : ∀ i, Set (Γ i)) (x : ∀ i, Γ i → MeasuredFlags.Reference h d → ℝ)
    (m : ℕ) {Y : Type} [Fintype Y] (alt : Request h d → Y)
    (len : ℕ → Request h d → Y → ℕ) (price : ℕ → Request h d → Test → ℝ) : Prop :=
  ∃ (L : Request h d → Y → ℕ) (hp : ∀ ν y, 0 < L ν y),
    (∀ᶠ l in u.cloud, len (sel (u.index l)) = L) ∧
    ∃ (V : ∀ c : A, WindowCalendar w (((k i) ^ 2 : ℕ) : ℝ) (e c.1 c.2))
      (order : ∀ c : A, Fin (L c.1 (alt c.1)) ≃
        Fin (count (Γ i) n c) × Fin (a.priceBoard (V c) m).board.P),
    (∀ ν j l, (entry (Γ i) n (ν, j) (order (ν, j) l).1).1 =
      (entry (Γ i) n (ν, .F) (order (ν, .F) l).1).1) ∧
    ∃ (b : (fest p₀.I p₀.M).Cast) (hb : b.n = m + 3)
      (disks : ∀ c (j : Fin (count (Γ i) n c)),
        (p₀.seed c.1 c.2 (entry (Γ i) n c j).1 (entry (Γ i) n c j).2).Disk b)
      (φ : ∀ c, Fin (count (Γ i) n c) → Physical.Phases v.stage.B.d),
      let Q c := (R.issuedBook b hb disks V φ (fun ν => L ν (alt ν)) order c).pad
        (WindowCopies.common (hp c.1) (alt c.1))
      (∀ c j, BoundaryCosts.Cost.Paid ((Q c).v j)
        (Book.accuracy (allowance σ B / 4 / 2) (5 * Request.count h d))) ∧
      ∃ receivers : Hubs.Lists p h d u.cloud (u.ok m),
        PricedMenu (i := i) (k := k) place r P t G x m σ B
          (fun ν => WindowCopies.length (L ν)) price Q receivers


/-- Forget the extra identifications only after applying the menu test. -/
theorem IssuedReplica.native (R : Readings a p₀ e X (allowance σ B))
    (place : Reverse.Place p) (r : Reports v) (P : ℕ → Flags.Presentation) (t : ℝ)
    (G : ∀ i, Set (Γ i)) (x : ∀ i, Γ i → MeasuredFlags.Reference h d → ℝ)
    (m : ℕ) {Y : Type} [Fintype Y] (alt : Request h d → Y)
    (len : ℕ → Request h d → Y → ℕ) (price : ℕ → Request h d → Test → ℝ)
    (h : IssuedReplica (Γ := Γ) (i := i) (k := k) R place r P t G x m alt len price)
    (hσ : 0 < σ) (hB : 0 ≤ B)
    (ω : Population Γ) (hu : ∀ b, ω.weight i b = (Fintype.card (Γ i) : ℝ)⁻¹) :
    NativeReplica place r sel u m P k t ω G x i σ B w := by
  obtain ⟨L, hp, _, V, order, _, b, hb, disks, φ, paid, receivers, hmenu⟩ := h
  refine NativeReplica.of_menu hσ hB hu _ paid receivers ?_
  intro j hj hs
  let _ := place.valuation
  obtain ⟨M, hr, hm⟩ := hmenu j hj hs
  exact ⟨M, hr, fun c => (hm c).2.2⟩

end
end SectionConjecture.LogBound.Plant.Readings
