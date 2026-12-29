import SectionConjecture.LogBound.BoundaryCosts.CMJointBoard

/-!
# One order and one paired cast for the request and test charts

Fxstart 47–69 and Proof-NativePanel §4. Choose a single order across
all markings, including the moving steps and the scalar lists. The
projection degrees are fixed before all realization requirements are
intersected. Keep any further conditions on the chosen boards.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace SectionConjecture.LogBound.BoundaryCosts.Physical
noncomputable section

open Filter Topology MeasureTheory OAI.Analysis.Harmonic
open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit ShiftedLattice CAT
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost
open Construction JointPlan Flags Flags.PhaseTests
open VolumeComparison HodgeBounds.DiagramBounds
open ProductDisks

local instance : InterpolationSystem := recovery.sky

open HodgeBounds
open scoped Alphabet Classical
attribute [local instance] Sampling.full

variable [Digit] [OriginalSpaceLaws] {k : ℝ} {c : GateScale k}
    [c.fuel.Policy] [Fact (FlagTests.FlagTemplateLaws c.fuel.C)]
    {I : c.fuel.SynchronizedShift c.fuel.A} {M : ℕ → Reg ℕ} {w : Regime} {ε : ℝ}

open MovingGates.Vertical

/-- The input used for the individual scalar cost reads the correct
common angular quotient even after raising to the second power. -/
theorem CubicBoard.cubic_turn {p n : ℕ} {ι : Type} [Fintype ι]
    {b : (fest I M).Cast} {a : ℕ+} {r : ι → ℕ+}
    (D : CubicBoard I M w ε b p n a r) (i : ι) {E e : ℕ+} (h : E = e * r i)
    (x : UnitAddTorus (Fin n)) (t : Circle) :
    (rootHalo e).turn (cubicInput D.phase r i x t false) =
      (rootHalo E).turn (angles (D.phase i).u' (D.phase i).j' (x, (D.phase i).θ) false ^ 2) := by
  rw [cubicInput_eq, h, ← rootHalo_project]
  let θ := angles (D.phase i).u' (D.phase i).j' (x, (D.phase i).θ) false
  change (rootHalo e).turn ((θ ^ (r i).val) ^ 2) = (rootHalo e).turn ((θ ^ 2) ^ (r i).val)
  rw [← pow_mul, ← pow_mul, Nat.mul_comm]

/-- Include each moving degree as the extra index of its scalar list.
An empty scalar list still imposes its moving degree. -/
theorem menu_degrees {A : Type} [Finite A] {m : A → ℕ}
    {d : ∀ a, Fin (m a) → ℕ}
    (u : ∀ a, Fin (m a) → ℕ+) (e : ∀ a l, Fin (d a l) → ℕ+) :
    ∃ (E : ℕ+) (v : ∀ a, Fin (m a) → ℕ+) (r : ∀ a l, Fin (d a l) → ℕ+),
      (∀ a l, E = u a l * v a l) ∧ ∀ a l i, E = e a l i * r a l i := by
  let L := Σ a, Σ l : Fin (m a), Option (Fin (d a l))
  let degree : L → ℕ+ := fun j =>
    match j.2.2 with
    | none => u j.1 j.2.1
    | some i => e j.1 j.2.1 i
  obtain ⟨E, _, R, _, read⟩ := common_order 1 degree
  exact ⟨E, fun a l => R ⟨a, l, none⟩, fun a l i => R ⟨a, l, some i⟩,
    fun a l => read ⟨a, l, none⟩, fun a l i => read ⟨a, l, some i⟩⟩

/-- Use exactly the window order specified for the request or test. -/
def cubic_group {m p n N : ℕ} {d : Fin m → ℕ}
    {b : (fest I M).Cast} {v : Fin m → ℕ+} {r : ∀ l, Fin (d l) → ℕ+}
    (D : ∀ l, CubicBoard I M w ε b p n (v l) (r l))
    (pos : 0 < m) (order : Fin N ≃ Fin m × Fin p) : Grouped w k n :=
  ⟨p, m, pos, fun l => (D l).chart, N, order⟩

/-- Pay all charts at a single replica with their actual signals. The
realization hypothesis only has to provide the one-factor estimates
and the successive substitutions on its own board. The remaining
pointwise estimates come from the clipped moving disk. -/
theorem cubic_menu {A : Type} [Finite A] {m P N : A → ℕ}
    {d : ∀ a, Fin (m a) → ℕ} {n : ℕ}
    (pos : ∀ a, 0 < m a) (order : ∀ a, Fin (N a) ≃ Fin (m a) × Fin (P a))
    (u : ∀ a, Fin (m a) → ℕ+) (e : ∀ a l, Fin (d a l) → ℕ+)
    (T : ∀ a (l : Fin (m a)) (E v : ℕ+) (r : Fin (d a l) → ℕ+) (b : (fest I M).Cast),
      CubicBoard I M w ε b (P a) n v r → Prop)
    (real : ∀ a l E v (r : Fin (d a l) → ℕ+), E = u a l * v → (∀ i, E = e a l i * r i) →
      ∀ᶠ b in I.season.L, ∃ D, T a l E v r b D) :
    ∃ (E : ℕ+) (v : ∀ a, Fin (m a) → ℕ+) (r : ∀ a l, Fin (d a l) → ℕ+),
      (∀ a l, E = u a l * v a l) ∧ (∀ a l i, E = e a l i * r a l i) ∧
      ∀ᶠ s : ℕ in atTop, ∃ b : (fest I M).Cast, b.n = s + 3 ∧
        ∃ D : ∀ a l, CubicBoard I M w ε b (P a) n (v a l) (r a l),
          (∀ a l, T a l E (v a l) (r a l) b (D a l)) ∧
          let Q a := cubic_group (d := d a) (D a) (pos a) (order a)
          (∀ a l, Cost.Paid ((Q a).v l) ε) ∧ ∀ a l, ((Q a).v l).R = signal k (s + 3) := by
  obtain ⟨E, v, r, hv, hr⟩ := menu_degrees u e
  refine ⟨E, v, r, hv, hr, ?_⟩
  have h (j : Σ a, Fin (m a)) :=
    real j.1 j.2 E (v j.1 j.2) (r j.1 j.2) (hv j.1 j.2) (hr j.1 j.2)
  filter_upwards [common_cast h] with s ⟨b, hb, hi⟩
  choose D hD using fun a l => hi ⟨a, l⟩
  exact ⟨b, hb, D, hD, fun a l => ((D a l).paid hb).2, fun a l => ((D a l).paid hb).1⟩

end
end SectionConjecture.LogBound.BoundaryCosts.Physical
