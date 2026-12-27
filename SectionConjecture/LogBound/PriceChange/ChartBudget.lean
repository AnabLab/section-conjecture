import SectionConjecture.LogBound.PriceChange.MovingChart

/-!
# Pole charge and storage on the shared chart

Trchoice 6–23. On every day the pole charge equals the one already
proved for the moving wires with separate passive slots. Transport
the storage result wire by wire before collecting the leaf.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice

noncomputable section

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Filter
open Presentation CAT Circuit VolumeComparison HodgeBounds Puiseux
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Construction BoundaryCosts Schanuel.ThermalPrice
open FullRows LeafPlacement LeafGates MovingGates PriceChange.GroupBudget
open scoped Grid Alphabet Classical

local instance chartBudgetSky : InterpolationSystem := recovery.sky

variable {F : Type} [Field F] [NumberField F]
    {B : Type} [Fintype B] {ι : B → Type} [∀ j, Finite (ι j)]
    {k J ε : ℝ} {Y : Type}

namespace Moving
namespace Chart

variable {v : Moving ι k J ε} (q : v.Chart Y)
    (s : ∀ j, GrowthBudget F (v.r j).e) (d : Pile)

private theorem pole_eq (t : Finset (B × Fin v.N)) :
    (t.sup (q.renamed s)).m (q.axis false) =
      (t.sup (v.renamedBudget s)).m (.inl false) := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert j t hj ih =>
    simp only [Finset.sup_insert, GrowthBudget.sup_m, Pi.sup_apply, ih]
    congr 1
    rw [renamed, renamedBudget, GrowthBudget.rename_m, GrowthBudget.rename_m,
      ← q.active j false, ← v.wireEmbedding_axis j false, pad_apply, pad_apply]

private theorem pit_at {L : Type} [Fintype L] {e : L → ℕ+} (S : L → ℝ)
    (u : GrowthBudget F e) (x : L) (h : ∀ y, y ≠ x → u.m y = 0) :
    u.pit S = S x / (e x : ℕ) * (u.m x : ℝ) := by
  rw [GrowthBudget.pit, Puiseux.depth, Finset.sum_eq_single x]
  · intro y _ hy
    rw [h y hy, Int.cast_zero, mul_zero]
  · simp

/-- Sharing additional coordinates preserves the pole charge exactly.
This also covers the empty family, where the supremum is zero. -/
theorem pit_eq [Fintype Y] (h : ∀ j y, y ≠ (v.r j).axis false → (s j).m y = 0) :
    (q.budget s d).pit q.S = (v.commonBudget s d).pit v.commonDepths := by
  rw [pit_at _ _ _ (q.budget_axis s d h), pit_at _ _ _ (v.commonBudget_one_axis s d h),
    budget, commonBudget, GrowthBudget.dilate_m, GrowthBudget.dilate_m, q.pole_eq s]
  by_cases ht : (Finset.univ : Finset (B × Fin v.N)).Nonempty
  · obtain ⟨j, _⟩ := ht
    have he : q.e (q.axis false) = v.ℓ.e false := by
      rw [← q.active j false, ← (v.r j).orders false]
      exact congrFun (q.orders j) _
    have hs : q.S (q.axis false) = v.ℓ.S false := by
      rw [← q.active j false, ← (v.r j).scale false]
      exact congrFun (q.depths j) _
    rw [he, hs]
    rfl
  · simp [Finset.not_nonempty_iff_eq_empty.mp ht]

end Chart
end Moving

namespace Paired

variable [OriginalSpaceLaws] {η e : ℝ} {w : Regime}
    {U : Ultrafilter ℕ} {τ : ℕ → ℕ} {T : ∀ i, Thermal (VolumeComparison.tick (τ i))}
    {a : ThermalSamples.Sample k U τ T} [a.c.fuel.Policy]
    [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]
    {I : a.c.fuel.SynchronizedShift a.c.fuel.A}
    {H : ℝ} {M : ℕ} (v : ArchSlice.Paired a ι I w η J ε e H M)
    (q : v.moving.Chart Y) (φ : F →+* qbar) (n i : ℕ)

def chartBudget : GrowthBudget F q.e :=
  q.budget (v.wireBudgets φ n i) v.moving.prep.pile

private theorem wire_axis :
    ∀ j y, y ≠ (v.moving.r j).axis false → (v.wireBudgets φ n i j).m y = 0 := by
  intro j y hy
  rw [wireBudgets, Wire.wireBudget_pole, ← (v.moving.r j).cusp, pin, Pi.single_eq_of_ne hy]

theorem chartBudget_axis : ∀ y, y ≠ q.axis false → (v.chartBudget q φ n i).m y = 0 :=
  q.budget_axis _ _ (v.wire_axis φ n i)

variable [Fintype Y]

theorem chartBudget_pit_eq :
    (v.chartBudget q φ n i).pit q.S = (v.movingBudget φ n i).pit v.moving.commonDepths :=
  q.pit_eq _ _ (v.wire_axis φ n i)

theorem chartBudget_pit {r : ℕ} (hn : n = r + 3) :
    ∀ᶠ i in a.c.pod.b.U, VolumeComparison.tick i *
      (5 * (v.chartBudget q φ n i).pit q.S) ≤
      signal k r * (20 * DiagramBounds.size v.moving.prep.pile) := by
  filter_upwards [v.movingBudget_pit φ n hn] with i hi
  rwa [v.chartBudget_pit_eq q φ n i]

/-- The moving hypothesis for the paired units on the prescribed chart. -/
theorem chart_stored (cover : ↑v.moving.routeTest ⊆ Set.range φ)
    (inputs : ∀ j, (v.moving.r j).InputsOver φ) {m : Menu}
    (hm : v.moving.prep.meal.menu = m) :
    ∀ l, Stored φ (v.chartBudget q φ n i)
      (upU (RingHom.id qbar) (v.fullUnit q.wire n i
        (atSlot v.moving.prep.meal (LeafTemplates.same v.moving.prep.meal hm) l))) := by
  intro l
  let s := q.renamed (v.wireBudgets φ n i)
  apply Stored.upU_id
  unfold fullUnit
  let x := atSlot v.moving.prep.meal (LeafTemplates.same v.moving.prep.meal hm) l
  refine Stored.up ?_ (collectBudget_le s x fun j =>
    Finset.le_sup (f := s) (Finset.mem_univ j))
  apply collect_stored
  exact fun j => (v.moving_stored_wire φ n i cover inputs j).rename (q.wire j) (q.orders j)

end Paired

end
end SectionConjecture.LogBound.SeedEstimates.ArchSlice
