import SectionConjecture.LogBound.PriceChange.CommonPort

/-!
# Storage of the moving units on a common port

Trcal 60–63 and trwindow 209–221. Rename the budgets of the individual
wires along the same embeddings used to collect the moving units.
A tensor charges both inputs, even when the same wire appears twice.
For one bound on all leaves we use the number of factors in the pile.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound

noncomputable section

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel
open Presentation CAT Circuit VolumeComparison HodgeBounds Puiseux
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Construction BoundaryCosts Schanuel.ThermalPrice
open FullRows LeafPlacement
open scoped Grid Alphabet Classical

local instance wireBudgetSky : InterpolationSystem := recovery.sky

variable {F : Type} [Field F] [NumberField F] {φ : F →+* qbar}

/-- The form of the moving storage condition in `LeafLinks.jointPump_stored`
when the original units are already over the algebraic numbers. -/
theorem FullRows.Stored.upU_id {J X : Type} [Fintype J] [Fintype X] [DecidableEq X]
    {e : J → ℕ+} {s : GrowthBudget F e} {g : Air J qbar X}
    (h : Stored φ s g) : Stored φ s (upU (RingHom.id qbar) g) := by
  have h₀ : upU (RingHom.id qbar) g = g := by
    ext i j a
    simp [upU_val]
  rwa [h₀]

namespace LeafGates

/-- Natural number of factors, including unmarked factors. -/
def factors : Pile → ℕ
  | .one => 1
  | .join p q => factors p + factors q

theorem factors_cast (d : Pile) : (factors d : ℝ) = DiagramBounds.size d := by
  induction d <;> simp_all [factors, DiagramBounds.size]

variable [Digit] {ι : Type} {P : SeedTable} {X : Type} [PeriodBounds.Alphabet X]
    {d : Pile} {J : Type} {e : J → ℕ+} (s : P.Tag → GrowthBudget F e)

/-- Merge the budgets of the shots used by the leaf, counting multiplicities. -/
def collectBudget :
    {Y : Type} → [PeriodBounds.Alphabet Y] → {q : Pile} →
    SeedLeaf P Y q → GrowthBudget F e
  | _, _, _, @SeedLeaf.known (_) _ _ (_) _ _ => 0
  | _, _, _, .shot j _ => s j
  | _, _, _, @SeedLeaf.tensor (_) _ _ _ (_) (_) _ _ a b =>
    (collectBudget a).merge (collectBudget b)
  | _, _, _, @SeedLeaf.perm (_) _ _ _ (_) (_) _ _ a => collectBudget a

/-- A bound on all tag budgets gives one bound for every leaf of a pile. -/
theorem collectBudget_le (x : SeedLeaf P X d) {u : GrowthBudget F e}
    (hu : ∀ j, s j ≤ u) : collectBudget s x ≤ u.dilate (factors d) := by
  induction x with
  | known => exact GrowthBudget.nonneg _
  | shot j => rw [collectBudget, factors, GrowthBudget.dilate_one]; exact hu j
  | tensor x y hx hy =>
    rw [collectBudget, factors, GrowthBudget.dilate_add]
    exact GrowthBudget.merge_mono hx hy
  | perm _ _ hx => exact hx

variable (K : ArithmeticPlans ι) (i : ι) [Fintype J] (g : Tags K i P (Puiseux J qbar))

theorem collect_stored (x : SeedLeaf P X d) (hg : ∀ j, Stored φ (s j) (g j)) :
    Stored φ (collectBudget s x) (collect K i g x) := by
  induction x with
  | known => exact Stored.one
  | shot j =>
    rw [collect, collectBudget]
    exact (hg j).reindex _
  | tensor x y hx hy =>
    rw [collect, collectBudget]
    exact (hx.kron hy).reindex _
  | perm _ _ hx =>
    rw [collect, collectBudget]
    exact hx.reindex _

end LeafGates

namespace SeedEstimates.ArchSlice

open LeafGates

namespace Moving

variable {B : Type} [Fintype B] {ι : B → Type} [∀ j, Finite (ι j)]
    {k T ε : ℝ} (v : Moving ι k T ε) (s : ∀ j, GrowthBudget F (v.r j).e)

/-- Place each budget on the common axes and its own passive block. -/
def renamedBudget (j : B × Fin v.N) : GrowthBudget F v.commonOrders :=
  (s j).rename (v.wireEmbedding j) v.commonOrders

/-- One budget for all leaves of this pile, independent of the page
when the individual budgets are. -/
def commonBudget (d : Pile) : GrowthBudget F v.commonOrders :=
  (Finset.univ.sup (v.renamedBudget s)).dilate (factors d)

end Moving

namespace Paired

variable [OriginalSpaceLaws] {k η T ε t H : ℝ} {w : Regime}
    {U : Ultrafilter ℕ} {τ : ℕ → ℕ} {price : ∀ i, Thermal (VolumeComparison.tick (τ i))}
    {a : ThermalSamples.Sample k U τ price} [a.c.fuel.Policy]
    [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]
    {I : a.c.fuel.SynchronizedShift a.c.fuel.A}
    {B : Type} [Fintype B] {ι : B → Type} [∀ z, Finite (ι z)]
    {M : ℕ} (v : ArchSlice.Paired a ι I w η T ε t H M)
    (s : ∀ j, GrowthBudget F (v.moving.r j).e) (n i : ℕ)
    {X : Type} [PeriodBounds.Alphabet X] {d : Pile}
    (x : SeedLeaf (v.moving.p.inputsOf ι) X d)
    (hg : ∀ j, Stored φ (s j)
      ((v.moving.r j).full (TensorBand.span n) i (TensorBand.tone k η n i)))

include hg

/-- The exact merged budget for the moving leaf in the common variables. -/
theorem fullUnit_stored :
    Stored φ (collectBudget (v.moving.renamedBudget s) x)
      (v.fullUnit v.moving.wireEmbedding n i x) := by
  unfold fullUnit
  apply collect_stored
  exact fun j => (hg j).rename (v.moving.wireEmbedding j) (v.moving.commonOrders_wire j)

/-- Storage across the entire pile. -/
theorem fullUnit_stored_uniform :
    Stored φ (v.moving.commonBudget s d) (v.fullUnit v.moving.wireEmbedding n i x) :=
  (v.fullUnit_stored s n i x hg).up (collectBudget_le _ x fun j =>
    Finset.le_sup (f := v.moving.renamedBudget s) (Finset.mem_univ j))

/-- Simultaneous storage in the same slot order as `fullUnit_common`. -/
theorem fullUnit_stored_meal {m : Menu} (hm : v.moving.prep.meal.menu = m) :
    ∀ l, Stored φ (v.moving.commonBudget s v.moving.prep.pile)
      (v.fullUnit v.moving.wireEmbedding n i
        (atSlot v.moving.prep.meal (LeafTemplates.same v.moving.prep.meal hm) l)) :=
  fun _ => v.fullUnit_stored_uniform s n i _ hg

end Paired

end SeedEstimates.ArchSlice

end
end SectionConjecture.LogBound
