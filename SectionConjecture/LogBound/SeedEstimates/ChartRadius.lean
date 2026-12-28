import SectionConjecture.LogBound.PriceChange.ArithmeticMoving
import SectionConjecture.LogBound.SeedEstimates.IssuedProjection

/-!
# Read every wire at the price of its compiled chart

Trsync 33–49 and trmark 397–425. A chart takes a supremum of
renamed wire budgets before charging for the number of factors.
The latter operation leaves the slopes unchanged. The same chart
price therefore works for the marked sheets and for the receiver
units, even at slots shared by several wires.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.Moving

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds Schanuel Presentation Circuit VolumeComparison HodgeBounds
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates Puiseux Arith
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Construction BoundaryCosts Schanuel.ThermalPrice PointEndpoint
open scoped Grid Alphabet Classical

local instance chartSky : InterpolationSystem := recovery.sky

variable {B : Type} [Fintype B] {ι : B → Type} [∀ j, Finite (ι j)]
    {k J ε : ℝ} {Y : Type} {K : Type} [Field K] [NumberField K]
    {v : Moving ι k J ε} (q : v.Chart Y) (ψ : K →+* qbar) (η : ℝ) (n i : ℕ)
    (j : B × Fin v.N)

local notation "d" => TensorBand.tone k η n i
local notation "c" => v.chartBudget η q ψ n i

/-- The slope on each original variable is at most its chart slope. -/
theorem Chart.wire_le (p : Option Nat.Primes) (σ : K →+* completedAt p) :
    ((v.r j).wireBudget ψ d).h p σ ≤ (c).h p σ ∘ q.wire j := by
  let s := fun j => (v.r j).wireBudget ψ d
  have h : q.renamed s j ≤ Finset.univ.sup (q.renamed s) :=
    Finset.le_sup (f := q.renamed s) (Finset.mem_univ j)
  intro x
  have hx := (GrowthBudget.le_iff.mp h).2.2 p σ (q.wire j x)
  rw [Chart.renamed, GrowthBudget.rename_h, pad_apply] at hx
  exact hx

/-- The receiver can fix one rate on this chart before choosing
the replica or the day. They change pole orders but not the slopes. -/
theorem Chart.same_rates (η' : ℝ) (n' i' : ℕ) :
    (c).h = (v.chartBudget η' q ψ n' i').h := by
  simp only [chartBudget, Chart.budget, GrowthBudget.dilate_h]
  generalize (Finset.univ : Finset (B × Fin v.N)) = t
  induction t using Finset.induction_on with
  | empty => rfl
  | insert a t ha ih =>
    simp only [Finset.sup_insert, GrowthBudget.sup_h, ih]
    rfl

/-- This is the coordinate bound used by the ordinary receiver. -/
theorem Chart.rate (y : Y) :
    LocalEstimates.Facet.Rate K (fun p σ => (c).h p σ y) ((c).slope y) :=
  ⟨fun p σ => (c).h_nonneg p σ y, (c).h_summable y, le_rfl⟩

variable (cover : ↑v.routeTest ⊆ Set.range ψ) (inputs : ∀ j, (v.r j).InputsOver ψ)
include cover inputs

/-- Take the terminal arguments from the registered slots, and keep
exactly the same cusp value at the start. -/
theorem Chart.wire_pair (p : Emb qbar) (z : Y → completedAt p.base)
    {h : Y → ℝ} (le : (c).h p.base (p.cHom.comp ψ) ≤ h)
    (hz : ∀ y, ‖z y‖ < rad q.e h y) (ne : z (q.axis false) ≠ 0) :
    (v.r j).IssuedPair ψ d p ((v.r j).cuspStart (z ∘ q.wire j)) (z ∘ q.wire j) := by
  refine Wire.issued_off_pole (fun _ hx => cover (v.routeTest_subset j hx)) (inputs j) ?_ ?_
  · intro x
    have hx := (q.wire_le ψ η n i j p.base (p.cHom.comp ψ) x).trans (le (q.wire j x))
    apply lt_of_lt_of_le (hz (q.wire j x))
    rw [rad, rad, Real.exp_le_exp, neg_le_neg_iff, ← q.orders j]
    exact div_le_div_of_nonneg_right hx (by positivity)
  · change z (q.wire j ((v.r j).s.ι none)) ≠ 0
    rw [← (v.r j).cusp, q.active]
    exact ne

end SectionConjecture.LogBound.SeedEstimates.ArchSlice.Moving
