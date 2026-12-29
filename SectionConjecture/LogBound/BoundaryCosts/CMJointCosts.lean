import SectionConjecture.LogBound.LegendreBlock.CMCommonCircle
import SectionConjecture.LogBound.BoundaryCosts.GroupedCharts

/-!
# Simultaneous scalar costs on a common circle

Fxstart 47–69, Proof-NativePanel §4. Use a separate marginal for each
scalar term. The private phases can share every coordinate. Only the
final scalar distance needs to be measurable. Before projection sum the
majorants at one common auxiliary angle, using the translated root
coordinates at the prescribed marking.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace SectionConjecture.LogBound.BoundaryCosts.Physical

noncomputable section

open MeasureTheory OAI.Analysis.Harmonic
open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit ShiftedLattice CAT
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost
open Construction JointPlan Flags Flags.PhaseTests
open VolumeComparison HodgeBounds.DiagramBounds
open ProductDisks

local instance : InterpolationSystem := recovery.sky

open scoped Classical

variable {n : ℕ} {ι : Type} [Fintype ι] (φ : ι → Phases n) (b : ι → ℕ+)
    (f : ι → Torus → ℝ)

/-- Each term reads the indicated projection of the *same* private
sample. Square only the scalar root, after applying the translation. -/
def cubicInput (i : ι) (x : UnitAddTorus (Fin n)) (t : Circle) : Torus :=
  let v := (φ i).descend (b i)
  pair t (angles v.u' v.j' (x, v.θ) false ^ 2)

/-- A single private sample gives all projected cubic angles. -/
theorem cubicInput_eq (i : ι) (x : UnitAddTorus (Fin n)) (t : Circle) :
    cubicInput φ b i x t =
      pair t ((angles (φ i).u' (φ i).j' (x, (φ i).θ) false ^ (b i).val) ^ 2) := by
  have h := ((φ i).descend_angles (b i) (x, (φ i).θ)).2
  change pair t (angles ((φ i).descend (b i)).u' ((φ i).descend (b i)).j'
    (x, (φ i).θ) false ^ 2) = _
  rw [h]
  rfl

/-- Project once, after adding the errors. The terms need not admit
measurable majorants on the private torus separately. -/
theorem cubic_sum {δ : ι → ℝ} {ε : ℝ} {g : UnitAddTorus (Fin n) → ℝ}
    (hf : ∀ i, Excess (hue Bool) (f i) 0 (δ i))
    (budget : ∑ i, δ i ≤ ε)
    (hg : AEStronglyMeasurable g (law n))
    (h : ∀ x t, g x ≤ ∑ i, f i (cubicInput φ b i x t)) :
    Excess (law n) g 0 ε := by
  let F (i : ι) (x : UnitAddTorus (Fin n) × Circle) := f i (cubicInput φ b i x.1 x.2)
  have hit (i : ι) : Excess ((law n).prod circleMeasure) (F i) 0 (δ i) := by
    let v := (φ i).descend (b i)
    exact pull_power (fixedRoots v.u' v.θ) 2 v.j' (hf i)
  have total := Excess.sum (s := Finset.univ) (f := F) (c := fun _ => 0) (e := δ)
    (fun i _ => hit i)
  have fst : MeasurePreserving Prod.fst ((law n).prod circleMeasure) (law n) :=
    measurePreserving_fst
  apply Excess.project fst hg
  exact total.mono (fun x => h x.1 x.2) (by simp) budget

/-- Replace scalar factors one at a time. An increment bound at every
intermediate point avoids a loss depending on how many factors share a
slot or how their projections are correlated. -/
theorem sum_changes {X : Type*} [PseudoMetricSpace X]
    (u : Finset ι → X) (c : ι → ℝ) {R : ℝ} (hR : 0 < R)
    (step : ∀ i A, i ∉ A → dist (u (insert i A)) (u A) / R ≤ c i) :
    dist (u Finset.univ) (u ∅) / R ≤ ∑ i, c i := by
  suffices h : ∀ A : Finset ι, dist (u A) (u ∅) / R ≤ ∑ i ∈ A, c i from h _
  intro A
  induction A using Finset.induction_on with
  | empty => simp
  | @insert i A hi ih =>
    rw [Finset.sum_insert hi]
    refine (div_le_div_of_nonneg_right (dist_triangle _ (u A) _) hR.le).trans ?_
    rw [add_div]
    exact add_le_add (step i A hi) ih

variable {w : Regime} {k ε : ℝ} {p : ℕ} (v : ProductDisks.Chart w k p n)

/-- Read the actual fixed cost against the split target. The hypotheses
are individual costs of inserting one sample at a time in its register.
No recovery of a different disk is needed for a scalar term. -/
theorem fixed_of_changes {δ : ι → ℝ}
    (hf : ∀ i, Excess (hue Bool) (f i) 0 (δ i)) (budget : ∑ i, δ i ≤ ε)
    (u : UnitAddTorus (Fin n) → Finset ι → v.v.P v.Y)
    (start : ∀ x, u x ∅ = v.split) (finish : ∀ x, u x Finset.univ = v.scalar x)
    (step : ∀ x t i A, i ∉ A →
      dist (u x (insert i A)) (u x A) / (v.R / √2) ≤ f i (cubicInput φ b i x t)) :
    Excess (law n) (Cost.fixed v) 0 ε := by
  apply cubic_sum φ b f hf budget (Cost.continuous_fixed v).aestronglyMeasurable
  intro x t
  have hs := sum_changes (u x) (fun i => f i (cubicInput φ b i x t))
    (div_pos v.signal (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2))) (step x t)
  rw [finish, start] at hs
  exact hs

end
end SectionConjecture.LogBound.BoundaryCosts.Physical
