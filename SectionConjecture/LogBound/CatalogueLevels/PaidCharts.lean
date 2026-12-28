import SectionConjecture.LogBound.CatalogueLevels.PostedOrder
import SectionConjecture.LogBound.BoundaryCosts.AllResets

/-!
# The measured centre and both band charts at each marking

The moving output of the paid line and the central flag are expressed
in the same alphabet. Use the measured discrepancy to install both
charts before selecting a cast. Only the error between the split and
full products is needed for the final comparison.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.CatalogueLevels.PhysicalLayer

noncomputable section

open SAV AV SmallDivision Counterexample.Coordinates.Prepared
open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open Filter Topology Flags JointPlan Realization RowAssembly.Lists JointInputs RetainedTests
open MeasuredFlags OAI.AlgebraicGeometry.ZilberPink.Nonstandard

attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  {E : IntermediateField f.π.F ℂ_[p]} {l : o.Charts f.π.toProjector}
  {s : l.Multiple} {D : s.Ring c}
  {B : Disk l.T ℂ_[p]} {t : ℕ}

variable [NumberField f.π.F] [Algebra f.π.F ℂ]
  {d : ℕ} {R : Roof qbar Set.univ}

open Schanuel HodgeBounds HodgeBounds.DiagramBounds Schanuel.ThermalPrice
open Construction BoundaryCosts PriceBounds SeedEstimates SeedEstimates.ArchSlice
open OAI.AlgebraicGeometry.ZilberPink
open scoped Grid Alphabet

local instance paidChartsInterpolationSystem : InterpolationSystem := recovery.sky
local instance paidChartsGlobalRecentering : GlobalRecentering := GlobalRecentering.holds
local instance paidChartsOriginalSpaceLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance paidChartsArenaFacts : Arena.Facts := Arena.Facts.holds

variable {a : RowAssembly.Lists r E D B t d R} {place : Reverse.Place p}
  {ha : r.Affine} {hc : a.Costs place} {z : Construction.Regime} {sel : ℕ → ℕ → ℕ → ℕ}
  {u : ((RowAssembly.Lists.design ha hc z).plan.experiments sel).s.Schedule}

open PassiveWindows ProductDisks

variable {N l₀ : ℕ} {Y : PhysicalLayer u N l₀}
  {a₁ s₁ : ℝ} {ready : ℕ → ℚ → ℚ → ℕ → Prop}
  (q : (Register.retained u r.round).RetainedPair r.window.toBand Y.L ready a₁ s₁)
variable {W : MarkedWires.Systems} {width : ℝ} {P : ℕ} {q}

open ProbeProducts Grid
open ActiveRegister
attribute [local instance] MarkedWires.Family.first MarkedWires.Family.second

variable {i : ℕ}

local notation "input₀" => ThermalSamples.input u Y.V Y.free
local notation "sch₀" => Register.schedule u r.round

open JointPlan.Centres Groups DigitWindows
open Transport Schanuel.Circuit ValuedLattice

private theorem pull_root {A : Arena} {M Y : Type} (e : M ≃ Y)
    (x : A Y) (t : A M) {κ ρ k : ℝ} (cost : κ ≤ ρ / 512 * ScaleCap.width)
    (root : dist x (run e t) ≤ κ * Real.sqrt (Real.log k)) :
    dist (run (invG e) x) t ≤ ρ / 512 * (ScaleCap.width * Real.sqrt (Real.log k)) := by
  rw [← dist_run e, run_inv', ← mul_assoc]
  exact root.trans (mul_le_mul_of_nonneg_right cost (Real.sqrt_nonneg _))

set_option maxHeartbeats 400000 in
/-- Keep the placement, the original gate readings and their common
cast event. For each mark both coordinates of the full product use
that mark, even when its moving placement repeats. -/
theorem BandCharts.at_paid_root
    {F : Type} [Fintype F] {ι : F → Type} [∀ j, Finite (ι j)]
    {η J ε H : ℝ} {M : ℕ} {Ω : Type}
    (w : MarkedWires.Family W.shape (2 * f.π.a) d) (B₀ : LongBlocks W)
    (v : letI := (Y.V i).c.fuel.regular
         letI := (Y.V i).laws
         ArchSlice.Paired (Y.V i) ι (Y.V i).c.fuel.ink z η J ε (q.σ i) H M)
    (ρ : ℝ)
    {cut : MarkedWires.Ingress W (w.band ((sch₀).scale i)) (2 * f.π.a) d}
    (m₀ : MarkedFibre cut Ω) (X : Smooth W.moving.α)
    (he : 0 < ε) (inner : seedDomain (u := u) i) {κ : ℝ}
    (cost : κ ≤ ρ / 512 * ScaleCap.width) :
    letI := (Y.V i).c.fuel.regular
    letI := (Y.V i).laws
    let levels := (W.shape.format width).levels r.window.lambda₀
    let K := w.band ((sch₀).scale i)
    let Pt := movingTarget w levels input₀ P Y.g.sheet (Register.retained u r.round).k
      (fun l => (q.σ l : ℝ)) i B₀ (renameP K X.moveZ⁻¹)
    ∀ (eM : CTag W.moving.α (w.band ((sch₀).scale i)) ≃+ v.moving.Y)
      (eA : CTag (scalar W).α (w.band ((sch₀).scale i)) ≃+ v.scalar.Y)
      (_hm : v.moving.temp.width ≤ ScaleCap.width) (_ha : v.scalar.temp.width ≤ ScaleCap.width),
      dist (v.y 0) (run eM.toEquiv Pt) ≤ κ * Real.sqrt (Real.log (seedHeight u i)) →
      (∀ᶠ c in (Y.V i).c.fuel.ink.season.L, v.AllResets he inner c) ∧
      ∀ ω : Ω, let post := v.post (m₀.placed ω X eM)
        ∃ chart : BandCharts Y q W width P i w B₀ post ρ,
          chart.val.1 = ((renameP K X.moveZ⁻¹).trans eM).trans (m₀.placed ω X eM) ∧
          chart.val.2 = (m₀.scalarChange ω).trans eA ∧
          post.move.gates = v.move.gates ∧ post.scalar.prep = v.scalar.prep ∧
          ∀ D : Display W.shape,
            let T := targets w levels input₀ P Y.g.sheet (Register.retained u r.round).k
              (fun l => (q.σ l : ℝ)) i D B₀ chart.val.1 chart.val.2
            ∀ x, dist T.product x ≤
                ρ / 512 * (ScaleCap.width * Real.sqrt (Real.log (seedHeight u i))) →
              ∃ l : Link (post.seed he inner) x ρ, l.e = T.e ∧ l.v = T.scalar := by
  let := (Y.V i).c.fuel.regular
  let := (Y.V i).laws
  intro levels K Pt eM eA hm ha root
  let y₀ := run (invG eM.toEquiv) (v.y 0)
  have hy : v.y 0 = run eM.toEquiv y₀ := (run_inv' eM.toEquiv (v.y 0)).symm
  have hd : dist y₀ Pt ≤
      ρ / 512 * (ScaleCap.width * Real.sqrt (Real.log (seedHeight u i))) :=
    pull_root eM.toEquiv (v.y 0) Pt cost root
  refine ⟨v.all_resets he inner, ?_⟩
  intro ω post
  let chart := BandCharts.of_reset (q := q) (width := width) (P := P)
    w B₀ v ρ m₀ ω X eM eA y₀ hm ha hy hd
  have order := BandCharts.order_of_reset (q := q) (width := width) (P := P) (i := i)
    w B₀ v ρ m₀ ω X eM eA y₀ hm ha hy hd
  refine ⟨chart, ?_, ?_, ?_, ?_, ?_⟩
  · exact order.1
  · exact order.2
  · rfl
  · rfl
  intro D T x near
  exact ⟨post.linkAt he inner T hm ha chart.property.2.2 near, rfl, rfl⟩

end
end SectionConjecture.LogBound.CatalogueLevels.PhysicalLayer
