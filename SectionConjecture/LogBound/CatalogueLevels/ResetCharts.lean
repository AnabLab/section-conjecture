import SectionConjecture.LogBound.BoundaryCosts.PostMoving
import SectionConjecture.LogBound.CatalogueLevels.SlotLinks

/-!
# Both charts from the common geometric disk

Trcal 114–189 and trwindow 92–116. The geometric estimate in
transported coordinates is independent of the chosen marking. On
the prepared alphabet reset the sample and disk together, while the
two band targets use the actual tuple at the issued slot.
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

local instance : InterpolationSystem := recovery.sky
local instance : GlobalRecentering := GlobalRecentering.holds
local instance : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance : Arena.Facts := Arena.Facts.holds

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

private theorem move_disk {A : Arena} {U : Type} [AddCommGroup U]
    {Z : MarkedWires.Systems} {K : Region} {h d : ℕ} {Ω : Type}
    {cut : MarkedWires.Ingress Z K h d} (m₀ : MarkedFibre cut Ω) (ω : Ω)
    (X : Smooth Z.moving.α) (eM : CTag Z.moving.α K ≃+ U)
    (y₀ : A (CTag Z.moving.α K)) (y₁ t : A U) (δ ρ : ℝ)
    (hy : y₁ = run eM.toEquiv y₀)
    (hh : dist (run ((m₀.reset ω X).trans eM).toEquiv y₀) t = δ)
    (hd : δ ≤ ρ) : dist (run (m₀.placed ω X eM).toEquiv y₁) t ≤ ρ := by
  rw [hy, m₀.placed_run, hh]
  exact hd

set_option maxHeartbeats 400000 in
/-- Post the actual marking on the moving sample, while using both
changes of chart supplied by this marking for the full product.
Only the estimate in the transported frame is required. -/
def BandCharts.of_reset {F : Type} [Fintype F] {ι : F → Type} [∀ j, Finite (ι j)]
    {η J ε H : ℝ} {M : ℕ} {Ω : Type}
    (w : MarkedWires.Family W.shape (2 * f.π.a) d) (B₀ : LongBlocks W)
    (v : letI := (Y.V i).c.fuel.regular
         letI := (Y.V i).laws
         ArchSlice.Paired (Y.V i) ι (Y.V i).c.fuel.ink z η J ε (q.σ i) H M)
    (ρ : ℝ)
    {cut : MarkedWires.Ingress W (w.band ((sch₀).scale i)) (2 * f.π.a) d}
    (m₀ : MarkedFibre cut Ω) (ω : Ω) (X : Smooth W.moving.α) :
    letI := (Y.V i).c.fuel.regular
    letI := (Y.V i).laws
    let levels := (W.shape.format width).levels r.window.lambda₀
    ∀ (eM : CTag W.moving.α (w.band ((sch₀).scale i)) ≃+ v.moving.Y)
      (_eA : CTag (scalar W).α (w.band ((sch₀).scale i)) ≃+ v.scalar.Y)
      (y₀ : ((input₀).engine i).arena (bandWireAt (sch := sch₀) w levels W.moving i).X),
    v.moving.temp.width ≤ ScaleCap.width → v.scalar.temp.width ≤ ScaleCap.width →
    v.y 0 = run eM.toEquiv y₀ →
    dist y₀ (movingTarget w levels input₀ P Y.g.sheet (Register.retained u r.round).k
      (fun l => (q.σ l : ℝ)) i B₀ (renameP (w.band ((sch₀).scale i)) X.moveZ⁻¹)) ≤
      ρ / 512 * (ScaleCap.width * Real.sqrt (Real.log (seedHeight u i))) →
    BandCharts Y q W width P i w B₀ (v.post (m₀.placed ω X eM)) ρ := by
  letI := (Y.V i).c.fuel.regular
  letI := (Y.V i).laws
  intro levels eM eA y₀ hm ha hy hd
  exact ⟨⟨(m₀.moving ω).trans eM, (m₀.scalarChange ω).trans eA⟩, hm, ha,
    move_disk (A := ((input₀).engine i).arena) m₀ ω X eM y₀ (v.y 0) _ _ _ hy
      (MarkedFibre.reset_distance X w levels input₀ P Y.g.sheet (Register.retained u r.round).k
        (fun l => (q.σ l : ℝ)) i B₀ m₀ ω eM y₀) hd⟩

end
end SectionConjecture.LogBound.CatalogueLevels.PhysicalLayer
