import SectionConjecture.LogBound.BoundaryCosts.TreeSamples
import SectionConjecture.LogBound.BoundaryCosts.GroupedCharts

/-!
# Sampled template cost at the two installed private angles

Proof-NativePanel §4 and Proof-TemplateProducts §§2, 6. The
array and scalar are the operands of the paid chart, and the
representatives on the trays are the ones in its finite program.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.BoundaryCosts.Seeds.Realized

noncomputable section

open Filter Topology MeasureTheory OAI.Analysis.Harmonic
open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit ShiftedLattice CAT
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost
open Construction JointPlan Flags Flags.PhaseTests
open VolumeComparison HodgeBounds.DiagramBounds
open ProductDisks FinitePanels

local instance : InterpolationSystem := recovery.sky

open HodgeBounds
open scoped Alphabet

variable [Digit] [OriginalSpaceLaws] {k : ℝ} {c : GateScale k}
    [c.fuel.Policy] [Fact (FlagTests.FlagTemplateLaws c.fuel.C)]
    {I : c.fuel.SynchronizedShift c.fuel.A} {M : ℕ → Reg ℕ} {w : Regime} {ε : ℝ}
    {s : Seeds I M w ε} {b : (fest I M).Cast} {P n : ℕ}
    (a : s.Realized b P n) (d : s.Disk b)
    {p : Factors (a.chart d)} {γ : Type} {E : SignalTerms.Tree γ}
    {f : γ → Circle → a.v.s.P a.v.X} {z : UnitAddTorus (Fin n)}

local notation "moving" => Aface s.ℓ s.σ s.g s.d s.q s.J s.t I b.n
local notation "fixed" => Aface s.ℓ' s.σ' s.g' s.d' s.q' s.J' s.t' I b.n

/-- The exact template spool gives the same full array as the
analytic existence proof. No choices of windows are involved. -/
theorem bends_eq (u : Factors.TreeSamples p z E f)
    (h : ∀ θ, E.value (fun l => f l θ) = a.put (moving (angles a.u a.j (z, θ)))) :
    a.v.s.bends p.t p.x = a.v.A z := by
  apply p.bends_eq_of_array z
  exact u.exact_array fun θ => (h θ).trans (a.moves (z, θ)).symm

/-- Transfer the moving and scalar tests on the actual installed
angles to the cost of this program, charging the target separately. -/
theorem template_cost (u : Factors.TreeSamples p z E f) {e e' : ℝ}
    (h : ∀ θ, dist (E.value (fun l => f l θ)) (a.put (moving (angles a.u a.j (z, θ)))) ≤ e)
    (ha : dist (a.v.v.place (X := a.v.Y) p.q p.a) (a.put' (fixed (angles a.u' a.j' (z, a.θ)))) ≤ e') :
    p.program.cost z ≤ (e + e') +
      (dist (a.put ((fest I M).target s.d s.J b (s.y 0))) (a.v.s.place (X := a.v.X) p.t p.y) +
       dist a.v.split (a.v.v.place (X := a.v.Y) p.q p.b)) := by
  refine u.cost (ε := e) (δ := e') ?_ ?_
  · intro θ
    change dist _ (a.v.f z θ) ≤ e
    exact (a.moves (z, θ)).symm ▸ h θ
  · change dist _ (a.v.scalar z) ≤ e'
    rwa [a.scalar]

/-- Only the individual column errors on the installed circle
and one scalar error are needed, also for long template trees. -/
theorem template_cost_of_leaves (u : Factors.TreeSamples p z E f) {e e' : ℝ}
    {g : γ → Circle → a.v.s.P a.v.X}
    (target : ∀ θ, E.value (fun l => g l θ) = a.put (moving (angles a.u a.j (z, θ))))
    (close : ∀ l θ, dist (f l θ) (g l θ) ≤ e)
    (ha : dist (a.v.v.place (X := a.v.Y) p.q p.a) (a.put' (fixed (angles a.u' a.j' (z, a.θ)))) ≤ e') :
    p.program.cost z ≤ (e + e') +
      (dist (a.put ((fest I M).target s.d s.J b (s.y 0))) (a.v.s.place (X := a.v.X) p.t p.y) +
       dist a.v.split (a.v.v.place (X := a.v.Y) p.q p.b)) := by
  refine a.template_cost d u (e := e) ?_ ha
  intro θ
  rw [← target θ]
  exact E.perturb fun l => close l θ

end
end SectionConjecture.LogBound.BoundaryCosts.Seeds.Realized
