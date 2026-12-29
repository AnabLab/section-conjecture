import SectionConjecture.LogBound.BoundaryCosts.CMJointCosts

/-!
# Install a moving disk with several scalar projections

Fxstart 47–69. At a fixed cast use the moving disk once, with
the order prescribed for it by the common cover. Supply per-factor
estimates on the original scalar tori and the effect of replacing one
split factor. The fixed cost follows after adding these estimates.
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

variable {p n : ℕ} {ι : Type} [Fintype ι] {b : (fest I M).Cast}
    {a : ℕ+} {r : ι → ℕ+}

/-- A realization of the moving seed, together with successive scalar
substitutions in the fixed stock. The projection degrees `a` and `r`
are specified before choosing a cast or angular data. -/
structure CubicBoard (I : c.fuel.SynchronizedShift c.fuel.A) (M : ℕ → Reg ℕ)
    (w : Regime) (ε : ℝ) (b : (fest I M).Cast) (p n : ℕ) (a : ℕ+) (r : ι → ℕ+) where
  Y : Type
  [alphabet : PeriodBounds.Alphabet Y]
  [group : AddCommGroup Y]
  P : SeedTable
  K : Type
  [field : Field K]
  ℓ : PrescribedBranch K
  σ : K →+* ℂ
  g : ∀ m, (counter k M m).GateEvaluation P (Fleet Bool K)
  d : SeedPreparation P Y
  q : Probe Y
  J : ℝ
  t : ℝ
  y : ℂ → c.fuel.A Y
  disk : SeedEstimates.Disk ℓ σ g d q J t I y w.L w.C ε b
  v : Sampling w k (ℓ.S true) (signal k b.n) p n
  put : (fest I M).hall d b.n → v.s.P v.X
  wmap : WMap put
  C : ℝ
  bills : Supply.Bills put C
  moving : Phases n
  moves : ∀ x : UnitAddTorus (Fin n) × Circle,
    v.f x.1 x.2 = put (Aface ℓ σ g d q J t I b.n (angles (moving.u.power a) moving.j x))
  phase : ι → Phases n
  majorant : ι → Torus → ℝ
  error : ι → ℝ
  estimate : ∀ i, Excess (hue Bool) (majorant i) 0 (error i)
  budget : ∑ i, error i ≤ ε
  state : UnitAddTorus (Fin n) → Finset ι → v.v.P v.Y
  start : ∀ x, state x ∅ = v.split
  finish : ∀ x, state x Finset.univ = v.scalar x
  change_one : ∀ x z i A, i ∉ A →
    dist (state x (insert i A)) (state x A) / (signal k b.n / √2) ≤
      majorant i (cubicInput phase r i x z)

attribute [instance] CubicBoard.alphabet CubicBoard.group CubicBoard.field

namespace CubicBoard

variable (D : CubicBoard I M w ε b p n a r)

/-- The clipped disk on this board. -/
def chart : ProductDisks.Chart w k p n :=
  D.v.chart D.disk D.put D.wmap D.bills

/-- Both angular estimates and both small disk estimates at the actual
replica scale. The scalar estimate uses the square of every projected
private angle. The moving one retains the sampling coordinate. -/
theorem paid {s : ℕ} (h : b.n = s + 3) :
    D.chart.R = signal k (s + 3) ∧ Cost.Paid D.chart ε := by
  refine ⟨congrArg (signal k) h, ?_⟩
  have fixed : Excess (law n) (Cost.fixed D.chart) 0 ε :=
    fixed_of_changes D.phase r D.majorant D.chart D.estimate D.budget
      D.state D.start D.finish D.change_one
  exact (D.v.install D.disk D.put D.wmap D.bills D.moves).paid fixed

/-- The sampling phase is shared, regardless of the private degree. -/
theorem motion (x : UnitAddTorus (Fin n) × Circle) :
    D.chart.f x.1 x.2 = D.put (Aface D.ℓ D.σ D.g D.d D.q D.J D.t I b.n
      (pair x.2 (angles D.moving.u D.moving.j x false ^ a.val))) := by
  rw [← angles_power]
  exact D.moves x

end CubicBoard
end
end SectionConjecture.LogBound.BoundaryCosts.Physical
