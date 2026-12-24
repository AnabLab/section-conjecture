import SectionConjecture.LogBound.BoundaryCosts.Transfer
import SectionConjecture.LogBound.SeedEstimates.Constant

/-!
# The constant scalar term

[S], `seeds:tate`, and Supplement 3, Proposition 15 (P2).
Keep the single flag fixed throughout the comparison.
-/

namespace SectionConjecture.LogBound.BoundaryCosts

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
open scoped Alphabet

variable [Digit] [OriginalSpaceLaws]
    {Y : Type} [PeriodBounds.Alphabet Y] [AddCommGroup Y] {P : SeedTable}
    {k : ℝ} {c : GateScale k}
    [c.fuel.Policy] [Fact (FlagTests.FlagTemplateLaws c.fuel.C)]
    {K : Type} [Field K] {ℓ : PrescribedBranch K} {σ : K →+* ℂ} {M : ℕ → Reg ℕ}
    {g : ∀ n, (counter k M n).GateEvaluation P (Fleet Bool K)}
    {d : SeedPreparation P Y} {q : Probe Y} {J t : ℝ}
    {I : c.fuel.SynchronizedShift c.fuel.A}
    {y : c.fuel.A Y} {ε : ℝ}
    {b : (fest I M).Cast}
    {w : Regime} {n m p : ℕ}

/-- A register with a single realized flag at this replica.
The extra physical angle in the evaluation can be ignored by
the diagram. Its value is free in the equality for the scalar
term. The private angles can occur also in the moving term. -/
structure Tate (v : ProductDisks.Chart w k p n)
    (ℓ : PrescribedBranch K) (σ : K →+* ℂ)
    (g : ∀ n, (counter k M n).GateEvaluation P (Fleet Bool K))
    (d : SeedPreparation P Y) (q : Probe Y) (J t : ℝ) (I : c.fuel.SynchronizedShift c.fuel.A)
    (y : c.fuel.A Y) (b : (fest I M).Cast) (u : Roots n m) (j : Fin m) where
  signal : v.R = PeriodBounds.signal k b.n
  put : (fest I M).hall d b.n → v.v.P v.Y
  iso : Isometry put
  centre : v.split = put ((fest I M).target d J b y)
  value (x : UnitAddTorus (Fin n) × Circle) :
    v.scalar x.1 = put (Aface ℓ σ g d q J t I b.n (angles u j x))

variable {v : ProductDisks.Chart w k p n} {u : Roots n m} {j : Fin m}

/-- Use the pre-clipping estimate of `SeedEstimates.constant`
for this particular realization. Remove the auxiliary circle by
projection. The estimate remains valid when the two diagram
expressions use common coordinates. -/
theorem Tate.fixed (h : Tate v ℓ σ g d q J t I y b u j)
    (ha : Excess (hue Bool)
      (fun θ => dist (Aface ℓ σ g d q J t I b.n θ)
        ((fest I M).target d J b y) / uMac k b.n) 0 ε) :
    Excess (law n) (Cost.fixed v) 0 ε := by
  have hfst : MeasurePreserving Prod.fst ((law n).prod circleMeasure) (law n) :=
    measurePreserving_fst
  apply Excess.project hfst (Cost.continuous_fixed v).aestronglyMeasurable
  refine (pull u j ha).mono ?_ le_rfl le_rfl
  intro x
  rw [Function.comp_apply, Cost.fixed, h.value, h.centre, h.iso.dist_eq, h.signal]
  exact le_rfl

end
end SectionConjecture.LogBound.BoundaryCosts
