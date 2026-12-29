import SectionConjecture.LogBound.BoundaryCosts.Angles
import SectionConjecture.LogBound.SeedEstimates.Realization

/-!
# Use a prepared disk on the original marking

Supplement 3, Proposition 15, with erratum A-3. The map
extends a register by fixed auxiliary factors. It preserves all
distances, including distance to the realized centre point.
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
    {y : ℂ → c.fuel.A Y} {ε : ℝ}
    {b : (fest I M).Cast}
    {w : Regime} {n m p : ℕ}

/-- The geometric and arithmetic identifications for a moving
slot. They concern the same cast and isometric inclusion. The
motion depends on both angles, and the disk and its reference
point are kept fixed. -/
structure Install (v : ProductDisks.Chart w k p n)
    (a : SeedEstimates.Disk ℓ σ g d q J t I y w.L w.C ε b)
    (u : Roots n m) (j : Fin m) where
  signal : v.R = PeriodBounds.signal k b.n
  power : v.S = ℓ.S true
  put : (fest I M).hall d b.n → v.s.P v.X
  iso : Isometry put
  disk (s) : v.G s = put (a.f s)
  centre : v.target = put ((fest I M).target d J b (y 0))
  motion (x : UnitAddTorus (Fin n) × Circle) :
    v.f x.1 x.2 = put (Aface ℓ σ g d q J t I b.n (angles u j x))

variable {v : ProductDisks.Chart w k p n}
    {a : SeedEstimates.Disk ℓ σ g d q J t I y w.L w.C ε b}
    {u : Roots n m} {j : Fin m}

/-- The moving expression has the required bound on the
common private torus crossed with the sampling circle. -/
theorem Install.boundary (h : Install v a u j) :
    Excess ((law n).prod circleMeasure) (Cost.rim v) 0 ε := by
  refine (pull u j a.rim).mono ?_ le_rfl le_rfl
  intro x
  unfold Cost.rim sliceAt
  rw [h.motion, h.disk, h.iso.dist_eq, h.signal, h.power]
  exact le_rfl

/-- The small disk and centre estimates are pointwise on the
same factor. Supply the scalar bound on its own marginal. -/
theorem Install.paid (h : Install v a u j)
    (fixed : Excess (law n) (Cost.fixed v) 0 ε) :
    Cost.Paid v ε := by
  refine ⟨h.boundary, fixed, ?_, ?_⟩
  · intro x hx
    rw [h.disk, h.disk, h.iso.dist_eq, h.signal]
    exact a.near x (by simpa only [neg_mul] using hx)
  · rw [h.disk, h.centre, h.iso.dist_eq, h.signal]
    exact a.centre

/-- The normalized estimates on that same paid chart. -/
theorem Install.estimates (h : Install v a u j)
    (fixed : Excess (law n) (Cost.fixed v) 0 ε) :
    Nonempty (v.Estimates ε) :=
  Cost.estimates _ (h.paid fixed)

end
end SectionConjecture.LogBound.BoundaryCosts
