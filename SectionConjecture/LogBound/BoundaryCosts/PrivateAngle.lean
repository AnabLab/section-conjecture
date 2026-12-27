import SectionConjecture.LogBound.BoundaryCosts.ClippedChart

/-!
# Use one auxiliary angle on the scalar register

[S], seeds:tate and Proof-NativePanel §4. Even when the physical
roots translate with the sampling angle, the fixed register can
use one value of this angle. Freeze its translation, preserve
the prescribed private slot and winding, and project the estimate
to the private torus.
-/

set_option autoImplicit false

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

/-- Hold the translation constant at the value for the scalar factor. -/
def fixedRoots (u : Roots n m) (θ : Circle) : Roots n m where
  slot := u.slot
  wind := u.wind
  shift _ := u.shift θ
  measurable := measurable_const

omit [Digit] [OriginalSpaceLaws] in
/-- This is an equality of the private coordinates, with no assertion
about independence from a different marking. -/
theorem private_angle (u : Roots n m) (j : Fin m) (θ : Circle)
    (x : UnitAddTorus (Fin n) × Circle) :
    angles (fixedRoots u θ) j x false = angles u j (x.1, θ) false := rfl

/-- Independence can be verified separately on the evaluated gates
at this replica. It then holds through the entire seed expression. -/
theorem private_gates (r : ℕ) {x x' : Torus}
    (h : ∀ z, act ℓ σ g I x r z = act ℓ σ g I x' r z) :
    Aface ℓ σ g d q J t I r x = Aface ℓ σ g d q J t I r x' := by
  rw [Aface_eq, Aface_eq]
  unfold RecoveryOrders.serve
  rw [funext h]

variable (v : ProductDisks.Chart w k p n) (u : Roots n m) (j : Fin m)

/-- Only one evaluation of the arithmetic scalar is needed at each
private phase if its expression ignores the auxiliary coordinate. -/
theorem scalar (θ : Circle) (hR : v.R = signal k b.n)
    (put : (fest I M).hall d b.n → v.v.P v.Y) {C : ℝ} (hb : Supply.Bills put C)
    (hc : v.split = put ((fest I M).target d J b y))
    (hv : ∀ x, v.scalar x = put (Aface ℓ σ g d q J t I b.n (angles u j (x, θ))))
    (hind : ∀ x x' : Torus, x false = x' false →
      Aface ℓ σ g d q J t I b.n x = Aface ℓ σ g d q J t I b.n x')
    (ha : Excess (hue Bool)
      (fun θ => dist (Aface ℓ σ g d q J t I b.n θ)
        ((fest I M).target d J b y) / uMac k b.n) 0 ε) :
    Excess (law n) (Cost.fixed v) 0 ε := by
  have h : Tate v ℓ σ g d q J t I y b (fixedRoots u θ) j :=
    ⟨hR, put, hb.iso, hc, fun x =>
      (hv x.1).trans (congrArg put (hind _ _ (private_angle u j θ x).symm))⟩
  exact h.fixed ha

end
end SectionConjecture.LogBound.BoundaryCosts
