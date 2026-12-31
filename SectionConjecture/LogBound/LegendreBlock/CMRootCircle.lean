import SectionConjecture.LogBound.BoundaryCosts.PrivateAngle
import SectionConjecture.LogBound.TateSeeds.TateRadius

/-!
# The scalar cusp on the common root circle

Fxstart 10–26 and 47–57, trmark 214–220. The auxiliary factor
has Legendre parameter −w² on the line with coordinate w. Its
private angle must be squared together with the translation of the
marking. The sampling angle, and all the other drawings made from
the same sample, need no change.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound

open MeasureTheory OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink.Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds
open DiagramBounds FourierGates MarkedCharts VolumeComparison Puiseux
open MovingGates MovingGates.Vertical Adapter BoundaryCosts.Physical
open JointPlan Flags Flags.PhaseTests

namespace JointPlan.Roots

variable {d m : ℕ} (u : Roots d m) (a : ℕ+)

/-- Project every private input of this occurrence by the same power.
In particular a translation depending on the boundary phase also winds. -/
def power : Roots d m where
  slot := u.slot
  wind j := u.wind j * a
  shift θ j := u.shift θ j ^ a.val
  measurable := Measurable.of_eval fun j =>
    ((measurable_pi_apply j).comp u.measurable).pow_const a.val

/-- The new private coordinate is the indicated power of the old one. -/
theorem read_power (x : UnitAddTorus (Fin d) × Circle) (j : Fin m) :
    ((u.power a).read x).1 j = (u.read x).1 j ^ a.val := by
  change u.shift x.2 j ^ a.val * (x.1 (u.slot j)).toCircle ^ ((u.wind j).val * a.val) =
    (u.shift x.2 j * (x.1 (u.slot j)).toCircle ^ (u.wind j).val) ^ a.val
  rw [mul_pow, pow_mul]

/-- Two projections have the same reading as their product. -/
theorem read_power_mul (b : ℕ+) (x : UnitAddTorus (Fin d) × Circle) :
    ((u.power a).power b).read x = (u.power (a*b)).read x := by
  refine Prod.ext (funext fun j => ?_) rfl
  rw [read_power, read_power, read_power, ← pow_mul]
  rfl

end JointPlan.Roots

namespace BoundaryCosts

variable {d m : ℕ} (u : Roots d m) (a : ℕ+) (j : Fin m)

/-- Only the private coordinate changes. -/
theorem angles_power (x : UnitAddTorus (Fin d) × Circle) :
    angles (u.power a) j x = pair x.2 (angles u j x false ^ a.val) := by
  unfold angles
  rw [Roots.read_power]
  rfl

/-- The joint law for the sampling phase and the powered private
coordinate still holds with a translation depending on that phase. -/
theorem law_pair_power :
    MeasurePreserving
      (fun x : UnitAddTorus (Fin d) × Circle => pair x.2 (angles u j x false ^ a.val))
      ((law d).prod circleMeasure) (hue Bool) := by
  simp_rw [← angles_power]
  exact law_pair _ _

/-- Keep the same two-dimensional excess estimate under the projection
from the common cover. -/
theorem pull_power {f : Torus → ℝ} {b ε : ℝ} (h : Excess (hue Bool) f b ε) :
    Excess ((law d).prod circleMeasure)
      (fun x => f (pair x.2 (angles u j x false ^ a.val))) b ε :=
  h.pull (law_pair_power u a j)

/-- Freeze the auxiliary phase for the scalar test. The estimate on
the private torus uses the same slot as the moving factor. -/
theorem fixed_power {f : Torus → ℝ} {g : UnitAddTorus (Fin d) → ℝ} {b ε : ℝ}
    (θ : Circle) (h : Excess (hue Bool) f b ε)
    (hg : AEStronglyMeasurable g (law d))
    (bound : ∀ x t, g x ≤ f (pair t (angles u j (x, θ) false ^ a.val))) :
    Excess (law d) g b ε := by
  have fst : MeasurePreserving Prod.fst ((law d).prod circleMeasure) (law d) :=
    measurePreserving_fst
  apply Excess.project fst hg
  refine (pull_power (fixedRoots u θ) a j h).mono ?_ le_rfl le_rfl
  intro x
  exact bound x.1 x.2

end BoundaryCosts

namespace MovingGates.Vertical

/-- Change depth only in the private variable. -/
def deeper (S : Bool → ℝ) (a : ℕ+) : Bool → ℝ
  | true => S true
  | false => a.val * S false

/-- Raising the root multiplies the depth and raises its phase. -/
theorem vertical_power (e a : ℕ+) (S : Bool → ℝ) (θ : Circle) :
    (vertical e S θ) ^ a.val = vertical e (deeper S a) (θ ^ a.val) := by
  have ex : (a.val : ℝ) * -(S false / e.val) = -(deeper S a false / e.val) := by
    rw [mul_neg, ← mul_div_assoc]
    rfl
  rw [vertical, vertical, rim, rim, mul_pow, ← Complex.ofReal_pow, ← Real.exp_nat_mul,
    ex, Circle.coe_pow]

/-- Project to any divisor of the common order. This statement compares
the complex roots themselves, including their moduli. -/
theorem vertical_project (e b : ℕ+) (S : Bool → ℝ) (θ : Circle) :
    (vertical (e*b) S θ) ^ b.val = vertical e S (θ ^ b.val) := by
  have he : (e.val : ℝ) ≠ 0 := by exact_mod_cast e.pos.ne'
  have hb : (b.val : ℝ) ≠ 0 := by exact_mod_cast b.pos.ne'
  have ex : (b.val : ℝ) * -(S false / ((e*b).val : ℝ)) = -(S false / e.val) := by
    change (b.val : ℝ) * -(S false / ((e.val*b.val : ℕ) : ℝ)) = _
    rw [Nat.cast_mul]
    field_simp
  rw [vertical, vertical, rim, rim, mul_pow, ← Complex.ofReal_pow, ← Real.exp_nat_mul,
    ex, Circle.coe_pow]

/-- Taking the power and descending the root commute. This is used
with a = 2 and b the integral ratio of the orders. -/
theorem vertical_project_power (e b a : ℕ+) (S : Bool → ℝ) (θ : Circle) :
    ((vertical (e*b) S θ) ^ b.val) ^ a.val =
      vertical e (deeper S a) (θ ^ (b*a).val) := by
  rw [vertical_project, vertical_power, ← pow_mul]
  rfl

/-- The inverse angular quotient commutes with powers. -/
theorem rootHalo_power (e a : ℕ+) (θ : Circle) :
    (rootHalo e).turn (θ ^ a.val) = (rootHalo e).turn θ ^ a.val := by
  rw [rootHalo_turn, rootHalo_turn, inv_pow, ← pow_mul, ← pow_mul, Nat.mul_comm a.val]

end MovingGates.Vertical

namespace SeedEstimates.CuspRoute

variable {X : Type} (v : CuspRoute X) (start : v.r.centre 0 = v.S.c)
    (arc : v.r.arc 0 = Polynomial.X) (P : Pool) (order : P.e = v.M.e)
    (S : Bool → ℝ) (σ : qbar →+* ℂ) (θ : Circle)
    (wet : ∀ j f, Absolute σ (P.tint S (pair 1 θ) ∘ cuspSlot) (v.fibre j f))

include start arc order in
/-- Read the actual displacement of the first vertex, then take a
power. This evaluation uses the original restricted marking. -/
theorem powered_displacement (a : ℕ+) :
    let δ := evalMarkings σ (P.tint S (pair 1 θ) ∘ cuspSlot) wet 0
    let z := Jet.coord v.S.C v.M.F - Jet.origin v.S.C v.M.F v.S.c
    δ (z ^ a.val) = (Real.exp (-(deeper S a false)) : ℂ) /
      ((rootHalo P.e).turn (θ ^ a.val) : ℂ) := by
  intro δ z
  have h : δ z = vertical P.e S θ ^ P.e.val := by
    dsimp only [δ, z]
    rw [map_sub, first_radius v start arc P order S σ θ wet, add_sub_cancel_left, vertical_pow]
  rw [map_pow, h, ← pow_mul, Nat.mul_comm, pow_mul, vertical_power, vertical_pow]

include start arc order in
/-- At the cusp 0 the parameter of the cubic is the negative
square of the actual coordinate. Its depth is twice the private
depth. The expression is uniform in the common root order. -/
theorem negative_square (cusp : v.S.c = 0) {t : v.S.C.B} (ht : t = -(v.S.C.w ^ 2)) :
    let δ := evalMarkings σ (P.tint S (pair 1 θ) ∘ cuspSlot) wet 0
    δ (algebraMap v.S.C.B v.M.F.A t) = -((Real.exp (-(2 * S false)) : ℂ) /
      ((rootHalo P.e).turn (θ ^ 2) : ℂ)) := by
  intro δ
  have h := powered_displacement v start arc P order S σ θ wet 2
  dsimp only at h
  rw [cusp, map_zero, sub_zero] at h
  rw [ht, map_neg, map_pow, map_neg]
  congr 1

end SeedEstimates.CuspRoute

end SectionConjecture.LogBound
end
