import SectionConjecture.LogBound.LegendreBlock.CMRootCircle
import SectionConjecture.LogBound.BoundaryCosts.TateRealization

/-!
# The common order for the quadratic scalar chart

Fxstart 47–57 and trmark 214–220. Pull each of finitely many orders
back to a common circle before measuring the two chart errors.
The squared angle is used when reading the coordinate of the cubic.
The parameter of the original pass still uses the unsquared angle.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound

open Filter MeasureTheory OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink.Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds
open DiagramBounds FourierGates MarkedCharts VolumeComparison Puiseux
open MovingGates MovingGates.Vertical Adapter BoundaryCosts.Physical
open JointPlan Flags Flags.PhaseTests

namespace MovingGates.Vertical

/-- Include the prescribed order of the moving construction as well. -/
theorem common_order {ι : Type*} [Finite ι] (m : ℕ+) (e : ι → ℕ+) :
    ∃ (E b : ℕ+) (r : ι → ℕ+), E = m * b ∧ ∀ i, E = e i * r i := by
  classical
  let := Fintype.ofFinite ι
  refine ⟨m * ∏ i, e i, ∏ i, e i, fun i => m * ∏ j ∈ Finset.univ.erase i, e j, rfl, ?_⟩
  intro i
  rw [mul_left_comm (e i), Finset.mul_prod_erase _ _ (Finset.mem_univ i)]

/-- The quotient of the projected private angle is independent of the
chosen divisor e of the common order. -/
theorem rootHalo_project (e b : ℕ+) (θ : Circle) :
    (rootHalo e).turn (θ ^ b.val) = (rootHalo (e*b)).turn θ := by
  rw [rootHalo_turn, rootHalo_turn, ← pow_mul, Nat.mul_comm]
  rfl

/-- The parameter of each cubic on the common circle. In particular
one can use S false = Ck / 2 simultaneously for all scalar factors. -/
theorem projected_square {E e b : ℕ+} (h : E = e*b) (S : Bool → ℝ) (θ : Circle) :
    ((vertical e S (θ ^ b.val)) ^ e.val) ^ 2 =
      (Real.exp (-(2 * S false)) : ℂ) / ((rootHalo E).turn (θ ^ 2) : ℂ) := by
  subst E
  rw [← vertical_project, ← pow_mul _ b.val e.val, Nat.mul_comm b.val]
  change ((vertical (e*b) S θ) ^ (e*b).val) ^ 2 = _
  have sq := vertical_power (e*b) 2 S θ
  rw [show (2 : ℕ+).val = 2 by rfl] at sq
  rw [← pow_mul, Nat.mul_comm, pow_mul, sq, vertical_pow]
  simp only [deeper, show (2 : ℕ+).val = 2 by rfl, Nat.cast_ofNat]

/-- The entire family has a prescribed common absolute value, and for
each member the actual phase on its root cover has uniform law. -/
theorem simultaneous {ι : Type*} [Finite ι] (m : ℕ+) (e : ι → ℕ+)
    (C k : ℝ) (S : Bool → ℝ) (depth : S false = C*k/2) :
    ∃ (E b : ℕ+) (r : ι → ℕ+), E = m * b ∧
      (∀ θ, (vertical E S θ) ^ b.val = vertical m S (θ ^ b.val)) ∧
      ∀ i, E = e i * r i ∧
        MeasurePreserving (fun θ : Circle => θ ^ (r i).val) circleMeasure circleMeasure ∧
        MeasurePreserving (fun θ : Circle => (θ ^ (r i).val) ^ 2) circleMeasure circleMeasure ∧
        ∀ θ, ((vertical (e i) S (θ ^ (r i).val)) ^ (e i).val) ^ 2 =
          (Real.exp (-(C*k)) : ℂ) / ((rootHalo E).turn (θ ^ 2) : ℂ) := by
  obtain ⟨E, b, r, h, hr⟩ := common_order m e
  refine ⟨E, b, r, h, fun θ => by rw [h, vertical_project], fun i =>
    ⟨hr i, circle_pow _, (circle_pow 2).comp (circle_pow (r i)), fun θ => ?_⟩⟩
  rw [projected_square (hr i), depth, show 2 * (C*k/2) = C*k by ring]

end MovingGates.Vertical

namespace BoundaryCosts.Physical

variable {n : ℕ} (φ : Phases n)

/-- Change only the projection of the private scalar root. All rotations
of the board and all moving angles stay fixed. -/
def Phases.descend (b : ℕ+) : Phases n :=
  { φ with u' := φ.u'.power b }

/-- Descent keeps the moving input and projects the scalar input. -/
theorem Phases.descend_angles (b : ℕ+) (x : UnitAddTorus (Fin n) × Circle) :
    angles (φ.descend b).u (φ.descend b).j x = angles φ.u φ.j x ∧
    angles (φ.descend b).u' (φ.descend b).j' (x.1, φ.θ) =
      pair φ.θ (angles φ.u' φ.j' (x.1, φ.θ) false ^ b.val) :=
  ⟨rfl, angles_power φ.u' b φ.j' _⟩

/-- Compare with a scalar expressed on the cubic coordinate rather
than on the parameter of the pass. This concerns the estimate only.
The arithmetic gates are still evaluated on the original pass. -/
theorem Phases.cubic_cost {g : UnitAddTorus (Fin n) → ℝ} {f : Torus → ℝ}
    {B ε : ℝ} (b : ℕ+) (hf : Excess (hue Bool) f B ε)
    (hg : AEStronglyMeasurable g (law n))
    (h : ∀ x t, g x ≤ f (pair t
      (angles (φ.descend b).u' (φ.descend b).j' (x, φ.θ) false ^ 2))) :
    Excess (law n) g B ε :=
  fixed_power (φ.descend b).u' 2 (φ.descend b).j' φ.θ hf hg h

end BoundaryCosts.Physical

namespace SeedEstimates.CuspRoute

open BoundaryCosts

/-- On the descended marking, evaluation of the scalar parameter at
the first vertex gives the *same* value on the common root circle
regardless of the order of this particular route. -/
theorem common_cubic {X : Type} (v : CuspRoute X)
    (start : v.r.centre 0 = v.S.c) (arc : v.r.arc 0 = Polynomial.X)
    (P : Pool) (order : P.e = v.M.e) (S : Bool → ℝ) (σ : qbar →+* ℂ)
    {n : ℕ} (φ : Phases n) {E b : ℕ+} (he : E = P.e*b)
    (x : UnitAddTorus (Fin n))
    (wet : ∀ j f, Absolute σ (P.tint S (pair 1
      (angles (φ.descend b).u' (φ.descend b).j' (x, φ.θ) false)) ∘ cuspSlot) (v.fibre j f))
    (cusp : v.S.c = 0) {t : v.S.C.B} (ht : t = -(v.S.C.w ^ 2)) :
    let δ := evalMarkings σ _ wet 0
    let θ := angles φ.u' φ.j' (x, φ.θ) false
    δ (algebraMap v.S.C.B v.M.F.A t) = -((Real.exp (-(2 * S false)) : ℂ) /
      ((rootHalo E).turn (θ ^ 2) : ℂ)) := by
  intro δ θ
  have h := negative_square v start arc P order S σ _ wet cusp ht
  have eq : angles (φ.descend b).u' (φ.descend b).j' (x, φ.θ) false = θ ^ b.val := by
    rw [(φ.descend_angles b (x, φ.θ)).2]
    rfl
  have turn : (rootHalo P.e).turn ((θ ^ b.val) ^ 2) = (rootHalo E).turn (θ ^ 2) := by
    rw [he, ← rootHalo_project, ← pow_mul, ← pow_mul, Nat.mul_comm]
  exact h.trans (by rw [eq, turn])

end SeedEstimates.CuspRoute

end SectionConjecture.LogBound
end
