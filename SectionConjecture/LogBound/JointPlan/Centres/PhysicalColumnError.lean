import SectionConjecture.LogBound.JointPlan.Centres.SharedColumnError
import SectionConjecture.LogBound.TorusExpansion.ArcPosition

/-!
# The two actual point bounds and the physical factorial column

Trrank 165–196. At the ordinary point use the arithmetic test, and
on the arc use the full convergent series on a fixed smaller disc.
The threshold for the factorial slot is independent of the lift.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TorusExpansion.Interpolation

open SAV Filter Topology AV AV.Local SmallDivision Division TorusCharts TorusSamples
open Counterexample Counterexample.Original.Charts Vertical.Coefficients Counterexample.Coordinates
open OAI.NumberTheory.Transcendence Arith PeriodBounds MovingGates.Radial
open OAI.NumberTheory.RankCircuits.EC InverseChart ComplexGraph
attribute [local instance] completedAlgebra FixedField.number

variable {k : Type} [Field k] [CharZero k] {p : ℕ} [Fact p.Prime] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {o : x.Original} {P : Projector G p} {l : o.Charts P}
  {σ τ ρ : Type} {u : σ → l.T.R} {T : Tower l.sectionAtZero u}
  {W : Patch T (PadicAlgCl p)} {z : ρ → l.T.R} {I : Finset (PadicAlgCl p)}
  {V : Values l.T τ} {B : Disk l.T ℂ_[p]} {K : IntermediateField ℚ k}
  [Finite σ] [Finite ρ] [Finite τ] {R c a : ℕ}
  {Q : ArcInput (Reserved.points (Slots σ ρ P.a) τ) K I R}
  {hv : V.Fits B} {hw : Nested W B} {b : Parameters l.T.origin u}
  {A : OnTower Q.ground hv hw z b a}
  {s : l.Multiple} {d : LocalData W z I s}

/-- At the powered time, the whole analytic point has a fixed bound
uniform in the order, the embedding and the interpolation data. -/
theorem graph_point_norm (Y : Interpolation A c d) (α : Q.ground.F →+* ℂ)
    (n : ℕ) (i : Slots σ ρ P.a ⊕ τ) {t : ℂ}
    (ht : ‖t‖ < (1 / 2 : ℝ) * complexRadius Q A c) :
    ‖(arcPoint α (Y.arc n) + value (displacement α (Y.arc n)) (fun _ => t)) i‖ ≤
      Real.exp A.offset * 2 := by
  have h₀ : ‖t‖ < complexRadius Q A c := by linarith [complexRadius_pos Q A c]
  rw [Y.graph_point α n i h₀]
  exact (gauss_half (Y.arc_coeffBound α n i)).bound (fun _ => t) (fun _ => ht)

end SectionConjecture.LogBound.TorusExpansion.Interpolation

namespace SectionConjecture.LogBound.JointPlan.Centres.FactorialColumns

open OAI.NumberTheory.Transcendence Groups PadicSchanuel Encoding EncodingParameters
open Filter Scales Coding

variable (D : Band)

theorem eventually_fixed_point_bound (C : ℝ) :
    ∀ᶠ k : ℝ in atTop, C ≤ Real.exp (k ^ (D.α + 10 * D.upper)) := by
  have hg : 0 < D.α + 10 * D.upper := by
    unfold Band.α Band.upper
    linarith [D.gamma.1, D.gamma.2]
  filter_upwards [(tendsto_rpow_atTop hg).eventually_ge_atTop C] with k hk
  exact hk.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))

/-- The actual scalar register uses the factorial of the code.
Bounding its forward norm only costs the digit exponent. -/
theorem eventually_factorial_point_bound (R : ℕ) (hR : 0 < R) :
    ∀ᶠ k : ℝ in atTop,
      ((code D true R R k).H : ℝ) ≤ Real.exp (k ^ (D.α + 10 * D.upper)) := by
  filter_upwards [eventually_ge_atTop 1, code.factorial_price D true R R] with k hk hf
  let J := (code D true R R k).H
  have hfac : 1 ≤ (R.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos R
  have he : 5 * D.upper ≤ D.α + 10 * D.upper := by
    unfold Band.α Band.upper
    linarith [D.gamma.1, D.gamma.2]
  calc
    (J : ℝ) ≤ 1 + (J : ℝ) := le_add_of_nonneg_left zero_le_one
    _ ≤ (1 + (J : ℝ)) ^ R :=
      le_self_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg _)) hR.ne'
    _ ≤ (R.factorial : ℝ) * (1 + (J : ℝ)) ^ R :=
      le_mul_of_one_le_left (by positivity) hfac
    _ ≤ Real.exp (k ^ (5 * D.upper)) := hf
    _ ≤ _ := Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le hk he)

set_option maxHeartbeats 400000 in
/-- The time, ramp, factorial and all unused slots incur no error.
The hypothesis on the ideal point follows from common_point_bound or
graph_point_norm and eventually_fixed_point_bound. -/
theorem eventually_equation_error (N R : ℕ) (hR : 0 < R) (τ : ℂˣ) :
    ∀ᶠ k : ℝ in atTop, ∀ {S : MarkedWires.Shape} {h d : ℕ} {H : Ranks.Hodge h d R}
      {A : HodgeData S H} {arc : Bool} (b : Location A arc)
      (y z : A.outputVariables.α → ℂˣ) (u f : A.outputVariables.α) {E : ℝ},
      Nat.card A.outputVariables.α = N → A.jets.EquationSize (k ^ (D.τ₁ / 2)) →
      0 ≤ E → y u = z u → y f = z f →
      y (A.outputCoordinates (.inr ())) = z (A.outputCoordinates (.inr ())) →
      ‖(z u).val‖ ≤ 1 → (z f).val = ((code D true R R k).H : ℂ) →
      pointValues A z = b.point →
      (∀ j, ‖b.point j‖ ≤ Real.exp (k ^ (D.α + 10 * D.upper))) →
      (∀ j, ‖pointValues A y j - b.point j‖ ≤ Real.exp (-E)) →
      ∀ (i : Fin R) (j : S.equations.α),
      JetBound (Real.exp (-E + k ^ (D.α + 10 * D.upper + D.τ₁)))
        (normalizedJoint A i τ y u f (b.displacedEquation i j (pointValues A y)) -
          normalizedJoint A i τ z u f (b.equation i j)) := by
  filter_upwards [eventually_ge_atTop 1, eventually_shared_threshold D N 0 R τ,
    eventually_shared_loss D, eventually_factorial_point_bound D R hR] with k hk cut loss fac
  intro S h d H A arc b y z u f E card eqs hE hu hf ht hu' hf' hp hz hd i j
  obtain ⟨hQ, _, hB⟩ := cut A.outputVariables.α card
  refine (jetBound_equation_points (A := A) i τ y z u f b hQ eqs hB hE hu hf ht
    (hu'.trans (Real.one_le_exp (Real.rpow_nonneg (zero_le_one.trans hk) _))) ?_
    hp hz hd j).mono (Real.exp_le_exp.mpr (by linarith only [loss]))
  rw [hf', Complex.norm_natCast]
  exact fac

end SectionConjecture.LogBound.JointPlan.Centres.FactorialColumns
