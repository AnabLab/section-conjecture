import SectionConjecture.LogBound.JointPlan.Centres.PhysicalColumnError

/-!
# The two errors entering a scalar correction

Use the same cutoff for the equation columns and the copied Lie
monomials. Only the ideal point needs a logarithm consistent with the
horizontal graph. At the displaced point the polynomial is evaluated
directly on the marked Lie slots.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres.FactorialColumns

open OAI.NumberTheory.Transcendence Groups PadicSchanuel Encoding EncodingParameters
open Equations.Jet Filter Scales Coding

variable (D : Band)

set_option maxHeartbeats 400000 in
theorem eventually_column_errors (N d R : ℕ) (hR : 0 < R) (τ : ℂˣ) :
    ∀ᶠ k : ℝ in atTop, ∀ {S : MarkedWires.Shape} {h : ℕ} {H : Ranks.Hodge h d R}
      {A : HodgeData S H} {arc : Bool} (b : Location A arc)
      (y z : A.outputVariables.α → ℂˣ) (u f : A.outputVariables.α) {E : ℝ},
      Nat.card A.outputVariables.α = N → A.jets.EquationSize (k ^ (D.τ₁ / 2)) →
      0 ≤ E → y u = z u → y f = z f →
      y (A.outputCoordinates (.inr ())) = z (A.outputCoordinates (.inr ())) →
      ‖(z u).val‖ ≤ 1 → (z f).val = ((code D true R R k).H : ℂ) →
      pointValues A z = b.point →
      (∀ j, ‖b.point j‖ ≤ Real.exp (k ^ (D.α + 10 * D.upper))) →
      (∀ j, ‖pointValues A y j - b.point j‖ ≤ Real.exp (-E)) →
      ∀ (i : Fin R) (L : A.outputVariables.α → ℂ),
      let T := torusAt b τ z L u f
      let price := Real.exp (-E + k ^ (D.α + 10 * D.upper + D.τ₁))
      (∀ j, JetBound price
        (normalizedJoint A i τ y u f (b.displacedEquation i j (pointValues A y)) -
          normalizedJoint A i τ z u f (b.equation i j))) ∧
      ∀ μ, JetBound price
        (logTaylor i.val τ y (sharedPolynomial A u f (liePolynomial A μ)) -
          (T.outputChange i).symm (copiedMultiplier T i μ)) := by
  filter_upwards [eventually_equation_error D N R hR τ, eventually_ge_atTop 1,
    eventually_shared_threshold D N d R τ, eventually_shared_loss D,
    eventually_factorial_point_bound D R hR] with k eq hk cut loss fac
  intro S h H A arc b y z u f E card eqs hE hu hf ht hu' hf' hp hz hd i L T price
  refine ⟨eq b y z u f card eqs hE hu hf ht hu' hf' hp hz hd i, ?_⟩
  intro μ
  obtain ⟨hQ, hdeg, hB⟩ := cut A.outputVariables.α card
  unfold T
  rw [← logTaylor_copiedMultiplier i τ z u f b L hp μ]
  refine (jetBound_shared_points (A := A) i τ y z u f hQ hB hE hu hf
    (hu'.trans (Real.one_le_exp (Real.rpow_nonneg (zero_le_one.trans hk) _))) ?_
    (by rw [hp]; exact hz) (by rw [hp]; exact hd) _
    (size_liePolynomial A μ hdeg)).mono (Real.exp_le_exp.mpr (by linarith only [loss]))
  rw [hf', Complex.norm_natCast]
  exact fac

end SectionConjecture.LogBound.JointPlan.Centres.FactorialColumns
