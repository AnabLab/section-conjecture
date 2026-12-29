import SectionConjecture.LogBound.PlaneAnchor.PeriodBlocks

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.PeriodBlock

open Filter Topology Matrix

variable {X Z : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {x : X} {w : X → ℂ} {x₀ : Z} {n : Type} [Fintype n]

/-- All entries on every logarithmic sheet, with one neighbourhood
and an agreed value on the reference fibre. -/
theorem entries (D : n → PeriodBlock n x w x₀) :
    ∃ W B : X → Matrix n n ℂ,
      (∀ i j, W x i j = (D i).total j x₀) ∧
      ∀ᶠ y in 𝓝 x, ContinuousAt W y ∧ ∀ v, Complex.exp (Node.spin * v) = w y →
        (Matrix.of fun i j =>
          ∑ r, ∫ t in (0 : ℝ)..1, (D i).density j r y v t) = W y + v • B y := by
  let W := assemble (k := fun i => (D i).size) (fun i => (D i).finitePart)
  let B := assemble (k := fun i => (D i).size) (fun i => (D i).slope)
  have ha : ∀ i j, AnalyticAt ℂ (fun y => W y i j) x :=
    analytic_assemble (k := fun i => (D i).size) (U := fun i => (D i).finitePart)
      fun i j r => ((D i).expansion j r).regular
  have hc := eventually_all.mpr fun i => eventually_all.mpr fun j =>
    (ha i j).eventually_analyticAt
  have hf := eventually_all.mpr fun i => eventually_all.mpr fun j =>
    eventually_all.mpr fun r => ((D i).expansion j r).formula
  refine ⟨W, B, fun i j => (D i).total_at_face j, ?_⟩
  filter_upwards [hc, hf] with y hy hu
  refine ⟨continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j =>
    (hy i j).continuousAt, fun v hv => ?_⟩
  ext i j
  change (∑ r, ∫ t in (0 : ℝ)..1, (D i).density j r y v t) =
    (∑ r, (D i).finitePart j r y) + v * ∑ r, (D i).slope j r y
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun r _ => (hu i j r v hv).2

end SectionConjecture.LogBound.PlaneAnchor.PeriodBlock
