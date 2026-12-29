import SectionConjecture.LogBound.ReceiverSize.Counts

/-!
# Scaled cost of the terminal receiver page

Trwindow 314–358 and trchoice 96–116. The fixed offset may depend on the
chosen arithmetic point and encoding. Only the two ramp depths contribute
to the coefficient of the growing Taylor cutoff. This separates the
estimate supplied by `ReceiverSize.fixed_of_radii` from the two actual
radii of `evaluatedToward`. The collected final correction is outside
this ordered run.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.ReceiverSize

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Groups
open OAI.NumberTheory.Transcendence.PadicSchanuel
open Polylogarithm TorusActions TorusCovariance TerminalFrames LocalWeights
open LocalWeights.UltrametricAbsoluteValue MarkedWires EndpointFlags ReceiverRamp
open Schanuel Schanuel.Presentation Filter PadicSchanuel.LatticeGeometry
open OAI.Analysis
open scoped Classical ValuedScan
attribute [local instance] TorusCovariance.Run.fin

variable {S : Polylogarithm.Shape} {Z : Systems} {I : Type} [Fintype I] [DecidableEq I]
  {d₀ : ℕ} {b : RegisterMatch.Layout Z S I d₀} {G : Region} [HasFullValueGroup]
  {i : S.Q} {c : b.shape.Code} (w : ScalarRun.Toward b G c i)

/-- The shared ramp connects exactly the deep and ramp coordinates. -/
theorem ramp_charge :
    w.run.charge w.q = 3 * (w.D : ℝ) *
      OrderedBounds.size w.u₀ (w.final.start w.a₀) := by
  have start : (w.run.x w.q).y = Function.update w.final.start w.a₀ w.u₀ :=
    ScalarStep.toward_before w.e w.common w.final.reference.left w.a₀ w.u₀
      w.ρ₁ w.ρ₂ w.h₁ w.h₂ w.c w.D w.ζ w.hζ
  have stop : (w.run.x (w.q + 1)).y = w.final.start :=
    congrArg (fun v => v.y) w.run.junction
  rw [ScalarRun.charge, (last_step w).1, (last_step w).2.2, start, stop,
    Function.update_self, OrderedBounds.cost, Nat.cast_mul, Nat.cast_ofNat]

/-- The pure part is a fixed offset. Its bound can vary with the packet. -/
theorem pure_cost {B : ℝ} (hB : 0 ≤ B)
    (hy : ∀ a, |Real.log (ν (w.final.start a).val)| ≤ B)
    (hu : |Real.log (ν w.u₀.val)| ≤ B) :
    ∑ j ∈ Finset.range w.q, w.run.charge j ≤ Fintype.card b.shape.Q * (3 * B) := by
  have hs := (ScalarRun.toward_bounds w.final w.aligned w.common w.ζ w.hζ w.e w.a₀
    w.u₀ w.ρ₁ w.ρ₂ w.h₁ w.h₂ w.c w.D w.hz₁ w.hz₂ w.hl w.hr hy hu hB).2.2
  calc
    _ ≤ ∑ _j ∈ Finset.range w.q, 3 * B := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hj' : j < w.q := Finset.mem_range.mp hj
      have hD : w.run.D j = 1 := (pure_step w ⟨j, hj'⟩).2.2
      rw [ScalarRun.charge, OrderedBounds.cost, hD]
      rw [show ((1 : ℕ+) : ℕ) = 1 from rfl, mul_one, Nat.cast_ofNat]
      exact mul_le_mul_of_nonneg_left (hs j (Nat.lt_succ_of_lt hj')) (by norm_num)
    _ = _ := by simp [length w]

variable {W : ValuedEnvironment ℕ} (T : ℕ → ScalarRun.Toward b G c i)
    (τ : ℕ → ℕ) (l : ℕ) (first second : ℕ → ℕ+)

/-- The pure offset costs at most one signal and the ramp costs at most
three times the normalized allowance. These hypotheses are on the
original ordered run, before appending the two terminal cutoffs. -/
theorem scaled_cost {B A ρ : ℝ} (hB : 0 ≤ B)
    (hρ : 0 < ρ)
    (values : ∀ᶠ k in W.U, (∀ a, |Real.log (ν ((T k).final.start a).val)| ≤ B) ∧
      |Real.log (ν (T k).u₀.val)| ≤ B)
    (ramp : ∀ᶠ k in W.U, W.t k * ((T k).D : ℝ) *
      OrderedBounds.size (T k).u₀ ((T k).final.start (T k).a₀) ≤ ρ * A) :
    ∀ᶠ k in W.U, W.t k * (ScalarRun.cloud (fun k => (T k).run) τ l first second).cost k ≤
      ρ * (1 + 3 * A) := by
  have offset : ∀ᶠ k in W.U, W.t k * (Fintype.card b.shape.Q * (3 * B)) ≤ ρ := by
    have ht := W.t_zero.mul_const ((Fintype.card b.shape.Q : ℝ) * (3 * B))
    rw [zero_mul] at ht
    exact ht.eventually_le_const hρ
  filter_upwards [offset, values, ramp] with k h₀ h₁ h₂
  rw [ScalarRun.cloud_cost, show (T k).run.n = (T k).q + 1 from rfl,
    Finset.sum_range_succ, ramp_charge, mul_add]
  have hoff := le_trans (mul_le_mul_of_nonneg_left
    (pure_cost (T k) hB h₁.1 h₁.2) (W.t_pos k).le) h₀
  linear_combination hoff + 3 * h₂

end
end SectionConjecture.LogBound.ReceiverSize
