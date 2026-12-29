import SectionConjecture.LogBound.ScalarSteps.WeightedError
import SectionConjecture.LogBound.PolynomialCopies.ModelInversePrice

/-!
# Exact Taylor columns at a measured endpoint

Trwindow 349–352 and trcal 449–475. Replace the physical columns by the
scaled Taylor columns on the whole scalar register, prior to restriction
of the inputs. The same choice of representative works at every sample.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.ScalarSteps

open OAI.Analysis OAI.NumberTheory.Transcendence
open Schanuel Growth MovingFlags PeriodBounds Filter Matrix
open PadicSchanuel Polylogarithm FourierFrames

variable {s : Shape}

/-- The two entrywise estimates at one shutter and the size bounds for
the original logarithms and lifts, before installing the Taylor model. -/
structure TaylorEndpoint (s : Shape) (k ε : ℝ) (c : s.Code) (v : s.Q → ℂ)
    (G : s.Lifts ℂ) : Prop where
  /-- Height of the logarithm in the analytic chart. -/
  size : ‖v‖ ≤ k ^ 2 + 1
  /-- Uniform coefficient bound on the physical lifts. -/
  small : ∀ o i l, ‖(s.lifts c v o i).coeff l‖ ≤ 1
  /-- Coefficientwise comparison with the Taylor lifts. -/
  near : ∀ o i l, dist ((s.lifts c v o i).coeff l) ((G o i).coeff l) ≤ 1
  /-- Exponential accuracy on the whole active matrix. -/
  close : s.Close (k ^ (1 + ε)) (s.flag c v) (s.model v G)

/-- One polynomial bound for the inverse of every such Taylor matrix. -/
theorem inverse_of_taylor_endpoint (s : Shape) :
    ∃ P : ℕ, ∀ {k ε : ℝ} {c : s.Code} {v : s.Q → ℂ} {G : s.Lifts ℂ},
      2 ≤ k → TaylorEndpoint s k ε c v G → ∀ i j, ‖(s.model v G)⁻¹.val i j‖ ≤ k ^ P := by
  obtain ⟨N, price⟩ := PolynomialCopies.model_inverse_near s
  refine ⟨3 * N, ?_⟩
  intro k ε c v G hk h i j
  have two : 2 ≤ k ^ 2 + 1 := by nlinarith
  have power : k ^ 2 + 1 ≤ k ^ 3 := by
    have := mul_le_mul_of_nonneg_right hk (sq_nonneg k)
    nlinarith
  have eq : ((s.model v G).val)⁻¹ = (s.model v G)⁻¹.val :=
    Matrix.inv_eq_left_inv (s.model v G).inv_val
  rw [← eq, pow_mul]
  exact (price _ two h.size h.small h.near i j).trans (pow_le_pow_left₀ (by positivity) power _)

variable [StateSpace.Facts] {ι : Type} {B : ScaledFamily ι} {K S : LogScale B.U}
    {N R E : ℕ} {η ρ ε : ℝ} (F : Measurement B K S N R η)

/-- With the original measurement exponent and height, the measured
physical flag agrees with the exact Taylor model. -/
theorem measured_flag_eq_taylor (fit : MatrixModels.Fits B K N R)
    (room : 10 * E + 10 * s.R ≤ N) (hρ : 0 < ρ) (hε : 0 < ε)
    {c : ι → s.Code} {v : ι → s.Q → ℂ} {G : ι → s.Lifts ℂ}
    (bounds : ∀ᶠ i in B.U, s.GradedGLBounds (2 * ρ * K.height i ^ 9) E (s.flag (c i) (v i)))
    (endpoint : ∀ᶠ i in B.U, TaylorEndpoint s (K.height i) ε (c i) (v i) (G i)) :
    F.x (s.series (10 * E) B.U (fun i => s.flag (c i) (v i))) =
      F.x (s.series (10 * E) B.U (fun i => s.model (v i) (G i))) := by
  have hk (i : ι) : 0 < K.height i := zero_lt_two.trans_le (fit.two_le i)
  have grow : Tendsto (fun i => K.height i ^ (1 + ε) / K.height i) B.U atTop := by
    refine ((tendsto_rpow_atTop hε).comp K.grows).congr' (.of_forall fun i => ?_)
    change K.height i ^ ε = K.height i ^ (1 + ε) / K.height i
    rw [← Real.rpow_sub_one (hk i).ne', add_comm, add_sub_cancel_right]
  obtain ⟨P, cost⟩ := inverse_of_taylor_endpoint s
  have tx := calendar_tame hρ hk F.midscale K.dial room bounds
  exact measured_matrix_of_close F (s.weight (10 * E)) s.grade
    (x := fun i => s.flag (c i) (v i)) (y := fun i => s.model (v i) (G i)) tx hk grow
    (endpoint.mono fun _ h => h.close) (P := P)
    (endpoint.mono fun i h => cost (fit.two_le i) h)

end SectionConjecture.LogBound.ScalarSteps
