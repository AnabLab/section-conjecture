import SectionConjecture.LogBound.FullRows.ColumnScores
import SectionConjecture.LogBound.InternalSheets.RowControl
import SectionConjecture.LogBound.Scored.Plain
import SectionConjecture.LogBound.TraceCharts.StepBounds

/-!
# Score bounds at the raw H strike

Trmean 217–250. Scale the normalised strike once, before the two
operands and their fills are compared. Both comparisons use the
same temperature as the physical cover.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence VolumeComparison Schanuel.Pairing Pivot FullRows

/-- Bound the two compiled branches and both fill scores at a
single physical level. -/
theorem raw_scores {α : Type} (u v : Term α) (d : Level) {A N M q C₁ C₂ : ℝ}
    (hu : ∀ l, |((Branch.compile u).label l).2| ≤ d.R * (N - M))
    (hv : ∀ l, |((Branch.compile v).label l).2| ≤ d.R * (N - M))
    (h₁ : |C₁| ≤ d.R * (N - M))
    (h₂ : |C₂| ≤ d.R * (N - M)) (hq : |q| ≤ M)
    (hA : N ≤ A) :
    let strike := d.R * q
    let δ := SignalTerms.scores 1 (-strike) (Branch.compile v)
    (∀ l, |(Stack.Window.labels (Branch.compile u) δ l).2 / d.lam| ≤ A * d.R / d.lam) ∧
      |C₁ / d.lam| ≤ A * d.R / d.lam ∧ |(C₂ - strike) / d.lam| ≤ A * d.R / d.lam := by
  intro strike δ
  have h (i : Cols u v ⊕ Fills) :
      |canonicalScore u v strike C₁ C₂ i / d.lam| ≤ A * d.R / d.lam := by
    rw [abs_div, abs_of_pos d.lam_pos]
    apply div_le_div_of_nonneg_right _ d.lam_pos.le
    refine (abs_canonicalScore_le hu hv h₁ h₂ i).trans ?_
    dsimp [strike]
    rw [abs_mul, abs_of_pos d.R_pos]
    calc
      _ ≤ d.R * (N - M) + d.R * M := add_le_add le_rfl (mul_le_mul_of_nonneg_left hq d.R_pos.le)
      _ = N * d.R := by ring
      _ ≤ A * d.R := mul_le_mul_of_nonneg_right hA d.R_pos.le
  refine ⟨?_, h (.inr false), h (.inr true)⟩
  rintro (l | l)
  · exact h (.inl (.inl l))
  · change |1 * (((Branch.compile v).label l).2 + -strike) / d.lam| ≤ _
    rw [one_mul, ← sub_eq_add_neg]
    exact h (.inl (.inr l))

open Schanuel.ThermalPrice

/-- The physical wire is a permutation, so it consumes no extra
part of the exponential rate. -/
theorem raw_wire {X : Type} [Fintype X] [DecidableEq X] (B : Scored.Bank X) (r : X ≃ B.Leg)
    (hr : B.W.Plain r) (d : Level) {A : ℝ} (hA : 0 ≤ A) :
    Op B.W.gen.mat (Real.exp (A * d.R / d.lam)) := by
  classical
  let W : Matrix X B.Leg ℂ := Matrix.of fun i j => if r i = j then 1 else 0
  have he : B.W.gen.mat = W := Matrix.ext fun i j => hr i j
  rw [he]
  have h : Op W 1 := by
    refine op_of_sums zero_le_one (fun i => ?_) (fun j => ?_)
    · simp [W, apply_ite norm]
    · simp [W, ← r.eq_symm_apply, apply_ite norm]
  exact h.mono (Real.one_le_exp (div_nonneg (mul_nonneg hA d.R_pos.le) d.lam_pos.le))

end SectionConjecture.LogBound.TraceCharts
