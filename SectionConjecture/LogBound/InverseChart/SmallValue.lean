import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import SectionConjecture.LogBound.InverseChart.Evaluation
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Group.Constructions

/-!
# Convergence of the integral chart entries

Trperiod 779–855. On the open unit polydisk the positive-degree
terms tend to zero along the cofinite filter. Their sum is bounded
by the maximum input norm, uniformly in the prescribed coordinate.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.InverseChart

open Filter Topology Finset MvPowerSeries IsUltrametricDist
open OAI.NumberTheory.Transcendence.PolyAction

variable {k K J : Type} [Field k] [NormedField K] [IsUltrametricDist K]
  [Fintype J] {ψ : k →+* K} {x : J → K}

omit [IsUltrametricDist K] in
theorem mono_le (d : J →₀ ℕ) : ‖monoEval d x‖ ≤ ‖x‖ ^ d.degree := by
  rw [monoEval_prod, norm_prod, Finsupp.degree_eq_sum, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => by
    rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm x i) _

theorem degree_atTop : Tendsto (fun d : J →₀ ℕ => d.degree) cofinite atTop := by
  refine tendsto_atTop.2 fun n => ?_
  change {d : J →₀ ℕ | n ≤ d.degree}ᶜ.Finite
  simpa only [Set.compl_ofPred, not_le] using Finsupp.finite_of_degree_lt (σ := J) n

variable {f : MvPowerSeries J k}

theorem small_value [CompleteSpace K] (hx : ‖x‖ < 1)
    (hf : ∀ d, d ≠ 0 → ‖ψ (coeff d f)‖ ≤ 1) :
    ∃ y, Evaluates ψ x f y ∧ ‖y - ψ (constantCoeff f)‖ ≤ ‖x‖ := by
  classical
  let g := f - C (constantCoeff f)
  let U (d : J →₀ ℕ) := ψ (coeff d g) * monoEval d x
  have hu (d : J →₀ ℕ) : ‖U d‖ ≤ ‖x‖ ^ d.degree ∧ ‖U d‖ ≤ ‖x‖ := by
    by_cases hd : d = 0
    · subst d
      simp [U, g]
    have hc : coeff d g = coeff d f := by
      unfold g
      rw [map_sub, coeff_C_of_ne_zero hd,
      sub_zero]
    have h₁ : ‖U d‖ ≤ ‖x‖ ^ d.degree := by
      unfold U
      rw [hc, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hf _ hd)).trans (mono_le d)
    have hd' := Nat.pos_of_ne_zero ((Finsupp.degree_eq_zero_iff _).not.mpr hd)
    exact ⟨h₁, h₁.trans (pow_le_of_le_one (norm_nonneg _) hx.le hd'.ne')⟩
  have hs : Summable U := by
    rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero]
    exact squeeze_zero_norm (fun d => (hu d).1)
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg x) hx).comp degree_atTop)
  have hsum : Evaluates ψ x g (∑' d, U d) := hs.hasSum
  refine ⟨(∑' d, U d) + ψ (constantCoeff f), ?_, ?_⟩
  · have h := hsum.add (Evaluates.const (constantCoeff f))
    simpa only [g, sub_add_cancel] using h
  · rw [add_sub_cancel_right]
    have h : Tendsto (fun s : Finset (J →₀ ℕ) => ∑ i ∈ s, U i) atTop (𝓝 (∑' d, U d)) :=
      hs.hasSum
    exact le_of_tendsto h.norm (Eventually.of_forall fun _ =>
      norm_sum_le_of_forall_le_of_nonneg (norm_nonneg x) fun i _ => (hu i).2)

end SectionConjecture.LogBound.InverseChart
