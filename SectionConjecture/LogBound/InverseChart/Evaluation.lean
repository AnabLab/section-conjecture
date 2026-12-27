import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import Mathlib.RingTheory.MvPowerSeries.Basic
import OAI.NumberTheory.Transcendence.Shared.PolyAction.Basic

/-!
# Evaluation of convergent series at the selected place

Trperiod 779–855. Keep convergence explicit when specializing
nonzero parameters. Addition and multiplication of series then
correspond to operations on the actual values.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.InverseChart

noncomputable section

open Finset MvPowerSeries OAI.NumberTheory.Transcendence.PolyAction

variable {k K J : Type} [Field k] [NormedField K]
  (ψ : k →+* K) (x : J → K)

/-- The series evaluates to a prescribed value by unconditional summation. -/
def Evaluates (f : MvPowerSeries J k) (y : K) : Prop :=
  HasSum (fun d => ψ (coeff d f) * monoEval d x) y

namespace Evaluates

variable {ψ x} {f g : MvPowerSeries J k} {a b : K}

theorem unique (h : Evaluates ψ x f a) (h' : Evaluates ψ x f b) : a = b :=
  HasSum.unique h h'

theorem add (hf : Evaluates ψ x f a) (hg : Evaluates ψ x g b) :
    Evaluates ψ x (f + g) (a + b) := by
  unfold Evaluates at *
  simpa only [map_add, add_mul] using hf.add hg

theorem mul [IsUltrametricDist K] (hf : Evaluates ψ x f a) (hg : Evaluates ψ x g b) :
    Evaluates ψ x (f * g) (a * b) := by
  have : NonarchimedeanRing K := ⟨NonarchimedeanAddGroup.is_nonarchimedean⟩
  classical
  unfold Evaluates at *
  let F (d : J →₀ ℕ) := ψ (coeff d f) * monoEval d x
  let G (d : J →₀ ℕ) := ψ (coeff d g) * monoEval d x
  have h : Summable fun e : (J →₀ ℕ) × (J →₀ ℕ) => F e.1 * G e.2 :=
    hf.summable.mul_of_nonarchimedean hg.summable
  have hs : HasSum (fun d => ∑ e ∈ antidiagonal d, F e.1 * G e.2) (a * b) := by
    rw [← hf.tsum_eq, ← hg.tsum_eq, hf.summable.tsum_mul_tsum_eq_tsum_sum_antidiagonal
      hg.summable h]
    exact (summable_sum_mul_antidiagonal_of_summable_mul h).hasSum
  refine hs.congr_fun fun d => ?_
  rw [coeff_mul, map_sum, sum_mul]
  refine sum_congr rfl fun e he => ?_
  rw [map_mul, ← mem_antidiagonal.mp he, monoEval_add]
  unfold F G
  ring

theorem const (c : k) : Evaluates ψ x (C c) (ψ c) := by
  classical
  have h := hasSum_ite_eq (0 : J →₀ ℕ) (ψ c)
  refine h.congr_fun fun d => ?_
  by_cases hd : d = 0
  · subst d; simp [monoEval]
  · simp [coeff_C, hd]

theorem variable_eval (i : J) : Evaluates ψ x (X i) (x i) := by
  classical
  have h := hasSum_ite_eq (Finsupp.single i 1) (x i)
  refine h.congr_fun fun d => ?_
  by_cases hd : d = Finsupp.single i 1
  · subst d; simp [coeff_X, monoEval]
  · simp [coeff_X, hd]

end Evaluates
end
end SectionConjecture.LogBound.InverseChart
