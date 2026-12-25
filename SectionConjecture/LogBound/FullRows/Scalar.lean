import SectionConjecture.LogBound.FullRows.Budget
import OAI.NumberTheory.Transcendence.LocalEstimates.EmbeddingRates.Rates

/-!
# The scalar budget of a full row

`row_full` and `row_testBound` take a scalar budget `t` bounding the rational entries of the
two scalar minors at every embedding (Lemma 22.2, proof). These entries form a finite set
(`ratEntries_finite`), and finitely many elements of a number field have a budget with
offsets `∑ |log ‖σ x‖|`, summable over the places by the product formula (`rate_abs_log`).

* `scalarBudget e S`: no pole, no slope, offsets `∑_{x ∈ S} |log ‖σ x‖|`.
* `norm_le_exp_scalarBudget`: every `x ∈ S` is bounded by `exp` of the offset.
* `rowScalarBudget K e u v`: the scalar budget of the rational entries of the full row.
* `rat_rowScalarBudget`: the hypothesis `rat` of `row_testBound` (and `Mark.Bounded`) for it.
-/

namespace SectionConjecture.LogBound.FullRows

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith Real
open OAI.NumberTheory.Transcendence.LocalEstimates.Facet (rate_abs_log rate_sum)
open Schanuel.Pairing Pivot

variable {K : Type} [Field K] [NumberField K] {L : Type} (e : L → ℕ+)

/-- **The scalar budget of finitely many elements**: no pole, no slope, and offsets
`∑_{x ∈ S} |log ‖σ x‖|` at every embedding. -/
def scalarBudget (S : Finset K) : GrowthBudget K e where
  m := 0
  b _ σ := ∑ x ∈ S, |log ‖σ x‖|
  h _ _ := 0
  m_nonneg := le_rfl
  b_nonneg _ _ := Finset.sum_nonneg fun _ _ => abs_nonneg _
  h_nonneg _ _ := le_rfl
  b_summable := (rate_sum fun x _ => rate_abs_log x).summable
  h_summable _ := by simp

/-- Every element of `S` is bounded by `exp` of the offset, at every embedding. -/
theorem norm_le_exp_scalarBudget {S : Finset K} {x : K} (hx : x ∈ S) (v : Option Nat.Primes)
    (σ : K →+* completedAt v) : ‖σ x‖ ≤ exp ((scalarBudget e S).b v σ) := by
  rcases (norm_nonneg (σ x)).eq_or_lt with h | h
  · rw [← h]
    exact (exp_pos _).le
  · calc ‖σ x‖ = exp (log ‖σ x‖) := (exp_log h).symm
      _ ≤ exp |log ‖σ x‖| := exp_le_exp.mpr (le_abs_self _)
      _ ≤ exp ((scalarBudget e S).b v σ) :=
        exp_le_exp.mpr (Finset.single_le_sum (f := fun y => |log ‖σ y‖|)
          (fun _ _ => abs_nonneg _) hx)

variable {α : Type} (u v : Term α)

/-- The rational entries of the two scalar minors form a finite set. -/
theorem ratEntries_finite : (ratEntries u v).Finite := by
  let F := (Branch.compile u).operands (Branch.compile v)
  refine ((Set.finite_range fun p : _ × _ => F.A p.1 p.2).union
    (Set.finite_range fun p : _ × _ => F.Q.inv p.1 p.2)).subset ?_
  rintro x (⟨i, j, rfl⟩ | ⟨i, k, rfl⟩)
  · exact Or.inl ⟨(i, j), rfl⟩
  · exact Or.inr ⟨(i, k), rfl⟩

variable (K) in
/-- **The scalar budget of a full row**: the scalar budget of its rational entries in `K`. -/
def rowScalarBudget : GrowthBudget K e :=
  scalarBudget e ((ratEntries_finite u v).toFinset.map
    ⟨algebraMap ℚ K, (algebraMap ℚ K).injective⟩)

/-- The rational entries of the full row are bounded by its scalar budget at every embedding:
the hypothesis `rat` of `row_testBound`. -/
theorem rat_rowScalarBudget : ∀ x ∈ ratEntries u v, ∀ w (σ : K →+* completedAt w),
    ‖σ (algebraMap ℚ K x)‖ ≤ exp ((rowScalarBudget K e u v).b w σ) := fun _ hx w σ =>
  norm_le_exp_scalarBudget e (S := (ratEntries_finite u v).toFinset.map
    ⟨algebraMap ℚ K, (algebraMap ℚ K).injective⟩)
    (Finset.mem_map_of_mem _ ((ratEntries_finite u v).mem_toFinset.mpr hx)) w σ

end

end SectionConjecture.LogBound.FullRows
