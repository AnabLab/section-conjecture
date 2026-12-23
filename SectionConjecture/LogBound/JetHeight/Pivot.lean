import OAI.NumberTheory.Transcendence.Shared.Rank
import SectionConjecture.LogBound.JetHeight.Family

/-!
# Algebraic pivots for Lemma 12.2

Detect the rank by one nonzero minor over the centre field.
It belongs to the list in the height bound. This choice is
independent of the embedding used in the Taylor comparison.
-/

open Module MvPolynomial

namespace SectionConjecture.LogBound.JetHeight

open Equations.Jet

noncomputable section

variable {k L τ ι σ : Type} [Field k] [Field L]

/-- A minor in the joint height list that has maximal size among
the nonvanishing minors. -/
structure Pivot (A : Matrix τ ι k) where
  index : Minor τ ι
  nonzero : determinants A index ≠ 0
  maximal : ∀ j, determinants A j ≠ 0 → j.1.val ≤ index.1.val

variable [Finite τ]

/-- Choose a nonzero minor at the rank of the matrix. -/
theorem pivot_rank [Fintype ι] (A : Matrix τ ι k) :
    ∃ P : Pivot A, P.index.1.val = A.rank := by
  let := Fintype.ofFinite τ
  have h : A.rank < Nat.card τ + 1 := by
    rw [Nat.card_eq_fintype_card]
    exact Nat.lt_succ_of_le A.rank_le_card_height
  obtain ⟨f, g, hfg⟩ := (A.le_rank_iff_minor A.rank).mp le_rfl
  refine ⟨⟨⟨⟨_, h⟩, f, g⟩, hfg, ?_⟩, rfl⟩
  intro j hj
  exact (A.le_rank_iff_minor j.1.val).mpr ⟨_, _, hj⟩

/-- The pivot over L computes all the complex ranks, simultaneously. -/
theorem pivot [Algebra k L] [Finite σ] (d : ℕ) (z : σ → L) (p : τ → MvPolynomial σ k) :
    ∃ P : Pivot (matrix d (algebraMap k L) z p), ∀ e : L →+* ℂ,
      P.index.1.val = finrank ℂ (images d e z p) := by
  let := Fintype.ofFinite τ
  have := finite (σ := σ) d
  let := Fintype.ofFinite (Column σ d)
  obtain ⟨P, hP⟩ := pivot_rank (matrix d (algebraMap k L) z p)
  refine ⟨P, fun e => ?_⟩
  rw [← rank e z p, Matrix.rank_map, hP]

end
end SectionConjecture.LogBound.JetHeight
