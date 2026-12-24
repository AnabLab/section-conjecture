import SectionConjecture.LogBound.RationalRows.Bound

/-!
# Integral equations on the enlarged space of variables

Lemma 12.2 (`lem:equations`). The variables of weight one include
both the logarithm variables and the later torus coordinates.
-/

namespace SectionConjecture.LogBound.RationalRows

noncomputable section

open MvPolynomial Module
open RationalJets Complexity Equations.Jet

variable {k σ τ κ : Type} [Field k] [CharZero k] {P : Data k σ τ}
  {S : Set k} {w : σ → ℕ}

namespace Bound

variable {e : ℕ} {f : ℕ → κ → MvPolynomial σ k} (B : Bound w e f)

/-- Common exponent of the clearing denominator for the entire
list at cutoff R and division level r. -/
def order (r R : ℕ) := (R + B.size) * (2 ^ r) ^ e

/-- Even at level zero a single exponent can clear every row. -/
theorem positive (r R : ℕ) : 0 < B.order r R :=
  Nat.mul_pos (B.pos.trans (Nat.le_add_left _ _)) (by positivity)

/-- Monomial multiples contribute at most R additional leaves and
weight R, without extending the field of constants. -/
theorem multiples (r R : ℕ) (j) :
    Built B.constants w (equations R (f r) j) (B.order r R) (R + B.size) := by
  obtain ⟨⟨m, hm⟩, j⟩ := j
  have h := (Built.monomial_one B.one B.weight m).mul (B.cost r j)
  have hd : 0 < (2 ^ r : ℕ) ^ e := by positivity
  rw [order, add_mul]
  exact h.increase (Nat.add_le_add_right
    (Nat.le_trans (Nat.succ_le_of_lt hm) (Nat.le_mul_of_pos_right _ hd)) _)
    (Nat.add_le_add_right hm.le _)

/-- This list is fixed before choosing the point, the embedding
and the actual order of the Taylor matrix. -/
def rows (r R : ℕ) := B.ground.clear (B.order r R) ∘ equations R (f r)

/-- Integral coefficients in one number field. -/
theorem coefficients (r R : ℕ) (j) (d : σ →₀ ℕ) :
    AddMonoidAlgebra.coeff (B.rows r R j) d ∈ B.ground.field ∧
      IsIntegral ℤ (AddMonoidAlgebra.coeff (B.rows r R j) d) :=
  ⟨B.ground.in_field (B.multiples r R j) _, B.ground.isIntegral (B.multiples r R j) _⟩

/-- Total degree grows with the division level. Degree in the
variables of weight one stays bounded independently of it. -/
theorem degrees (r R : ℕ) (j) :
    (B.rows r R j).totalDegree ≤ B.order r R ∧
      ∀ d ∈ (B.rows r R j).support, Finsupp.weight w d ≤ R + B.size := by
  have hs : (B.rows r R j).support = (equations R (f r) j).support := B.ground.support _ _
  have hb := B.multiples r R j
  exact ⟨(totalDegree_le_of_support_subset hs.le).trans hb.degree, by
    rw [hs]
    exact fun _ hd => hb.weight hd⟩

/-- The same growth exponent controls the log of the coefficient
norm simultaneously over all embeddings and cutoffs. -/
theorem archimedean :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (r R : ℕ) (j) (φ : k →+* ℂ),
      Real.log (max 1 (mass (NumberField.place φ) (B.rows r R j))) ≤ B.order r R * C := by
  obtain ⟨C, hc, he⟩ := B.ground.log_bound B.finite
  exact ⟨C, hc, fun r R j φ => he (B.multiples r R j) φ⟩

end Bound

end
end SectionConjecture.LogBound.RationalRows
