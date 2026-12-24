import SectionConjecture.LogBound.JetHeight.Family

/-!
# A fixed finite catalogue for every required order

Lemma 12.2 and §17.3. Keep the indices fixed as the level
and the marked point vary. The ordinary test accepts zero
entries because Lean takes the real logarithm of zero to be zero.
-/

namespace SectionConjecture.LogBound.MarkedPivots

noncomputable section

open OAI.NumberTheory.Transcendence Arith JetHeight

variable {k σ τ : Type} [Field k] {R : ℕ}

/-- An entry or a minor, including a minor of size zero. -/
abbrev Position (τ ι : Type) := (τ × ι) ⊕ Minor τ ι

/-- Position and order in the whole jet list. The index type is
independent of the polynomial coefficients and the point. -/
abbrev Index (σ τ : Type) (R : ℕ) :=
  Σ a : Fin R, Position τ (Column σ (a.val + 1))

/-- All entries and minors in orders one through R form a
finite list. -/
theorem index_finite [Finite σ] [Finite τ] : Finite (Index σ τ R) := by
  have (a : Fin R) := JetHeight.finite (σ := σ) (a.val + 1)
  unfold Index Position Minor
  infer_instance

variable (z : σ → k) (p : τ → MvPolynomial σ k)

/-- One list formed over the original algebraic field for all
the necessary orders. In particular the choice of pivot may
depend on the centre without changing the number of entries. -/
def catalog (R : ℕ) (j : Index σ τ R) : k :=
  joint (matrix (j.1.val + 1) (algebraMap k k) z p) j.2

/-- The single joint height bound per order controls every
coordinate in the catalogue. -/
theorem coordinate [Finite σ] [Finite τ] [CharZero k] [Algebra.IsAlgebraic ℚ k]
    {C : ℝ} (h : ∀ a : Fin R,
      affineHeight (joint (matrix (a.val + 1) (algebraMap k k) z p)) ≤ C)
    (j : Index σ τ R) :
    height (catalog z p R j) ≤ C := by
  have := JetHeight.finite (σ := σ) (j.1.val + 1)
  exact (height_le_affineHeight (Set.finite_range _) j.2).trans (h j.1)

end
end SectionConjecture.LogBound.MarkedPivots
