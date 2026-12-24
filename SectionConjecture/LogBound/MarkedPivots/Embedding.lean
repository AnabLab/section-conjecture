import SectionConjecture.LogBound.MarkedPivots.Inverse

/-!
# The same pivot after the complex embedding

Sections 12 and 17.3. The full-rank minor is chosen over the
algebraic field before the complex place is selected.
-/

namespace SectionConjecture.LogBound.MarkedPivots

noncomputable section

open JetHeight
variable {σ τ : Type} {T : ℝ}

variable {k : Type} [Field k] {M : Matrix τ σ k}

/-- Determinants commute with the chosen embedding without
changing the two lists of indices. -/
theorem det_map (w : k →+* ℂ) (M : Matrix τ σ k) (j : Minor τ σ) :
    determinants (M.map w) j = w (determinants M j) := by
  exact (w.map_det _).symm

/-- Keep the algebraic pivot under the original embedding.
Its index, nonvanishing and maximality are all preserved. -/
def carry (w : k →+* ℂ) (J : Pivot M) : Pivot (M.map w) where
  index := J.index
  nonzero := by
    rw [det_map]
    exact (map_ne_zero w).mpr J.nonzero
  maximal := by
    intro j hj
    rw [det_map] at hj
    exact J.maximal j ((map_ne_zero w).mp hj)

variable {z : σ → k} {p : τ → MvPolynomial σ k} {w : k →+* ℂ} {R : ℕ}

/-- Recover the ordinary inverse in the row orientation for
each order. The pivot used for this estimate is exactly the
one whose size computes the jet rank for all embeddings. -/
theorem from_catalog (h : ∀ j, |Real.log ‖w (catalog z p R j)‖| < T)
    (a : Fin R) (J : Pivot (matrix (a.val + 1) (algebraMap k k) z p)) :
    BoundedLift (matrix (a.val + 1) w (w ∘ z) p).transpose
      ((Nat.card τ : ℝ) ^ 2 * Real.exp (2 * T)) := by
  have he : (matrix (a.val + 1) (algebraMap k k) z p).map w =
      matrix (a.val + 1) w (w ∘ z) p := map_matrix _ w (algebraMap k k) z p
  apply BoundedLift.transpose
  apply Small.lift (small h a)
  exact he ▸ carry w J

end
end SectionConjecture.LogBound.MarkedPivots
