import SectionConjecture.LogBound.RationalRows.Extra

/-!
# A bound independent of the choice of extra variables

Lemma 12.2 (`lem:equations`). Only the exponent on the division
order must be fixed in advance. Constants can depend on the graph.
-/

namespace SectionConjecture.LogBound.RationalRows

noncomputable section

open MvPolynomial Module
open RationalJets Complexity Equations.Jet

variable {k σ τ κ : Type} [Field k] [CharZero k] {P : Data k σ τ}
  {S : Set k} {w : σ → ℕ}

/-- A bound uniform in the doubling level, with an independent
degree bound in the variables of weight one. -/
structure Bound (w : σ → ℕ) (e : ℕ) (f : ℕ → κ → MvPolynomial σ k) where
  weight : ∀ i, w i ≤ 1
  constants : Set k
  finite : constants.Finite
  one : 1 ∈ constants
  ground : Ground constants
  size : ℕ
  pos : 1 ≤ size
  cost : ∀ r j, Built constants w (f r j) (size * (2 ^ r) ^ e) size

/-- All new coordinates have bounded degree, even as the level
grows. The old coordinates keep their designated weights. -/
def weight (w : σ → ℕ) : σ ⊕ τ → ℕ := Sum.elim w fun _ => 1

namespace Bound

variable {e : ℕ} {f : ℕ → κ → MvPolynomial σ k} (B : Bound w e f) (A : Extra P)

/-- All the coefficients use a single number field. Neither the
exponent nor the weights on the original variables change. -/
theorem extend [Algebra.IsAlgebraic ℚ k] :
    ∃ D : Bound (RationalRows.weight w) e (P.graph ∘ f),
      D.ground.field = B.ground.field ⊔ A.ground.field := by
  obtain ⟨C, hc⟩ := A.compositum B.ground B.finite
  have hw : ∀ j : σ ⊕ τ, RationalRows.weight w j ≤ 1 := by
    rintro (i | j)
    · exact B.weight i
    · exact le_rfl
  refine ⟨⟨hw, _, B.finite.union A.finite, .inl B.one, C, B.size + A.size,
    B.pos.trans (Nat.le_add_right _ _), ?_⟩, hc⟩
  rintro r (j | j)
  · have h := ((B.cost r j).rename_le (v := RationalRows.weight w)
      (Sum.inl : σ → σ ⊕ τ) (fun _ => le_rfl)).enlarge (Set.subset_union_left (t := A.constants))
    exact h.increase (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)) (Nat.le_add_right _ _)
  · have h := (A.cost _ hw j).enlarge (Set.subset_union_right (s := B.constants))
    have hv : 0 < (2 ^ r : ℕ) ^ e := by positivity
    exact h.increase ((Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_right _ hv))
      (Nat.le_add_left _ _)

end Bound

end
end SectionConjecture.LogBound.RationalRows
