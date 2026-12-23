import SectionConjecture.LogBound.Equations.Principal
import SectionConjecture.LogBound.Specialization.Regular

/-!
# A common open for the coordinates of Lemma 12.2

The algebra used for approximation is inside the field generated
by the original finite tuple. One nonvanishing element of the
original coordinate algebra suffices to control every entry in
any fixed list over the larger algebra.
-/

open MvPolynomial OAI.NumberTheory.Transcendence.Arith

namespace SectionConjecture.LogBound.Specialization

noncomputable section

variable {k L σ τ : Type} [Field k] [Field L] [Algebra k L]
  {a : σ → L} {S : Subalgebra k L} (i : Algebra.adjoin k (Set.range a) ≤ S)

/-- The original coordinates regarded as elements of the larger algebra. -/
def original (j : σ) : S := ⟨a j, i (Algebra.subset_adjoin (Set.mem_range_self j))⟩

/-- Pass a polynomial expression to the larger coordinate algebra. -/
theorem lift {r : S} (h : S.val r ∈ Algebra.adjoin k (Set.range a)) :
    r ∈ Algebra.adjoin k (Set.range (original i)) := by
  rw [Algebra.adjoin_range_eq_range_aeval] at h ⊢
  obtain ⟨P, hp⟩ := h
  refine ⟨P, ?_⟩
  apply Subtype.ext
  change S.val (aeval (original i) P) = _
  rw [comp_aeval_apply]
  exact hp

/-- One principal open, fixed independently of the field of
specialization and of the choice of sheet. -/
theorem principal [CharZero k] [Algebra.IsAlgebraic ℚ k] [Finite σ] [Finite τ]
    (hs : S ≤ (IntermediateField.adjoin k (Set.range a)).toSubalgebra) (w : τ → S) :
    ∃ (d : S) (C : ℝ), S.val d ∈ Algebra.adjoin k (Set.range a) ∧ S.val d ≠ 0 ∧ 1 ≤ C ∧
      ∀ {M : Type} [Field M] [CharZero M] [Algebra.IsAlgebraic ℚ M] [Algebra k M]
        (f : S →ₐ[k] M), f d ≠ 0 →
        1 + affineHeight (f ∘ w) ≤ C * (1 + affineHeight (f ∘ original i)) := by
  classical
  let t := (Set.finite_range (S.val ∘ w)).toFinset
  have ht : ∀ z ∈ t, z ∈ IntermediateField.adjoin k (Set.range a) := by
    intro z hz
    obtain ⟨j, rfl⟩ := (Set.Finite.mem_toFinset _).mp hz
    exact hs (w j).property
  obtain ⟨r, hr, hn, hw⟩ := Equations.common k t ht
  let d : S := ⟨r, i hr⟩
  have hd : S.val d ∈ Algebra.adjoin k (Set.range a) := hr
  have h (j) : w j * d ∈ Algebra.adjoin k (Set.range (original i)) :=
    lift i (hw (S.val (w j)) ((Set.Finite.mem_toFinset _).mpr ⟨j, rfl⟩))
  obtain ⟨C, hc, he⟩ := compare (lift i hd) h
  exact ⟨d, C, hr, hn, hc, he⟩

end
end SectionConjecture.LogBound.Specialization
