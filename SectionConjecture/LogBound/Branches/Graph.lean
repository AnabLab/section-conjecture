import SectionConjecture.LogBound.Branches.Relations

/-!
# A simultaneous point of the unmarked graph

Proposition 12.1. Evaluate the individually lifted equations at the
end of the segment. All coordinates are obtained from one algebra map.
-/

open OAI.NumberTheory.Transcendence.Arith.Elim
open MvPolynomial

namespace SectionConjecture.LogBound.Branches

noncomputable section

variable {E B K ι κ : Type} [Field E] [CommRing B] [IsDomain B]
  [Field K] [Algebra E B] [Algebra E K]
  {x : ι → B} {a : ι → K} {y : κ → B} {w : κ → K}

theorem graph (e t : B →ₐ[E] K) (ex : ∀ i, e (x i) = a i) (ey : ∀ i, e (y i) = w i)
    (ha : AlgebraicIndependent E a)
    (hy : ∀ i, ∃ P : MvPolynomial (Option ι) ℤ,
      atTuple a P ≠ 0 ∧ aeval (snoc x (y i)) P = 0) :
    ∃ u : Algebra.adjoin E (Set.range a ∪ Set.range w) →ₐ[E] K,
      (∀ i h, u ⟨a i, h⟩ = t (x i)) ∧ ∀ i h, u ⟨w i, h⟩ = t (y i) := by
  let A := Algebra.adjoin E (Set.range x)
  let V := Algebra.adjoin A (Set.range y)
  have ax (i) : x i ∈ A := Algebra.subset_adjoin (Set.mem_range_self i)
  have vx (i) : x i ∈ V := V.algebraMap_mem (inside x ax i)
  have vy (i) : y i ∈ V := Algebra.subset_adjoin (Set.mem_range_self i)
  have alg : V.IsAlgebraic := by
    apply Algebra.isAlgebraic_adjoin_iff.mpr
    rintro _ ⟨i,rfl⟩
    obtain ⟨P,hp,h⟩ := hy i
    exact algebraic e ex ax _ P hp h
  have inj : Function.Injective (e.comp (V.restrictScalars E).val) :=
    faithful e (parameters e ex ha) alg
  have cover : ∀ z ∈ Set.range a ∪ Set.range w, ∃ b ∈ V.restrictScalars E, e b = z := by
    rintro _ (⟨i,rfl⟩ | ⟨j,rfl⟩)
    · exact ⟨_, vx i, ex i⟩
    · exact ⟨_, vy j, ey j⟩
  obtain ⟨u,hu⟩ := transport e t inj cover
  exact ⟨u, fun i h => hu ⟨_, h⟩ _ (vx i) (ex i), fun i h => hu ⟨_,h⟩ _ (vy i) (ey i)⟩

end
end SectionConjecture.LogBound.Branches
