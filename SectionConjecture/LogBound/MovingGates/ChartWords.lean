import SectionConjecture.LogBound.MovingGates.ChartArc

/-!
# One word for each multivariate monomial

Trperiod 779–815. A monomial of degree j is stored at a single
word of length j, without introducing a multinomial coefficient
or any division. Other words of the same multiplicity have zero
coefficient. No ordering of the variables is required.
-/

namespace SectionConjecture.LogBound.MovingGates.Radial.Ground

noncomputable section

open Finset OAI.NumberTheory.Transcendence PolyAction

variable {J : Type} [Fintype J]

/-- Enumerate the individual occurrences of the variables of a monomial. -/
def occurrences (d : J →₀ ℕ) : Fin d.degree ≃ Σ i, Fin (d i) :=
  (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_sigma, Finsupp.degree_eq_sum]
    simp)).symm

/-- The chosen ordering of the monomial in the family of all words. -/
def index (d : J →₀ ℕ) : Σ j, Fin j → J := ⟨d.degree, fun i => (occurrences d i).1⟩

private theorem recover (d : J →₀ ℕ) (a : J) [DecidableEq J] :
    (∑ i, if (index d).2 i = a then 1 else 0) = d a := by
  rw [index]
  change (∑ i, if (occurrences d i).1 = a then 1 else 0) = _
  rw [Equiv.sum_comp (occurrences d) (fun i => if i.1 = a then 1 else 0), Fintype.sum_sigma]
  rw [Finset.sum_eq_single a]
  · simp
  · intro i _ hi
    simp [hi]
  · simp

theorem index_injective : Function.Injective (index (J := J)) := by
  classical
  intro d e h
  ext a
  rw [← recover d a, ← recover e a, h]

variable {K : Type} [CommMonoid K]

theorem prod_index (d : J →₀ ℕ) (x : J → K) :
    (∏ i, x ((index d).2 i)) = monoEval d x := by
  change (∏ i, x (occurrences d i).1) = _
  rw [Equiv.prod_comp (occurrences d) (fun i => x i.1), Fintype.prod_sigma, monoEval_prod]
  simp

end
end SectionConjecture.LogBound.MovingGates.Radial.Ground
