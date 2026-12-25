import OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm.PolynomialFlags

/-!
# Represent several polynomial inputs in one polynomial

Section 16 (`sec:merge`) and §18 (`sec:code4`). In the
pinned polynomial model the input has one polynomial block.
Repeat one selected coordinate for each extra variable, and
multiply each polynomial by the difference of its new variable
and the original coordinate. No new logarithm is required.
-/

namespace SectionConjecture.LogBound.PolynomialCopies

noncomputable section

open OAI.NumberTheory.Transcendence PolyAction MvPolynomial
open OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm

variable {A Y I Q : Type} [CommRing A] (y : Y)

/-- The new variables all represent the same coordinate as y. -/
def fold (I : Type) : Y ⊕ I → Y := Sum.elim id (fun _ => y)

/-- Read a polynomial block by taking one Hasse derivative and
then identifying the repeated coordinates. -/
def extract (i : I) : MvPolynomial (Y ⊕ I) A →ₗ[A] MvPolynomial Y A :=
  (rename (fold y I)).toLinearMap.comp (hasse (Finsupp.single (.inr i) 1))

/-- Write one block. The extra variable and the old one are
formally independent until extraction. -/
def term (i : I) (P : MvPolynomial Y A) : MvPolynomial (Y ⊕ I) A :=
  (X (.inr i) - X (.inl y)) * rename Sum.inl P

/-- Extraction separates the summands over any coefficient ring. -/
theorem one (i j : I) (P : MvPolynomial Y A) [DecidableEq I] :
    extract y i (term y j P) = if i = j then P else 0 := by
  classical
  have hs : (Sum.elim (id : Y → Y) (fun _ : I => y)) ∘ Sum.inl = id := rfl
  change rename (fold y I) (hasse (Finsupp.single (.inr i) 1) _) = _
  by_cases h : i = j
  · subst j
    simp [term, sub_mul, hasse_X_mul, fold, hasse_zero, rename_rename, hs]
  · simp [term, sub_mul, hasse_X_mul, h, fold]

variable [Fintype I]

/-- The single polynomial used for the whole input family. -/
def join (P : I → MvPolynomial Y A) : MvPolynomial (Y ⊕ I) A :=
  ∑ i, term y i (P i)

/-- All coordinates can be recovered, without division by the
number of blocks or by a factorial. -/
theorem read (P : I → MvPolynomial Y A) (i : I) : extract y i (join y P) = P i := by
  classical
  rw [join, map_sum]
  simp only [one, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- The encoding is injective even over rings with zero divisors. -/
theorem injective : Function.Injective (join y (A := A) (I := I)) := by
  intro P Q h
  funext i
  exact (read y P i).symm.trans ((congrArg (extract y i) h).trans (read y Q i))

/-- One extra degree suffices for any finite family, including the
empty family. -/
theorem degree (P : I → MvPolynomial Y A) {d : ℕ} (hP : ∀ i, (P i).totalDegree ≤ d) :
    (join y P).totalDegree ≤ d + 1 := by
  cases subsingleton_or_nontrivial A with
  | inl ha => rw [Subsingleton.elim (join y P) 0, totalDegree_zero]; exact Nat.zero_le _
  | inr ha =>
    apply totalDegree_finsetSum_le
    intro i _
    refine (totalDegree_mul _ _).trans ?_
    rw [Nat.add_comm d]
    refine Nat.add_le_add ((totalDegree_sub _ _).trans ?_)
      ((totalDegree_rename_le _ _).trans (hP i))
    simp

end
end SectionConjecture.LogBound.PolynomialCopies
