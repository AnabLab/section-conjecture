import SectionConjecture.LogBound.TapTemplates.Steps

/-!
# Independent finite products of unequal alphabets

Section 16 and [S, cloud-templates]. Digit alphabets need
not be isomorphic. Construct the register for a whole row and
retain the equality test at each temperature.
-/

namespace SectionConjecture.LogBound.TapTemplates

noncomputable section
open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Schanuel.Presentation Schanuel.Circuit Schanuel.ShiftedLattice FlagTests
open Matrix Filter
open scoped Classical

variable [OperatorBounds] {ι : Type} {C : PriceSystem ι} {X Y : Safe C.mood}


variable {n : ℕ} {m : ValuedScale ι}

/-- A row with potentially different alphabets in each column. -/
abbrev row (R : Fin n → Safe m) : Safe m :=
  Safe.mkOf m (fun i => ∀ j : Fin n, R j i)

/-- The two parallel lists use the same order of multiplication. -/
theorem many (l : Laced C) (R : Fin n → Safe C.mood)
    (P Q : ∀ j i, Tests (R j i)) (d : Fin n → ℝ)
    (h : ∀ j, Pair C (R j) (P j) (Q j) (d j)) :
    Pair C (row R)
      (fun i a x y => ∀ j, P j i a (x j) (y j))
      (fun i a x y => ∀ j, Q j i a (x j) (y j)) (∑ j, d j) := by
  induction n with
  | zero =>
    rw [Finset.univ_eq_empty, Finset.sum_empty]
    apply (idle C (row R)).rows l (fun i => Equiv.refl (row R i))
    all_goals
      intro i a x y
      have he : x = y := funext fun j => Fin.elim0 j
      exact ⟨fun _ j => Fin.elim0 j, fun _ _ => he⟩
  | succ n ih =>
    have ht := ih (fun j => R j.succ) (fun j => P j.succ) (fun j => Q j.succ)
      (fun j => d j.succ) (fun j => h j.succ)
    rw [Fin.sum_univ_succ]
    apply ((h 0).prod l ht).rows l (fun i => (Fin.consEquiv (fun j => R j i)).symm)
    · intro i a x y
      exact (Fin.forall_fin_succ (P := fun j => P j i a (x j) (y j))).symm
    · intro i a x y
      exact (Fin.forall_fin_succ (P := fun j => Q j i a (x j) (y j))).symm

end
end SectionConjecture.LogBound.TapTemplates
