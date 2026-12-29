import SectionConjecture.LogBound.MarkedCharts.LevelTorsors
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.PuncturedLine

/-!
# The spread and the deck action of a displayed table

Trmark 194–211. Project the equality of the two whole lines first.
Then use the base and deck equations of the table at its actual level.
This gives the ring map on the face and the matrix on the same indices.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Matrix
open MarkedCharts.LevelTorsors

/-- The projection retaining the hall and its map to the spread
identifies the table's inverse base map on every function. -/
theorem table_spread {H J : Hall} {R : Type} [CommRing R]
    (s : H.A →+* R) (t : J.A →+* R)
    (same : (⟨H, s⟩ : Σ D : Hall, D.A →+* R) = ⟨J, t⟩)
    (b : H.A ≃+* J.A) (hb : ∀ r, HEq (b r) r) :
    s.comp b.symm.toRingHom = t := by
  obtain ⟨rfl, he⟩ := Sigma.mk.inj same
  rw [← eq_of_heq he]
  refine RingHom.ext fun x => congrArg s ?_
  exact (eq_of_heq (hb (b.symm x))).symm.trans (b.apply_symm_apply x)

/-- The row index map is the one induced by the frame component
of the line equality. Reduce both readings at the requested precision. -/
theorem table_deck {I J : Type} [fi : Fintype I] [di : DecidableEq I]
    [fj : Fintype J] [dj : DecidableEq J] {n m K : ℕ}
    (ix : I = J) (level : m = n) (hi : K ≤ n) (hj : K ≤ m)
    (Q : GL I (ZMod (2 ^ n))) (g : GL J (ZMod (2 ^ m))) (eq : HEq g Q) :
    ((reduce hj g).val).submatrix (Equiv.cast ix) (Equiv.cast ix) = (reduce hi Q).val := by
  subst J
  subst m
  cases Subsingleton.elim fi fj
  cases Subsingleton.elim di dj
  rw [eq_of_heq eq]
  rfl

end SectionConjecture.LogBound.TraceCharts
