import SectionConjecture.LogBound.ValuedWindow.Bookkeeping

/-!
# A finite family on the common receiver cover

Trsync 165–176 and trchoice 407–425. The index of a row may include
its order, strike and marking. Number the finite family before choosing
the common tuple. Each member retains its own lower root projection.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.Hubs

noncomputable section

open Filter UnitGrid

variable {p b : ℕ} [Fact p.Prime]

/-- One prescribed row together with its projection from the common torus. -/
structure CoveredRow (p b : ℕ) [Fact p.Prime] where
  arity : ℕ
  row : Row p arity
  cover : RootCover p arity b

namespace Family

/-- Return both the row and its actual projection. -/
def entry (f : Family p b) (i : Fin f.n) : CoveredRow p b :=
  ⟨f.arity i, f.row i, f.root i⟩

/-- Number any finite family without discarding repetitions.
The empty family is allowed at skipped indices. -/
def indexed {I : Type} [Finite I] (t : I → CoveredRow p b) : Family p b :=
  let e := (Finite.equivFin I).symm
  ⟨_, fun i => (t (e i)).arity, fun i => (t (e i)).row, fun i => (t (e i)).cover⟩

theorem indexed_mem {I : Type} [Finite I] (t : I → CoveredRow p b) (a : I) :
    ∃ i, (indexed t).entry i = t a := by
  refine ⟨Finite.equivFin I a, ?_⟩
  change t ((Finite.equivFin I).symm (Finite.equivFin I a)) = _
  rw [Equiv.symm_apply_apply]

/-- Use a member of the family for both the best limit and the value
at the lower tuple. -/
theorem limits {f : Family p b} {r : CoveredRow p b}
    (hm : ∃ i, f.entry i = r) (x : Torus p b)
    {best actual : ℝ} (hb : best = r.row.bestLimit)
    (ha : actual = r.row.limit (r.cover.lower x)) :
    ∃ i, best = (f.row i).bestLimit ∧ actual = (f.row i).limit ((f.root i).lower x) := by
  obtain ⟨i, rfl⟩ := hm
  exact ⟨i, hb, ha⟩

end Family

end
end SectionConjecture.LogBound.Hubs
