import SectionConjecture.LogBound.PeriodFlags.FinitePathPoints

/-!
# Constructing a carried path marking from the finite rows

The row equations supply preimages under the affine coordinate change.
Finiteness then makes the linear part invertible over the entire residue
ring, without dividing by any matrix entry.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PeriodFlags

open Matrix PathCoordinates Marking

variable {A : Type} [AddCommGroup A] {Y : A} {h N : ℕ}

/-- Precompose the torsion basis with the inverse coordinate change and
choose the root whose old label is zero. -/
private def carriedMark (n : Mark h N Y) (e : Records h N ≃+ Records h N)
    (d : Records h N) : Mark h N Y where
  root := n.point (e.symm (-d))
  projects := n.over_point _
  basis := {
    map := n.basis.map.comp e.symm.toAddMonoidHom
    inj := n.basis.inj.comp e.symm.injective
    onto := by
      intro x hx
      obtain ⟨v, hv⟩ := n.basis.onto x hx
      refine ⟨e v, ?_⟩
      change n.basis.map (e.symm (e v)) = x
      rw [e.symm_apply_apply, hv]
  }

private lemma carriedMark_apply (n : Mark h N Y) (e : Records h N ≃+ Records h N)
    (d w : Records h N) : (carriedMark n e d).point (e w + d) = n.point w := by
  change n.point (e.symm (-d)) - n.basis.map (e.symm (e w + d)) = n.point w
  rw [Mark.point, ← sub_add_eq_sub_sub, ← map_add, ← map_add, add_left_comm, neg_add_cancel,
    add_zero, e.symm_apply_apply, Mark.point]

/-- Every relation satisfying the row equation is realized by the same
marking. Existence of one row above each source label is sufficient. -/
theorem exists_carried_mark [NeZero N] (n : Mark h N Y)
    (T : Matrix (Unit ⊕ Fin h) (Unit ⊕ Fin h) (ZMod N))
    (rows : ∀ z : Records h N, ∃ w, divisionVec z = divisionVec w ᵥ* T) :
    ∃ k : Mark h N Y, PathPoints k n T ∧
      ∀ z w, divisionVec z = divisionVec w ᵥ* T → k.point z = n.point w := by
  let f := (T.submatrix Sum.inr Sum.inr)ᵀ.mulVecLin
  let d : Records h N := fun j => -T (.inl ()) (.inr j)
  have surj : Function.Surjective f := by
    intro x
    obtain ⟨w, hw⟩ := rows (x + d)
    exact ⟨w, (add_right_cancel (divisionVec_affine hw)).symm⟩
  let e := AddEquiv.ofBijective f.toAddMonoidHom
    ⟨surj.injective_of_finite (Equiv.refl _), surj⟩
  let k := carriedMark n e d
  have eq : ∀ z w, divisionVec z = divisionVec w ᵥ* T → k.point z = n.point w := by
    intro z w hw
    rw [divisionVec_affine hw]
    exact carriedMark_apply n e d w
  refine ⟨k, PathPoints.of_source_rows ?_, eq⟩
  intro z
  obtain ⟨w, hw⟩ := rows z
  exact ⟨w, eq z w hw, hw⟩

end SectionConjecture.LogBound.PeriodFlags
