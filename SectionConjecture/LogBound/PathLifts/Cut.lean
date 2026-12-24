import SectionConjecture.LogBound.PathCoordinates.Marks

/-!
# Reduction of a marked division fibre

Lemmas 14.1 and 20.2. Keep the same long roots when
comparing two distinct short moduli.
-/

namespace SectionConjecture.LogBound.PathLifts

noncomputable section

open Marking PathCoordinates
variable {h n N M : ℕ} {A : Type} [AddCommGroup A]

variable {y : A} (a r : Mark h n y) (e : n = M * N) (hm : M ≠ 0) (hn : N ≠ 0)

/-- Cut a long path marking down to the selected modulus.
The same multiplication takes the division point to the
short division and the cycles to the short torsion. -/
def cut : Mark h N y where
  root := M • a.root
  projects := by rw [← mul_smul, mul_comm, ← e, a.projects]
  basis := a.basis.restrict e hm hn

/-- A cycle at reduced integer labels is the projection of
the original cycle. -/
theorem cycle (v : Fin h → ℤ) :
    (cut a e hm hn).basis.map (reduce N v) = M • a.basis.map (reduce n v) := by
  change a.basis.map (up e (reduce N v)) = _
  rw [up_reduce, map_nsmul]

/-- Path records are compatible with reduction, including
the contribution of the root. -/
theorem point (v : Fin h → ℤ) :
    (cut a e hm hn).point (reduce N v) = M • a.point (reduce n v) := by
  rw [Mark.point, cycle, Mark.point, smul_sub]
  rfl

/-- Every lift of the displacement gives the same shift on
the smaller band. -/
theorem shift {v : Fin h → ℤ} (h : a.shift r = reduce n v) :
    (cut a e hm hn).shift (cut r e hm hn) = reduce N v := by
  apply (cut a e hm hn).basis.inj
  apply add_left_cancel (a := (cut r e hm hn).root)
  rw [Mark.shift_eq, cycle, ← h]
  change M • a.root = M • r.root + _
  rw [← smul_add, Mark.shift_eq]

end
end SectionConjecture.LogBound.PathLifts
