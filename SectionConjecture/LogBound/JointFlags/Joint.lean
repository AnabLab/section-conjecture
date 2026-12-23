import SectionConjecture.LogBound.JointFlags.Stable

/-!
# The joint transformations of both scalar lists

Work on the entire first register as in §16 (`sec:merge`). Only the second
scalar list is copied into this register. In particular its retraction
requires no splitting of the preimage of P or its common kernel. In §21
(`lem:fixD`), the remaining changes act on the output O by a translation
of polynomials and an addition from the N variables.
-/

namespace SectionConjecture.LogBound.JointFlags

noncomputable section

open Flags

variable {r : Registers}

/-- Projection onto the four copied summands of the full scalar list. -/
structure Projection (r : Registers) where
  p : r.A →+ r.B
  project : ∀ q b, p (r.inc (q,b)) = b

namespace Projection

variable (a : Projection r)

/-- The projection retracts the inclusion of the smaller list. -/
theorem retract (b : r.B) : a.p (r.f b) = b :=
  a.project 0 b

/-- Change the copied scalar variables while keeping the complement fixed. -/
def change (g : AddAut r.B) : r.A →+ r.A where
  toFun x := x - r.f (a.p x) + r.f (g (a.p x))
  map_zero' := by simp
  map_add' x y := by simp only [map_add]; abel

/-- Projection commutes with the change of variables. -/
theorem project_change (g : AddAut r.B) (x : r.A) :
    a.p (a.change g x) = g (a.p x) := by
  simp [change, a.retract]

/-- The change on the larger list extends each automorphism of the smaller
one. The inverse changes exactly the same variables. -/
def extend (g : AddAut r.B) : AddAut r.A where
  toFun := a.change g
  invFun := a.change g.symm
  left_inv x := by
    change a.change g x - r.f (a.p (a.change g x)) + r.f (g.symm (a.p (a.change g x))) = x
    rw [a.project_change, g.symm_apply_apply]
    simp [change]
  right_inv x := by
    change a.change g.symm x - r.f (a.p (a.change g.symm x)) +
      r.f (g (a.p (a.change g.symm x))) = x
    rw [a.project_change, g.apply_symm_apply]
    simp [change]
  map_add' := map_add (a.change g)

/-- All the equation and moving variables, including the kernel, stay fixed. -/
theorem presented (g : AddAut r.B) (q : r.Q) (b : r.B) :
    a.extend g (r.inc (q,b)) = r.inc (q,g b) := by
  change r.inc (q,b) - r.f (a.p (r.inc (q,b))) + r.f (g (a.p (r.inc (q,b)))) = _
  rw [a.project]
  change r.inc (q,b) - r.inc (0,b) + r.inc (0,g b) = _
  rw [← map_sub, ← map_add]
  simp

/-- The intertwining identity of §21 (`sec:code4`). -/
theorem intertwine (g : AddAut r.B) (b : r.B) :
    a.extend g (r.f b) = r.f (g b) :=
  a.presented g 0 b

/-- The two changes are performed with the very same automorphism. -/
def joint (g : AddAut r.B) : AddAut r.AB := (a.extend g).prodCongr g

end Projection

/-- A linear translation on output polynomials, possibly followed by
a shear from the copy N of X into O. The two operations may also be
taken separately by using the identity or zero. -/
structure Move (r : Registers) where
  translation : AddAut r.O
  shear : r.X →+ r.O

/-- The automorphism on the four scalar summands in their order C, X, N, O. -/
def Move.act (m : Move r) : AddAut r.B where
  toFun b := (b.1, b.2.1, b.2.2.1, m.translation b.2.2.2 + m.shear b.2.2.1)
  invFun b := (b.1, b.2.1, b.2.2.1, m.translation.symm (b.2.2.2 - m.shear b.2.2.1))
  left_inv b := by simp
  right_inv b := by simp
  map_add' x y := by simp [add_add_add_comm]

end
end SectionConjecture.LogBound.JointFlags
