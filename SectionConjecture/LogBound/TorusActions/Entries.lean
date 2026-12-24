import SectionConjecture.LogBound.TorusActions.Pin

/-!
# The full list of polynomial inputs

All scalar coefficient blocks in `lem:coefs` use the same change of roots.
-/

namespace SectionConjecture.LogBound.TorusActions

noncomputable section

open OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm

variable {n : ℕ} {I J : Type} (s : Shape)
  (E : J ≃ I × s.Pin)

/-- Read all coefficients in one of the duplicate blocks. -/
def part (x : J → ZMod n) (i : I) : s.Pin → ZMod n :=
  fun u => x (E.symm (i, u))

/-- Recover the entire input from the separate blocks. -/
theorem parts {x z : J → ZMod n} (he : ∀ i, part s E x i = part s E z i) : x = z := by
  funext j
  simpa only [part, Prod.mk.eta, Equiv.symm_apply_apply]
    using congrFun (he (E j).1) (E j).2

/-- Read a tuple formed by acting on each part. -/
theorem act_part (g : AddAut (s.Pin → ZMod n)) (x : J → ZMod n) (i : I) :
    part s E (fun j => g (part s E x (E j).1) (E j).2) i = g (part s E x i) := by
  funext u
  simp [part]

/-- Change all coefficient copies by the same automorphism. -/
def onParts (g : AddAut (s.Pin → ZMod n)) : AddAut (J → ZMod n) where
  toFun x j := g (part s E x (E j).1) (E j).2
  invFun x j := g.symm (part s E x (E j).1) (E j).2
  left_inv x := by
    apply parts s E
    intro i
    rw [act_part, act_part, AddEquiv.symm_apply_apply]
  right_inv x := by
    apply parts s E
    intro i
    rw [act_part, act_part, AddEquiv.apply_symm_apply]
  map_add' x z := by
    funext j
    change g (part s E x (E j).1 + part s E z (E j).1) (E j).2 = _
    rw [map_add]
    rfl

/-- The exact reading of each copy under the duplicated action. -/
theorem onParts_apply (g : AddAut (s.Pin → ZMod n)) (x : J → ZMod n) (i : I) :
    part s E (onParts s E g x) i = g (part s E x i) :=
  act_part s E g x i

end
end SectionConjecture.LogBound.TorusActions
