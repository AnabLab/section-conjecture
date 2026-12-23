import SectionConjecture.LogBound.JointFlags.Stable
import SectionConjecture.LogBound.Flags.Annihilator

/-!
# Contragredient action on repeated character labels

The tapped quotient for a level U records each character restricted to U.
Agreement is exactly the annihilator condition of §15. Every coordinate
in the label string uses the same change of variables (`lem:fixD`).
-/

namespace SectionConjecture.LogBound.JointFlags

noncomputable section

open Flags

variable {A I : Type} [AddCommGroup A]

/-- One character per position of the string. -/
abbrev Labels (A : Type) [AddCommGroup A] (I : Type) := I → AddChar A ℂ

/-- Take the restriction at every position. -/
def restrict (U : AddSubgroup A) (x : Labels A I) : Labels U I :=
  fun i => (x i).compAddMonoidHom U.subtype

/-- The fibres are precisely the classes tested by `Flags.Chart.Reads`. -/
theorem restrict_eq (U : AddSubgroup A) (x y : Labels A I) :
    restrict U x = restrict U y ↔ ∀ i, x i - y i ∈ ann U := by
  constructor
  · intro h i a ha
    have he : x i a = y i a := congrArg (fun f : Labels U I => f i ⟨a,ha⟩) h
    rw [AddChar.sub_apply, he, ← AddChar.map_add_eq_mul, add_neg_cancel,
      AddChar.map_zero_eq_one]
  · intro h
    funext i
    refine AddChar.ext _ _ fun a => ?_
    change x i a = y i a
    calc
      x i a = (x i - y i + y i) a := by rw [sub_add_cancel]
      _ = y i a := by rw [AddChar.add_apply, h i a a.property, one_mul]

/-- Precomposition with the inverse gives a left action. -/
def dual (g : AddAut A) : Equiv.Perm (AddChar A ℂ) where
  toFun χ := χ.compAddMonoidHom g.symm.toAddMonoidHom
  invFun χ := χ.compAddMonoidHom g.toAddMonoidHom
  left_inv χ := by
    refine AddChar.ext _ _ fun a => ?_
    change χ (g.symm (g a)) = χ a
    rw [g.symm_apply_apply]
  right_inv χ := by
    refine AddChar.ext _ _ fun a => ?_
    change χ (g (g.symm a)) = χ a
    rw [g.apply_symm_apply]

/-- Repeat a single dual permutation along the string. -/
def repeatDual (I : Type) (g : AddAut A) : Equiv.Perm (Labels A I) :=
  Equiv.piCongrRight fun _ => dual g

/-- The action of a subgroup of changes of variables. Its domain is the
original group, independent of the number of positions. -/
def action (G : AddSubgroup (AddAut A)) (I : Type) :
    Multiplicative G →* Equiv.Perm (Labels A I) where
  toFun g := repeatDual I g.toAdd.val
  map_one' := rfl
  map_mul' _ _ := rfl

variable {g : AddAut A} {U : AddSubgroup A} [Finite U]

/-- Induced change of variables on a finite invariant level. -/
def Stable.onLevel (h : Stable g U) : AddAut U where
  toFun x := ⟨g x, h x x.property⟩
  invFun x := ⟨g.symm x, h.symm x x.property⟩
  left_inv x := Subtype.ext (g.symm_apply_apply x)
  right_inv x := Subtype.ext (g.apply_symm_apply x)
  map_add' x y := Subtype.ext (map_add g (x : A) (y : A))

/-- The quotient permutation on this tap commutes with restriction
on every label string. -/
theorem Stable.descend (h : Stable g U) (I : Type) :
    ∃ e : Equiv.Perm (Labels U I), ∀ x : Labels A I,
      e (restrict U x) = restrict U (repeatDual I g x) :=
  ⟨repeatDual I h.onLevel, fun _ => rfl⟩

end
end SectionConjecture.LogBound.JointFlags
